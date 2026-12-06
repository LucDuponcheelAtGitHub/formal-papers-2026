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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper Bag-Coloring Table for Theorem 15 (`arXiv:2604.15274`)

This module constructs the proper mixed `k`-coloring table `validBagTable G k B` for a bag `B`
of a mixed graph `G` using the periodic digit masks of `TractabilityTwDPMasks`, proving its
exact semantic characterization and `O((k ^ |B| + 1) · poly(|enc|))` time and space certificate
under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».bagHasEdgeBool`, `bagHasArcBool`: decidable intra-bag edge/arc tests.
* `Papers.«arxiv-2604.15274».enforceNeq`, `enforceLt`: intra-bag constraint filters.
* `Papers.«arxiv-2604.15274».validBagConstraints`, `validBagTable`: constraint list and proper
  bag-coloring table.

## Main results

* `Papers.«arxiv-2604.15274».validBagTable_length`, `validBagTable_getElem_iff`: exact coloring
  specification for `validBagTable`.
* `Papers.«arxiv-2604.15274».computableInO_validBagTable`: `O((k ^ |B| + 1) · poly(|enc|))` bound.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Proper Bag-Coloring Table `validBagTable` -/

/-- Decidable undirected-edge test matching `G.toMixedGraph.Edge` on declared vertices. -/
def bagHasEdgeBool (G : MixedGraphInstance) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (decide ((u, v) ∈ G.edges) || decide ((v, u) ∈ G.edges)) &&
    !decide ((u, v) ∈ G.arcs) && !decide ((v, u) ∈ G.arcs)

/-- Decidable directed-arc test matching `G.toMixedGraph.Arc` on declared vertices. -/
def bagHasArcBool (G : MixedGraphInstance) (u v : ℕ) : Bool :=
  decide (u ≠ v) && decide ((u, v) ∈ G.arcs)

theorem bagHasEdgeBool_eq_true_iff (G : MixedGraphInstance) (u v : {w // w ∈ G.vertices}) :
    bagHasEdgeBool G u.1 v.1 = true ↔ G.toMixedGraph.Edge u v := by
  rw [MixedGraphInstance.toMixedGraph_edge_iff]
  simp [bagHasEdgeBool, Subtype.ext_iff, and_assoc]

theorem bagHasArcBool_eq_true_iff (G : MixedGraphInstance) (u v : {w // w ∈ G.vertices}) :
    bagHasArcBool G u.1 v.1 = true ↔ G.toMixedGraph.Arc u v := by
  rw [MixedGraphInstance.toMixedGraph_arc_iff]
  simp [bagHasArcBool, Subtype.ext_iff]

/-- Enforces `baseKDigit k p idx ≠ baseKDigit k q idx` on a `k ^ len` bitvector. -/
def enforceNeq (k len p q : ℕ) (tab : List Bool) : List Bool :=
  let bad := (List.range k).foldl
    (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len p r) (digitMask k len q r)))
    (bvRepeat [false] (k ^ len))
  bvAnd tab (bvNot bad)

/-- Enforces `baseKDigit k p idx < baseKDigit k q idx` on a `k ^ len` bitvector. -/
def enforceLt (k len p q : ℕ) (tab : List Bool) : List Bool :=
  let ok := (List.range k).foldl
    (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len q r) (ltMask k len p r)))
    (bvRepeat [false] (k ^ len))
  bvAnd tab ok

/-- Flat list of all intra-bag constraints `((p, q), isArc)` for a bag `B` of `G`:
`isArc = false` enforces `c_p ≠ c_q`, and `isArc = true` enforces `c_p < c_q`. -/
def validBagConstraints (G : MixedGraphInstance) (B : List ℕ) : List ((ℕ × ℕ) × Bool) :=
  (List.range B.length).flatMap fun p ↦
    (List.range B.length).flatMap fun q ↦
      let u := B.getD p 0
      let v := B.getD q 0
      (if bagHasEdgeBool G u v then [((p, q), false)] else []) ++
      (if bagHasArcBool G u v then [((p, q), true)] else [])

/-- Constructs the `k ^ B.length`-bit table of all proper mixed `k`-colorings of bag `B`. -/
def validBagTable (G : MixedGraphInstance) (k : ℕ) (B : List ℕ) : List Bool :=
  (validBagConstraints G B).foldl
    (fun acc c ↦
      if c.2 then enforceLt k B.length c.1.1 c.1.2 acc
      else enforceNeq k B.length c.1.1 c.1.2 acc)
    (bvRepeat [true] (k ^ B.length))

private theorem enforceNeq_spec {k len p q : ℕ} (hk : 0 < k) (hp : p < len) (hq : q < len)
    {tab : List Bool} (hlen : tab.length = k ^ len) :
    ∃ hlen_out : (enforceNeq k len p q tab).length = k ^ len,
      ∀ (idx : ℕ) (hidx : idx < k ^ len),
        (enforceNeq k len p q tab)[idx]'(hlen_out ▸ hidx) =
          (tab[idx]'(hlen ▸ hidx) && decide (baseKDigit k p idx ≠ baseKDigit k q idx)) := by
  have hpref : ∀ m ≤ k,
      let bad := (List.range m).foldl
        (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len p r) (digitMask k len q r)))
        (bvRepeat [false] (k ^ len))
      ∃ hbl : bad.length = k ^ len,
        ∀ (idx : ℕ) (hidx : idx < k ^ len),
          bad[idx]'(hbl ▸ hidx) = true ↔
            ∃ r < m, baseKDigit k p idx = r ∧ baseKDigit k q idx = r := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp [bvRepeat_length], fun idx hidx ↦ ?_⟩
      simp only [List.range_zero, List.foldl_nil]
      rw [bvRepeat_getElem]; simp
    | succ m ih =>
      obtain ⟨ih_len, ih_get⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl
        (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len p r) (digitMask k len q r)))
        (bvRepeat [false] (k ^ len))
      have hdm_p := digitMask_length hp (by omega : m < k)
      have hdm_q := digitMask_length hq (by omega : m < k)
      have hand_len : (bvAnd (digitMask k len p m) (digitMask k len q m)).length = k ^ len := by
        rw [bvAnd_length, hdm_p, hdm_q, min_self]
      have hlen_or : (bvOrPad prev (bvAnd (digitMask k len p m) (digitMask k len q m))).length =
          k ^ len := by
        rw [bvOrPad_length, ih_len, hand_len, max_self]
      refine ⟨hlen_or, fun idx hidx ↦ ?_⟩
      rw [bvOrPad_getElem (ih_len.trans hand_len.symm) (ih_len.symm ▸ hidx), Bool.or_eq_true,
        ih_get idx hidx, bvAnd_getElem (i := idx) (hand_len.symm ▸ hidx),
        digitMask_getElem hp (by omega) hidx, digitMask_getElem hq (by omega) hidx,
        Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro (⟨r, hr, h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, h1, h2⟩
      · rintro ⟨r, hr, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact Or.inl ⟨r, hlt, h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
  obtain ⟨hbl, hbget⟩ := hpref k le_rfl
  have hlen_out : (enforceNeq k len p q tab).length = k ^ len := by
    unfold enforceNeq
    rw [bvAnd_length, hlen, bvNot_length, hbl, min_self]
  refine ⟨hlen_out, fun idx hidx ↦ ?_⟩
  unfold enforceNeq
  rw [bvAnd_getElem (i :=
    idx) (by rw [bvAnd_length, hlen, bvNot_length, hbl, min_self]; exact hidx),
    bvNot_getElem (hbl.symm ▸ hidx)]
  congr 1
  have hbad_idx : idx < ((List.range k).foldl
      (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len p r) (digitMask k len q r)))
      (bvRepeat [false] (k ^ len))).length := by
    rw [hbl]; exact hidx
  have hiff : ((List.range k).foldl
      (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len p r) (digitMask k len q r)))
      (bvRepeat [false] (k ^ len)))[idx]'hbad_idx = true ↔
      baseKDigit k p idx = baseKDigit k q idx := by
    rw [hbget idx hidx]
    exact ⟨fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm,
      fun heq ↦ ⟨baseKDigit k p idx, baseKDigit_lt hk, rfl, heq.symm⟩⟩
  cases h : ((List.range k).foldl
      (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len p r) (digitMask k len q r)))
      (bvRepeat [false] (k ^ len)))[idx]'hbad_idx
  · have hne : baseKDigit k p idx ≠ baseKDigit k q idx := fun heq ↦ by
      have := hiff.mpr heq; rw [h] at this; exact Bool.false_ne_true this
    simp [hne]
  · have heq : baseKDigit k p idx = baseKDigit k q idx := hiff.mp h
    simp [heq]

private theorem enforceLt_spec {k len p q : ℕ} (hk : 0 < k) (hp : p < len) (hq : q < len)
    {tab : List Bool} (hlen : tab.length = k ^ len) :
    ∃ hlen_out : (enforceLt k len p q tab).length = k ^ len,
      ∀ (idx : ℕ) (hidx : idx < k ^ len),
        (enforceLt k len p q tab)[idx]'(hlen_out ▸ hidx) =
          (tab[idx]'(hlen ▸ hidx) && decide (baseKDigit k p idx < baseKDigit k q idx)) := by
  have hpref : ∀ m ≤ k,
      let ok := (List.range m).foldl
        (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len q r) (ltMask k len p r)))
        (bvRepeat [false] (k ^ len))
      ∃ hol : ok.length = k ^ len,
        ∀ (idx : ℕ) (hidx : idx < k ^ len),
          ok[idx]'(hol ▸ hidx) = true ↔
            ∃ r < m, baseKDigit k q idx = r ∧ baseKDigit k p idx < r := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp [bvRepeat_length], fun idx hidx ↦ ?_⟩
      simp only [List.range_zero, List.foldl_nil]
      rw [bvRepeat_getElem]; simp
    | succ m ih =>
      obtain ⟨ih_len, ih_get⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl
        (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len q r) (ltMask k len p r)))
        (bvRepeat [false] (k ^ len))
      have hdm_q := digitMask_length hq (by omega : m < k)
      have hlm_p := ltMask_length hp (by omega : m ≤ k)
      have hand_len : (bvAnd (digitMask k len q m) (ltMask k len p m)).length = k ^ len := by
        rw [bvAnd_length, hdm_q, hlm_p, min_self]
      have hlen_or : (bvOrPad prev (bvAnd (digitMask k len q m) (ltMask k len p m))).length =
          k ^ len := by
        rw [bvOrPad_length, ih_len, hand_len, max_self]
      refine ⟨hlen_or, fun idx hidx ↦ ?_⟩
      rw [bvOrPad_getElem (ih_len.trans hand_len.symm) (ih_len.symm ▸ hidx), Bool.or_eq_true,
        ih_get idx hidx, bvAnd_getElem (i := idx) (hand_len.symm ▸ hidx),
        digitMask_getElem hq (by omega) hidx, ltMask_getElem hp (by omega) hidx,
        Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro (⟨r, hr, h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, h1, h2⟩
      · rintro ⟨r, hr, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact Or.inl ⟨r, hlt, h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
  obtain ⟨hol, hoget⟩ := hpref k le_rfl
  have hlen_out : (enforceLt k len p q tab).length = k ^ len := by
    unfold enforceLt
    rw [bvAnd_length, hlen, hol, min_self]
  refine ⟨hlen_out, fun idx hidx ↦ ?_⟩
  unfold enforceLt
  rw [bvAnd_getElem (i := idx) (by rw [bvAnd_length, hlen, hol, min_self]; exact hidx)]
  congr 1
  have hok_idx : idx < ((List.range k).foldl
      (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len q r) (ltMask k len p r)))
      (bvRepeat [false] (k ^ len))).length := by rw [hol]; exact hidx
  have hiff : ((List.range k).foldl
      (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len q r) (ltMask k len p r)))
      (bvRepeat [false] (k ^ len)))[idx]'hok_idx = true ↔
      baseKDigit k p idx < baseKDigit k q idx := by
    rw [hoget idx hidx]
    exact ⟨fun ⟨_, _, h1, h2⟩ ↦ h1 ▸ h2,
      fun hlt ↦ ⟨baseKDigit k q idx, baseKDigit_lt hk, rfl, hlt⟩⟩
  cases h : ((List.range k).foldl
      (fun acc r ↦ bvOrPad acc (bvAnd (digitMask k len q r) (ltMask k len p r)))
      (bvRepeat [false] (k ^ len)))[idx]'hok_idx
  · have hnot : ¬ baseKDigit k p idx < baseKDigit k q idx := fun hlt ↦ by
      have := hiff.mpr hlt; rw [h] at this; exact Bool.false_ne_true this
    simp [hnot]
  · exact (decide_eq_true (hiff.mp h)).symm

private theorem mem_validBagConstraints_iff (G : MixedGraphInstance) (B : List ℕ)
    (p q : ℕ) (isArc : Bool) :
    ((p, q), isArc) ∈ validBagConstraints G B ↔
      p < B.length ∧ q < B.length ∧
        if isArc then bagHasArcBool G (B.getD p 0) (B.getD q 0) = true
        else bagHasEdgeBool G (B.getD p 0) (B.getD q 0) = true := by
  unfold validBagConstraints
  simp only [List.mem_flatMap, List.mem_range, List.mem_append]
  constructor
  · rintro ⟨p', hp', q', hq', hmem⟩
    rcases hmem with h1 | h2
    · split_ifs at h1 with he
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
        exact ⟨hp', hq', by simp only [Bool.false_eq_true, ↓reduceIte, he]⟩
      · simp at h1
    · split_ifs at h2 with ha
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
        exact ⟨hp', hq', by simp only [↓reduceIte, ha]⟩
      · simp at h2
  · rintro ⟨hp, hq, hrel⟩
    refine ⟨p, hp, q, hq, ?_⟩
    cases isArc
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrel
      exact Or.inl (by simp only [hrel, ↓reduceIte, List.mem_singleton])
    · simp only [↓reduceIte] at hrel
      exact Or.inr (by simp only [hrel, ↓reduceIte, List.mem_singleton])

private theorem validBagTable_fold_spec {k len : ℕ} (hk : 0 < k)
    (cs : List ((ℕ × ℕ) × Bool)) (hcs : ∀ c ∈ cs, c.1.1 < len ∧ c.1.2 < len)
    {init : List Bool} (hinit : init.length = k ^ len) :
    let res := cs.foldl (fun acc c ↦
      if c.2 then enforceLt k len c.1.1 c.1.2 acc else enforceNeq k len c.1.1 c.1.2 acc) init
    ∃ hres : res.length = k ^ len,
      ∀ (idx : ℕ) (hidx : idx < k ^ len),
        res[idx]'(hres ▸ hidx) = true ↔
          init[idx]'(hinit ▸ hidx) = true ∧
          ∀ c ∈ cs,
            if c.2 then baseKDigit k c.1.1 idx < baseKDigit k c.1.2 idx
            else baseKDigit k c.1.1 idx ≠ baseKDigit k c.1.2 idx := by
  induction cs generalizing init with
  | nil =>
    exact ⟨hinit, fun _ _ ↦ by simp⟩
  | cons c cs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hp, hq⟩ := hcs c List.mem_cons_self
    have hcs' : ∀ c' ∈ cs, c'.1.1 < len ∧ c'.1.2 < len :=
      fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc')
    rcases c with ⟨⟨p, q⟩, isArc⟩
    cases isArc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hstep_len, hstep_get⟩ := enforceNeq_spec hk hp hq hinit
      obtain ⟨hres, hres_get⟩ := ih hcs' hstep_len
      refine ⟨hres, fun idx hidx ↦ ?_⟩
      rw [hres_get idx hidx, hstep_get idx hidx, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hi, hne⟩, hall⟩
        refine ⟨hi, fun c' hc' ↦ ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hmem
        · simp [hne]
        · exact hall c' hmem
      · rintro ⟨hi, hall⟩
        have h1 := hall ((p, q), false) List.mem_cons_self
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        exact ⟨⟨hi, h1⟩, fun c' hc' ↦ hall c' (List.mem_cons_of_mem _ hc')⟩
    · simp only [↓reduceIte]
      obtain ⟨hstep_len, hstep_get⟩ := enforceLt_spec hk hp hq hinit
      obtain ⟨hres, hres_get⟩ := ih hcs' hstep_len
      refine ⟨hres, fun idx hidx ↦ ?_⟩
      rw [hres_get idx hidx, hstep_get idx hidx, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hi, hlt⟩, hall⟩
        refine ⟨hi, fun c' hc' ↦ ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hmem
        · simp [hlt]
        · exact hall c' hmem
      · rintro ⟨hi, hall⟩
        have h1 := hall ((p, q), true) List.mem_cons_self
        simp only [↓reduceIte] at h1
        exact ⟨⟨hi, h1⟩, fun c' hc' ↦ hall c' (List.mem_cons_of_mem _ hc')⟩

theorem validBagTable_length {G : MixedGraphInstance} {k : ℕ} (hk : 0 < k) (B : List ℕ) :
    (validBagTable G k B).length = k ^ B.length := by
  have hcs : ∀ c ∈ validBagConstraints G B, c.1.1 < B.length ∧ c.1.2 < B.length := by
    rintro ⟨⟨p, q⟩, isArc⟩ hc
    have h := (mem_validBagConstraints_iff G B p q isArc).mp hc
    exact ⟨h.1, h.2.1⟩
  have hinit : (bvRepeat [true] (k ^ B.length)).length = k ^ B.length := by
    rw [bvRepeat_length, List.length_singleton, mul_one]
  exact (validBagTable_fold_spec hk (validBagConstraints G B) hcs hinit).1

theorem validBagTable_length_le (G : MixedGraphInstance) (k : ℕ) (B : List ℕ) :
    (validBagTable G k B).length ≤ k ^ B.length := by
  unfold validBagTable
  have hgen : ∀ (cs : List ((ℕ × ℕ) × Bool)) (acc : List Bool),
      acc.length ≤ k ^ B.length →
      (cs.foldl (fun acc c ↦
        if c.2 then enforceLt k B.length c.1.1 c.1.2 acc
        else enforceNeq k B.length c.1.1 c.1.2 acc) acc).length ≤ k ^ B.length := by
    intro cs
    induction cs with
    | nil => intro _ ha; exact ha
    | cons c rest ih =>
      intro acc ha; simp only [List.foldl_cons]
      apply ih
      split_ifs
      · unfold enforceLt; rw [bvAnd_length]; exact (Nat.min_le_left _ _).trans ha
      · unfold enforceNeq; rw [bvAnd_length]; exact (Nat.min_le_left _ _).trans ha
  exact hgen _ _ (by rw [bvRepeat_length, List.length_singleton, mul_one])

theorem validBagTable_getElem_iff {G : MixedGraphInstance} {k : ℕ} (hk : 0 < k) {B : List ℕ}
    (hsub : ∀ v ∈ B, v ∈ G.vertices) {idx : ℕ} (hidx : idx < k ^ B.length) :
    (validBagTable G k B)[idx]'(validBagTable_length hk B ▸ hidx) = true ↔
      (∀ (p q : Fin B.length),
        G.toMixedGraph.Edge ⟨B[p.1], hsub _ (List.getElem_mem p.2)⟩
          ⟨B[q.1], hsub _ (List.getElem_mem q.2)⟩ →
          baseKDigit k p.1 idx ≠ baseKDigit k q.1 idx) ∧
      (∀ (p q : Fin B.length),
        G.toMixedGraph.Arc ⟨B[p.1], hsub _ (List.getElem_mem p.2)⟩
          ⟨B[q.1], hsub _ (List.getElem_mem q.2)⟩ →
          baseKDigit k p.1 idx < baseKDigit k q.1 idx) := by
  have hcs : ∀ c ∈ validBagConstraints G B, c.1.1 < B.length ∧ c.1.2 < B.length := by
    rintro ⟨⟨p, q⟩, isArc⟩ hc
    have h := (mem_validBagConstraints_iff G B p q isArc).mp hc
    exact ⟨h.1, h.2.1⟩
  have hinit : (bvRepeat [true] (k ^ B.length)).length = k ^ B.length := by
    rw [bvRepeat_length, List.length_singleton, mul_one]
  obtain ⟨_, hget⟩ := validBagTable_fold_spec hk (validBagConstraints G B) hcs hinit
  unfold validBagTable
  rw [hget idx hidx]
  have hinit_true : (bvRepeat [true] (k ^ B.length))[idx]'(by rw [hinit]; exact hidx) = true := by
    rw [bvRepeat_getElem]; simp
  simp only [hinit_true, true_and]
  constructor
  · intro hall
    refine ⟨fun p q he ↦ ?_, fun p q ha ↦ ?_⟩
    · have hmem : ((p.1, q.1), false) ∈ validBagConstraints G B := by
        rw [mem_validBagConstraints_iff]
        refine ⟨p.2, q.2, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem p.2, List.getElem?_eq_getElem q.2, Option.getD_some]
        exact (bagHasEdgeBool_eq_true_iff G ⟨B[p.1], _⟩ ⟨B[q.1], _⟩).mpr he
      simpa using hall ((p.1, q.1), false) hmem
    · have hmem : ((p.1, q.1), true) ∈ validBagConstraints G B := by
        rw [mem_validBagConstraints_iff]
        refine ⟨p.2, q.2, ?_⟩
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem p.2, List.getElem?_eq_getElem q.2, Option.getD_some]
        exact (bagHasArcBool_eq_true_iff G ⟨B[p.1], _⟩ ⟨B[q.1], _⟩).mpr ha
      simpa using hall ((p.1, q.1), true) hmem
  · rintro ⟨hedges, harcs⟩ ⟨⟨p, q⟩, isArc⟩ hmem
    obtain ⟨hp, hq, hrel⟩ := (mem_validBagConstraints_iff G B p q isArc).mp hmem
    have hgp : B.getD p 0 = B[p] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    have hgq : B.getD q 0 = B[q] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    cases isArc
    · simp only [Bool.false_eq_true, ↓reduceIte, hgp, hgq] at hrel ⊢
      exact hedges ⟨p, hp⟩ ⟨q, hq⟩
        ((bagHasEdgeBool_eq_true_iff G ⟨B[p], hsub _ (List.getElem_mem hp)⟩
          ⟨B[q], hsub _ (List.getElem_mem hq)⟩).mp hrel)
    · simp only [↓reduceIte, hgp, hgq] at hrel ⊢
      exact harcs ⟨p, hp⟩ ⟨q, hq⟩
        ((bagHasArcBool_eq_true_iff G ⟨B[p], hsub _ (List.getElem_mem hp)⟩
          ⟨B[q], hsub _ (List.getElem_mem hq)⟩).mp hrel)

/-! ### 2. `ComputableInO` Certificates for `enforceNeq`, `enforceLt`, and `validBagTable` -/

private theorem computableInO_enforcePair (isArc : Bool) :
    ∃ D : ℕ, ComputableInO
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦
        if isArc then enforceLt q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2
        else enforceNeq q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBits) encBits
      (fun q ↦ (q.1.1.1.1 ^ q.1.1.1.2 + q.2.length + 1) *
        (q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ D)
      (fun q ↦ (q.1.1.1.1 ^ q.1.1.1.2 + q.2.length + 1) *
        (q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ D) := by
  obtain ⟨Dm, hm⟩ := computableInO_digitMask
  obtain ⟨Dl, hl⟩ := computableInO_ltMask
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let encQ := encPair encP encBits
  let P := ((ℕ × ℕ) × ℕ) × ℕ
  let Q := P × List Bool
  have hprojP : ComputableInO (fun q : Q ↦ q.1) encQ encP
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) := ComputableInO.fst encP encBits
  have hprojK : ComputableInO (fun q : Q ↦ q.1.1.1.1) encQ encUnary
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) :=
    ((ComputableInO.fst encUnary encUnary).comp_linear
      ((ComputableInO.fst (encPair encUnary encUnary) encUnary).comp_linear
        ((ComputableInO.fst (encPair (encPair encUnary encUnary) encUnary) encUnary).comp_linear
          hprojP)))
  obtain ⟨Dr, hrangeO⟩ := computableInO_comp_poly ComputableInPolyTime.range hprojK
  have hpow_poly : ComputableInPolyTime (fun p : P ↦ p.1.1.1 ^ p.1.1.2) encP encNat := by fun_prop
  obtain ⟨Di, hinit⟩ := computableInO_bvRepeat_proj hprojP
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [false]) hpow_poly
  let encStep := encPair (encPair encP encBits) encUnary
  let StepIn := (P × List Bool) × ℕ
  have hacc : ComputableInO (fun s : StepIn ↦ s.1.2) encStep encBits
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd encP encBits).comp_linear (ComputableInO.fst (encPair encP encBits) encUnary)
  have hparS : ComputableInO (fun s : StepIn ↦ s.1.1) encStep encP
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.fst encP encBits).comp_linear (ComputableInO.fst (encPair encP encBits) encUnary)
  have hargP : ComputableInO (fun s : StepIn ↦ ((s.1.1.1.1, s.1.1.1.2), s.2))
      encStep encP (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) := by
    have hklp :=
      (ComputableInO.fst (encPair (encPair encUnary encUnary) encUnary) encUnary).comp_linear hparS
    have hr := ComputableInO.snd (encPair encP encBits) encUnary
    exact (hklp.prod hr).mono 4 (fun _ ↦ by dsimp only [encStep]; omega)
      (fun _ ↦ by dsimp only [encStep]; omega)
  have hargQ : ComputableInO (fun s : StepIn ↦ ((s.1.1.1.1, s.1.1.2), s.2))
      encStep encP (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) := by
    have hkl := (ComputableInO.fst (encPair encUnary encUnary) encUnary).comp_linear
      ((ComputableInO.fst (encPair (encPair encUnary encUnary) encUnary) encUnary).comp_linear
        hparS)
    have hq :=
      (ComputableInO.snd (encPair (encPair encUnary encUnary) encUnary) encUnary).comp_linear hparS
    have hr := ComputableInO.snd (encPair encP encBits) encUnary
    exact ((hkl.prod hq).prod hr).mono 4 (fun _ ↦ by dsimp only [encStep]; omega)
      (fun _ ↦ by dsimp only [encStep]; omega)
  let maskStep : P → ℕ → List Bool := fun p r ↦
    if isArc then bvAnd (digitMask p.1.1.1 p.1.1.2 p.2 r) (ltMask p.1.1.1 p.1.1.2 p.1.2 r)
    else bvAnd (digitMask p.1.1.1 p.1.1.2 p.1.2 r) (digitMask p.1.1.1 p.1.1.2 p.2 r)
  have hmask_len : ∀ p r, (maskStep p r).length ≤ p.1.1.1 ^ p.1.1.2 := fun p r ↦ by
    cases isArc <;> simp only [maskStep, Bool.false_eq_true, ↓reduceIte, bvAnd_length]
    · exact (min_le_left _ _).trans (digitMask_length_le _ _ _ _)
    · exact (min_le_left _ _).trans (digitMask_length_le _ _ _ _)
  have hmaskO : ComputableInO (fun s : StepIn ↦ maskStep s.1.1 s.2) encStep encBits
      (fun s ↦ 16 * (s.1.1.1.1.1 ^ s.1.1.1.1.2 + s.1.2.length + 1) *
        (s.1.1.1.1.1 + s.1.1.1.1.2 + s.1.1.1.2 + s.1.1.2 + s.2 + 1) ^ (max Dm Dl + 2))
      (fun s ↦ 16 * (s.1.1.1.1.1 ^ s.1.1.1.1.2 + s.1.2.length + 1) *
        (s.1.1.1.1.1 + s.1.1.1.1.2 + s.1.1.1.2 + s.1.1.2 + s.2 + 1) ^ (max Dm Dl + 2)) := by
    cases isArc
    · have h1 := computableInO_bvAnd.comp ((hm.comp hargP).prod (hm.comp hargQ))
      have hbd : ∀ s : StepIn,
          (encStep s).length +
            (s.1.1.1.1.1 ^ s.1.1.1.1.2 + 1) *
              (s.1.1.1.1.1 + s.1.1.1.1.2 + s.1.1.1.2 + s.2 + 1) ^ Dm +
            ((encStep s).length +
              (s.1.1.1.1.1 ^ s.1.1.1.1.2 + 1) *
                (s.1.1.1.1.1 + s.1.1.1.1.2 + s.1.1.2 + s.2 + 1) ^ Dm) +
            ((digitMask s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.2).length +
              (digitMask s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.2 s.2).length) ≤
          16 * (16 * (s.1.1.1.1.1 ^ s.1.1.1.1.2 + s.1.2.length + 1) *
            (s.1.1.1.1.1 + s.1.1.1.1.2 + s.1.1.1.2 + s.1.1.2 + s.2 + 1) ^ (max Dm Dl + 2) + 1) := by
        rintro ⟨⟨⟨⟨⟨k, len⟩, p⟩, q⟩, acc⟩, r⟩
        set S := k + len + p + q + r + 1
        set M := k ^ len + acc.length + 1
        have hS1 : 1 ≤ S := by dsimp only [S]; omega
        have hL : (encStep (((((k, len), p), q), acc), r)).length ≤ 64 * S + 4 * acc.length := by
          simp only [encStep, encP, length_encPair, encUnary_apply, encBits_apply,
            List.length_replicate, S]; omega
        have h1' : (k + len + p + r + 1) ^ Dm ≤ S ^ (max Dm Dl + 2) :=
          (Nat.pow_le_pow_left (by dsimp only [S]; omega) Dm).trans
            (Nat.pow_le_pow_right hS1 (by omega))
        have h2' : (k + len + q + r + 1) ^ Dm ≤ S ^ (max Dm Dl + 2) :=
          (Nat.pow_le_pow_left (by dsimp only [S]; omega) Dm).trans
            (Nat.pow_le_pow_right hS1 (by omega))
        have hdm1 := digitMask_length_le k len p r
        have hdm2 := digitMask_length_le k len q r
        have hS_le : S ≤ S ^ (max Dm Dl + 2) := Nat.le_self_pow (by omega) S
        have h1_le : 1 ≤ S ^ (max Dm Dl + 2) := Nat.one_le_pow _ _ hS1
        have hA : (k ^ len + 1) * (k + len + p + r + 1) ^ Dm ≤ M * S ^ (max Dm Dl + 2) :=
          Nat.mul_le_mul (by dsimp only [M]; omega) h1'
        have hB : (k ^ len + 1) * (k + len + q + r + 1) ^ Dm ≤ M * S ^ (max Dm Dl + 2) :=
          Nat.mul_le_mul (by dsimp only [M]; omega) h2'
        have hC : S ≤ M * S ^ (max Dm Dl + 2) :=
          hS_le.trans (Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega))
        have hD : M ≤ M * S ^ (max Dm Dl + 2) := Nat.le_mul_of_pos_right _ h1_le
        have hkM : k ^ len ≤ M := by dsimp only [M]; omega
        have haccM : acc.length ≤ M := by dsimp only [M]; omega
        have h256 : 16 * (16 * M * S ^ (max Dm Dl + 2) + 1) =
            256 * (M * S ^ (max Dm Dl + 2)) + 16 := by ring
        dsimp only; rw [h256]; omega
      exact (h1.of_enc_eq fun _ ↦ rfl).mono 16 (fun s ↦ hbd s) (fun s ↦ hbd s)
    · have h1 := computableInO_bvAnd.comp ((hm.comp hargQ).prod (hl.comp hargP))
      have hbd : ∀ s : StepIn,
          (encStep s).length +
            (s.1.1.1.1.1 ^ s.1.1.1.1.2 + 1) *
              (s.1.1.1.1.1 + s.1.1.1.1.2 + s.1.1.2 + s.2 + 1) ^ Dm +
            ((encStep s).length +
              (s.1.1.1.1.1 ^ s.1.1.1.1.2 + 1) *
                (s.1.1.1.1.1 + s.1.1.1.1.2 + s.1.1.1.2 + s.2 + 1) ^ Dl) +
            ((digitMask s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.2 s.2).length +
              (ltMask s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.2).length) ≤
          16 * (16 * (s.1.1.1.1.1 ^ s.1.1.1.1.2 + s.1.2.length + 1) *
            (s.1.1.1.1.1 + s.1.1.1.1.2 + s.1.1.1.2 + s.1.1.2 + s.2 + 1) ^ (max Dm Dl + 2) + 1) := by
        rintro ⟨⟨⟨⟨⟨k, len⟩, p⟩, q⟩, acc⟩, r⟩
        set S := k + len + p + q + r + 1
        set M := k ^ len + acc.length + 1
        have hS1 : 1 ≤ S := by dsimp only [S]; omega
        have hL : (encStep (((((k, len), p), q), acc), r)).length ≤ 64 * S + 4 * acc.length := by
          simp only [encStep, encP, length_encPair, encUnary_apply, encBits_apply,
            List.length_replicate, S]; omega
        have h1' : (k + len + q + r + 1) ^ Dm ≤ S ^ (max Dm Dl + 2) :=
          (Nat.pow_le_pow_left (by dsimp only [S]; omega) Dm).trans
            (Nat.pow_le_pow_right hS1 (by omega))
        have h2' : (k + len + p + r + 1) ^ Dl ≤ S ^ (max Dm Dl + 2) :=
          (Nat.pow_le_pow_left (by dsimp only [S]; omega) Dl).trans
            (Nat.pow_le_pow_right hS1 (by omega))
        have hdm1 := digitMask_length_le k len q r
        have hdm2 := ltMask_length_le k len p r
        have hS_le : S ≤ S ^ (max Dm Dl + 2) := Nat.le_self_pow (by omega) S
        have h1_le : 1 ≤ S ^ (max Dm Dl + 2) := Nat.one_le_pow _ _ hS1
        have hA : (k ^ len + 1) * (k + len + q + r + 1) ^ Dm ≤ M * S ^ (max Dm Dl + 2) :=
          Nat.mul_le_mul (by dsimp only [M]; omega) h1'
        have hB : (k ^ len + 1) * (k + len + p + r + 1) ^ Dl ≤ M * S ^ (max Dm Dl + 2) :=
          Nat.mul_le_mul (by dsimp only [M]; omega) h2'
        have hC : S ≤ M * S ^ (max Dm Dl + 2) :=
          hS_le.trans (Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega))
        have hD : M ≤ M * S ^ (max Dm Dl + 2) := Nat.le_mul_of_pos_right _ h1_le
        have hkM : k ^ len ≤ M := by dsimp only [M]; omega
        have haccM : acc.length ≤ M := by dsimp only [M]; omega
        have h256 : 16 * (16 * M * S ^ (max Dm Dl + 2) + 1) =
            256 * (M * S ^ (max Dm Dl + 2)) + 16 := by ring
        dsimp only; rw [h256]; omega
      exact (h1.of_enc_eq fun _ ↦ rfl).mono 16 (fun s ↦ hbd s) (fun s ↦ hbd s)
  have hstep := computableInO_bvOrPad.comp (hacc.prod hmaskO)
  have hfold_len : ∀ (p : P) (l : List ℕ),
      (l.foldl (fun acc r ↦ bvOrPad acc (maskStep p r))
        (bvRepeat [false] (p.1.1.1 ^ p.1.1.2))).length ≤ p.1.1.1 ^ p.1.1.2 := by
    intro p l
    have hgen : ∀ acc : List Bool, acc.length ≤ p.1.1.1 ^ p.1.1.2 →
        (l.foldl (fun a r ↦ bvOrPad a (maskStep p r)) acc).length ≤ p.1.1.1 ^ p.1.1.2 := by
      induction l with
      | nil => intro _ h; exact h
      | cons r rs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        exact ih _ (by rw [bvOrPad_length]; exact max_le hacc (hmask_len p r))
    exact hgen _ (by rw [bvRepeat_length, List.length_singleton, mul_one])
  set D0 := max Dm Dl + 2
  have hstep_bd : ∀ (q : Q) (i : ℕ) (hi : i < (List.range q.1.1.1.1).length),
      let acc := ((List.range q.1.1.1.1).take i).foldl (fun acc r ↦ bvOrPad acc (maskStep q.1 r))
        (bvRepeat [false] (q.1.1.1.1 ^ q.1.1.1.2))
      let r := (List.range q.1.1.1.1)[i]
      (encStep ((q.1, acc), r)).length +
        16 * (q.1.1.1.1 ^ q.1.1.1.2 + acc.length + 1) *
          (q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + r + 1) ^ D0 +
        (acc.length + (maskStep q.1 r).length) ≤
      200 * (q.1.1.1.1 ^ q.1.1.1.2 + 1) *
        (2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ (D0 + 1) := by
    rintro ⟨⟨⟨⟨k, len⟩, p⟩, qv⟩, tab⟩ i hi
    have hacc_le : (((List.range k).take i).foldl
        (fun acc r ↦ bvOrPad acc (maskStep (((k, len), p), qv) r))
        (bvRepeat [false] (k ^ len))).length ≤ k ^ len := hfold_len (((k, len), p), qv) _
    generalize ((List.range k).take i).foldl
        (fun acc r ↦ bvOrPad acc (maskStep (((k, len), p), qv) r))
      (bvRepeat [false] (k ^ len)) = acc at hacc_le ⊢
    have hr_lt : (List.range k)[i] < k := by
      rw [List.getElem_range]; simpa [List.length_range] using hi
    have hml := hmask_len (((k, len), p), qv) (List.range k)[i]
    dsimp only at hml
    set r := (List.range k)[i]
    set S := 2 * k + len + p + qv + 1
    have hL : (encStep (((((k, len), p), qv), acc), r)).length ≤ 64 * S + 4 * k ^ len := by
      simp only [encStep, encP, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, S]; omega
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hSp : (k + len + p + qv + r + 1) ^ D0 ≤ S ^ (D0 + 1) :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega) D0).trans
        (Nat.pow_le_pow_right hS1 (by omega))
    have hS_le : S ≤ S ^ (D0 + 1) := Nat.le_self_pow (by omega) S
    have h1_le : 1 ≤ S ^ (D0 + 1) := Nat.one_le_pow _ _ hS1
    have hA : 16 * (k ^ len + acc.length + 1) * (k + len + p + qv + r + 1) ^ D0 ≤
        32 * ((k ^ len + 1) * S ^ (D0 + 1)) := by
      calc _ ≤ (32 * (k ^ len + 1)) * S ^ (D0 + 1) := Nat.mul_le_mul (by omega) hSp
        _ = 32 * ((k ^ len + 1) * S ^ (D0 + 1)) := by ring
    have hB : S ≤ (k ^ len + 1) * S ^ (D0 + 1) := hS_le.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hC : k ^ len ≤ (k ^ len + 1) * S ^ (D0 + 1) :=
      (by omega : k ^ len ≤ k ^ len + 1).trans (Nat.le_mul_of_pos_right _ h1_le)
    set U := (k ^ len + 1) * S ^ (D0 + 1)
    change (encStep (((((k, len), p), qv), acc), r)).length +
      16 * (k ^ len + acc.length + 1) * (k + len + p + qv + r + 1) ^ D0 +
      (acc.length + (maskStep (((k, len), p), qv) r).length) ≤ 200 * (k ^ len + 1) * S ^ (D0 + 1)
    have h200 : 200 * (k ^ len + 1) * S ^ (D0 + 1) = 200 * U := by dsimp only [U]; ring
    rw [h200]; omega
  have hfold := ComputableInO.foldlWith
    (par := fun q : Q ↦ q.1) (list := fun q : Q ↦ List.range q.1.1.1.1)
    (init := fun q : Q ↦ bvRepeat [false] (q.1.1.1.1 ^ q.1.1.1.2))
    (step := fun p acc r ↦ bvOrPad acc (maskStep p r))
    hprojP hrangeO hinit hstep
    (R := fun q ↦ 200 * (q.1.1.1.1 ^ q.1.1.1.2 + 1) *
      (2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ (D0 + 1))
    (Q := fun q ↦ 200 * (q.1.1.1.1 ^ q.1.1.1.2 + 1) *
      (2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ (D0 + 1))
    (B := fun q ↦ q.1.1.1.1 ^ q.1.1.1.2)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q _ _ ↦ by simp only [encBits_apply]; exact hfold_len q.1 _)
  have htab := ComputableInO.snd encP encBits
  set D := max (D0 + 3) (max Dr Di + 3) + 1
  have hcomb : ComputableInO
      (fun q : Q ↦
        if isArc then enforceLt q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2
        else enforceNeq q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      encQ encBits
      (fun q ↦
        ((encQ q).length +
          ((encQ q).length + ((encQ q).length + ((encUnary q.1.1.1.1).length + 1) ^ Dr) +
            (q.1.1.1.1 ^ q.1.1.1.2 * 1 + 1 + (encQ q).length + (encQ q).length + 1) *
              ((encP q.1).length + 1) ^ Di +
            ((List.range q.1.1.1.1).length + 1) *
              (200 * (q.1.1.1.1 ^ q.1.1.1.2 + 1) *
                (2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ (D0 + 1) +
                q.1.1.1.1 ^ q.1.1.1.2 + (encP q.1).length +
                (encList encUnary (List.range q.1.1.1.1)).length))) +
        (q.2.length + q.1.1.1.1 ^ q.1.1.1.2))
      (fun q ↦
        ((encQ q).length +
          ((encQ q).length + ((encQ q).length + ((encUnary q.1.1.1.1).length + 1) ^ Dr) +
            (q.1.1.1.1 ^ q.1.1.1.2 * 1 + 1 + (encQ q).length + (encQ q).length + 1) *
              ((encP q.1).length + 1) ^ Di +
            200 * (q.1.1.1.1 ^ q.1.1.1.2 + 1) *
              (2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ (D0 + 1) +
            q.1.1.1.1 ^ q.1.1.1.2 + (encP q.1).length +
            (encList encUnary (List.range q.1.1.1.1)).length)) +
        (q.2.length + q.1.1.1.1 ^ q.1.1.1.2)) := by
    cases isArc
    · refine ((computableInO_bvAnd.comp
        (htab.prod (computableInO_bvNot.comp_linear hfold))).of_enc_eq
        fun _ ↦ rfl).mono_le (fun q ↦ ?_) (fun q ↦ ?_)
      · dsimp only [Function.comp_def, List.length_singleton]
        have hfl := hfold_len q.1 (List.range q.1.1.1.1)
        have hEq : (encPair encP encBits q).length = (encQ q).length := rfl
        rw [bvNot_length, hEq]; omega
      · dsimp only [Function.comp_def, List.length_singleton]
        have hfl := hfold_len q.1 (List.range q.1.1.1.1)
        have hEq : (encPair encP encBits q).length = (encQ q).length := rfl
        rw [bvNot_length, hEq]; omega
    · refine ((computableInO_bvAnd.comp (htab.prod hfold)).of_enc_eq
        fun _ ↦ rfl).mono_le (fun q ↦ ?_) (fun q ↦ ?_)
      · dsimp only [List.length_singleton]
        have hfl := hfold_len q.1 (List.range q.1.1.1.1)
        have hEq : (encPair encP encBits q).length = (encQ q).length := rfl
        rw [hEq]; omega
      · dsimp only [List.length_singleton]
        have hfl := hfold_len q.1 (List.range q.1.1.1.1)
        have hEq : (encPair encP encBits q).length = (encQ q).length := rfl
        rw [hEq]; omega
  have hts : ∀ q : Q,
      ((encQ q).length +
        ((encQ q).length + ((encQ q).length + ((encUnary q.1.1.1.1).length + 1) ^ Dr) +
          (q.1.1.1.1 ^ q.1.1.1.2 * 1 + 1 + (encQ q).length + (encQ q).length + 1) *
            ((encP q.1).length + 1) ^ Di +
          ((List.range q.1.1.1.1).length + 1) *
            (200 * (q.1.1.1.1 ^ q.1.1.1.2 + 1) *
              (2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ (D0 + 1) +
              q.1.1.1.1 ^ q.1.1.1.2 + (encP q.1).length +
              (encList encUnary (List.range q.1.1.1.1)).length))) +
      (q.2.length + q.1.1.1.1 ^ q.1.1.1.2) ≤
      1000 * 16 ^ D * ((q.1.1.1.1 ^ q.1.1.1.2 + q.2.length + 1) *
        (q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ D + 1) := by
    rintro ⟨⟨⟨⟨k, len⟩, p⟩, qv⟩, tab⟩
    set q : Q := ((((k, len), p), qv), tab)
    set S := k + len + p + qv + 1
    set M := k ^ len + tab.length + 1
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hEncP : (encP q.1).length + 1 ≤ 16 * S := by
      simp only [encP, q, length_encPair, encUnary_apply, List.length_replicate, S]; omega
    have hEncQ : (encQ q).length ≤ 32 * S + tab.length := by
      have h1 : (encQ q).length ≤ 2 * (encP q.1).length + tab.length + 2 := by
        simp only [encQ, length_encPair, encBits_apply]; dsimp only [q]; omega
      omega
    have hRange : (encList encUnary (List.range k)).length ≤ 2 * S ^ 2 + 4 := by
      have h1 := length_encList_range_unary k
      have hk1 : k + 1 ≤ S := by dsimp only [S]; omega
      have h2 : k * (k + 1) ≤ S * S := Nat.mul_le_mul (by omega) hk1
      have h3 : 2 * k * (k + 1) = 2 * (k * (k + 1)) := by ring
      rw [← pow_two] at h2; omega
    have hLpow : ∀ e ≤ D, ((encP q.1).length + 1) ^ e ≤ 16 ^ D * S ^ D := fun e he ↦ by
      calc ((encP q.1).length + 1) ^ e
          ≤ (16 * S) ^ e := Nat.pow_le_pow_left hEncP e
        _ = 16 ^ e * S ^ e := Nat.mul_pow _ _ _
        _ ≤ 16 ^ D * S ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
            (Nat.pow_le_pow_right hS1 he)
    have h2S : (k + 1) * (2 * k + len + p + qv + 1) ^ (D0 + 1) ≤
        2 ^ (D0 + 1) * S ^ (D0 + 2) := by
      calc (k + 1) * (2 * k + len + p + qv + 1) ^ (D0 + 1)
          ≤ S * (2 * S) ^ (D0 + 1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
        _ = 2 ^ (D0 + 1) * (S * S ^ (D0 + 1)) := by rw [Nat.mul_pow]; ring
        _ = 2 ^ (D0 + 1) * S ^ (D0 + 2) := by rw [← pow_succ']
    have h2D : 2 ^ (D0 + 1) ≤ 16 ^ D := by
      calc 2 ^ (D0 + 1) ≤ 16 ^ (D0 + 1) := Nat.pow_le_pow_left (by decide) _
        _ ≤ 16 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
    have hS1D : 1 ≤ S ^ D := Nat.one_le_pow _ _ hS1
    have hS1_le : S ≤ S ^ D := Nat.le_self_pow (by omega) S
    have hS2_le : S ^ 2 ≤ S ^ D := hSD 2 (by omega)
    have hS3_le : (k + 1) * S ^ 2 ≤ S ^ D := by
      calc (k + 1) * S ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = S ^ 3 := by ring
        _ ≤ S ^ D := hSD 3 (by omega)
    have hSD0 : S ^ (D0 + 2) ≤ S ^ D := hSD (D0 + 2) (by omega)
    have hDr : (k + 1) ^ Dr ≤ S ^ D :=
      (Nat.pow_le_pow_left (by omega) Dr).trans (hSD Dr (by omega))
    have hDi : ((encP q.1).length + 1) ^ Di ≤ 16 ^ D * S ^ D := hLpow Di (by omega)
    have hDi1 : ((encP q.1).length + 1) * ((encP q.1).length + 1) ^ Di ≤ 16 ^ D * S ^ D := by
      rw [← pow_succ']; exact hLpow (Di + 1) (by omega)
    have h16_pos : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by decide)
    have hMS_pos : S ^ D ≤ M * S ^ D := Nat.le_mul_of_pos_left _ hM1
    have h16MS : M * S ^ D ≤ 16 ^ D * (M * S ^ D) := Nat.le_mul_of_pos_left _ h16_pos
    have hM_le : M ≤ M * S ^ D := Nat.le_mul_of_pos_right _ hS1D
    have hinit_le : (k ^ len + 1 + (encQ q).length + (encQ q).length + 1) *
        ((encP q.1).length + 1) ^ Di ≤ 72 * (16 ^ D * (M * S ^ D)) := by
      have hlin : (k ^ len + 1 + (encQ q).length + (encQ q).length + 1) *
          ((encP q.1).length + 1) ^ Di ≤
          (4 * M + 64 * S) * ((encP q.1).length + 1) ^ Di :=
        Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
      have hA : 4 * M * ((encP q.1).length + 1) ^ Di ≤ 4 * (16 ^ D * (M * S ^ D)) := by
        calc 4 * M * ((encP q.1).length + 1) ^ Di
            ≤ 4 * M * (16 ^ D * S ^ D) := Nat.mul_le_mul_left _ hDi
          _ = 4 * (16 ^ D * (M * S ^ D)) := by ring
      have hB : 64 * S * ((encP q.1).length + 1) ^ Di ≤ 64 * (16 ^ D * (M * S ^ D)) := by
        have hSL : S ≤ (encP q.1).length + 1 := by
          simp only [encP, q, length_encPair, encUnary_apply, List.length_replicate, S]; omega
        calc 64 * S * ((encP q.1).length + 1) ^ Di
            ≤ 64 * ((encP q.1).length + 1) * ((encP q.1).length + 1) ^ Di :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hSL)
          _ = 64 * (((encP q.1).length + 1) * ((encP q.1).length + 1) ^ Di) := by ring
          _ ≤ 64 * (16 ^ D * S ^ D) := Nat.mul_le_mul_left 64 hDi1
          _ ≤ 64 * (16 ^ D * (M * S ^ D)) :=
              Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ hMS_pos)
      have hsp : (4 * M + 64 * S) * ((encP q.1).length + 1) ^ Di =
          4 * M * ((encP q.1).length + 1) ^ Di + 64 * S * ((encP q.1).length + 1) ^ Di := by ring
      omega
    have hmain : (k + 1) * (200 * (k ^ len + 1) * (2 * k + len + p + qv + 1) ^ (D0 + 1)) ≤
        200 * (16 ^ D * (M * S ^ D)) := by
      calc (k + 1) * (200 * (k ^ len + 1) * (2 * k + len + p + qv + 1) ^ (D0 + 1))
          = 200 * (k ^ len + 1) * ((k + 1) * (2 * k + len + p + qv + 1) ^ (D0 + 1)) := by ring
        _ ≤ 200 * M * (2 ^ (D0 + 1) * S ^ (D0 + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 200 (by dsimp only [M]; omega)) h2S
        _ ≤ 200 * M * (16 ^ D * S ^ D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2D hSD0)
        _ = 200 * (16 ^ D * (M * S ^ D)) := by ring
    have hrest : (k + 1) * (k ^ len + (encP q.1).length +
        (encList encUnary (List.range k)).length) ≤ 30 * (M * S ^ D) := by
      have h1 : (k + 1) * k ^ len ≤ M * S ^ D := by
        calc (k + 1) * k ^ len ≤ S * M := Nat.mul_le_mul (by omega) (by dsimp only [M]; omega)
          _ = M * S := by ring
          _ ≤ M * S ^ D := Nat.mul_le_mul_left M hS1_le
      have hSS : (k + 1) * S ≤ S ^ D :=
        (Nat.mul_le_mul_right S (by omega : k + 1 ≤ S)).trans (by rw [← pow_two]; exact hS2_le)
      have hS1' : k + 1 ≤ S ^ D := (by omega : k + 1 ≤ S).trans hS1_le
      have h2 : (k + 1) * ((encP q.1).length + (encList encUnary (List.range k)).length) ≤
          24 * (M * S ^ D) := by
        have h3 : (k + 1) * ((encP q.1).length + (encList encUnary (List.range k)).length) ≤
            (k + 1) * (16 * S + 2 * S ^ 2 + 4) := Nat.mul_le_mul_left _ (by omega)
        have hlin : (k + 1) * (16 * S + 2 * S ^ 2 + 4) =
            16 * ((k + 1) * S) + 2 * ((k + 1) * S ^ 2) + 4 * (k + 1) := by ring
        have h4 : (k + 1) * (16 * S + 2 * S ^ 2 + 4) ≤ 24 * S ^ D := by rw [hlin]; omega
        exact (h3.trans h4).trans (Nat.mul_le_mul_left 24 hMS_pos)
      have hsp : (k + 1) *
          (k ^ len + (encP q.1).length + (encList encUnary (List.range k)).length) =
          (k + 1) * k ^ len +
            (k + 1) * ((encP q.1).length + (encList encUnary (List.range k)).length) := by
        ring
      omega
    have hRHS : 1000 * (16 ^ D * (M * S ^ D)) ≤ 1000 * 16 ^ D * (M * S ^ D + 1) := by
      have : 1000 * (16 ^ D * (M * S ^ D)) = 1000 * 16 ^ D * (M * S ^ D) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hmul_split : (k + 1) * (200 * (k ^ len + 1) * (2 * k + len + p + qv + 1) ^ (D0 + 1) +
        k ^ len + (encP q.1).length + (encList encUnary (List.range k)).length) =
        (k + 1) * (200 * (k ^ len + 1) * (2 * k + len + p + qv + 1) ^ (D0 + 1)) +
        (k + 1) * (k ^ len + (encP q.1).length + (encList encUnary (List.range k)).length) := by
      ring
    have hRng : (List.range k).length = k := List.length_range
    have hUk : (encUnary k).length = k := by simp [encUnary_apply]
    have hS_MSD : S ≤ M * S ^ D := hS1_le.trans hMS_pos
    change ((encQ q).length +
      ((encQ q).length + ((encQ q).length + ((encUnary k).length + 1) ^ Dr) +
        (k ^ len * 1 + 1 + (encQ q).length + (encQ q).length + 1) * ((encP q.1).length + 1) ^ Di +
        ((List.range k).length + 1) *
          (200 * (k ^ len + 1) * (2 * k + len + p + qv + 1) ^ (D0 + 1) +
            k ^ len + (encP q.1).length + (encList encUnary (List.range k)).length))) +
      (tab.length + k ^ len) ≤ 1000 * 16 ^ D * (M * S ^ D + 1)
    rw [hRng, hUk, mul_one, hmul_split]
    omega
  refine ⟨D, hcomb.mono (1000 * 16 ^ D) (fun q ↦ hts q) (fun q ↦ ?_)⟩
  have h1 := hts q
  have hle : 200 * (q.1.1.1.1 ^ q.1.1.1.2 + 1) *
        (2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ (D0 + 1) +
      q.1.1.1.1 ^ q.1.1.1.2 + (encP q.1).length +
      (encList encUnary (List.range q.1.1.1.1)).length ≤
      ((List.range q.1.1.1.1).length + 1) *
        (200 * (q.1.1.1.1 ^ q.1.1.1.2 + 1) *
            (2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ (D0 + 1) +
          q.1.1.1.1 ^ q.1.1.1.2 + (encP q.1).length +
          (encList encUnary (List.range q.1.1.1.1)).length) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- Polynomial-time computability of the constraint list `validBagConstraints G B`. -/
theorem computableInPolyTime_validBagConstraints :
    ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ validBagConstraints p.1 p.2)
      (encPair encMixedGraphInstance (encList encNat))
      (encList (encPair (encPair encUnary encUnary) encBool)) := by
  let encIn := encPair encMixedGraphInstance (encList encNat)
  let encC := encPair (encPair encUnary encUnary) encBool
  have hlen : ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ p.2.length)
      encIn encUnary :=
        (ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)
  have hrng : ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ List.range p.2.length)
      encIn (encList encUnary) := ComputableInPolyTime.range.comp hlen
  unfold validBagConstraints
  refine ComputableInPolyTime.flatMapWithInput hrng ?_
  let enc1 := encPair encIn encUnary
  refine ComputableInPolyTime.flatMapWithInput
    (hrng.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
  let enc2 := encPair enc1 encUnary
  have hG : ComputableInPolyTime (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      enc2 encMixedGraphInstance := by fun_prop
  have hB : ComputableInPolyTime (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ q.1.1.2)
      enc2 (encList encNat) := by fun_prop
  have hp : ComputableInPolyTime (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ q.1.2)
      enc2 encUnary := by fun_prop
  have hq : ComputableInPolyTime (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ q.2)
      enc2 encUnary := by fun_prop
  have hu : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ q.1.1.2.getD q.1.2 0) enc2 encNat :=
    (ComputableInPolyTime.listGetD 0).comp (hB.prod hp)
  have hv : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ q.1.1.2.getD q.2 0) enc2 encNat :=
    (ComputableInPolyTime.listGetD 0).comp (hB.prod hq)
  have hedge : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦
        bagHasEdgeBool q.1.1.1 (q.1.1.2.getD q.1.2 0) (q.1.1.2.getD q.2 0))
      enc2 encBool := by
    unfold bagHasEdgeBool
    have hne := ComputableInPolyTime.decide_ne hu hv
    have h1 := ComputableInPolyTime.decide_mem
      (encMixedGraphInstance_edges_polyTime hG) (hu.prod hv)
    have h2 := ComputableInPolyTime.decide_mem
      (encMixedGraphInstance_edges_polyTime hG) (hv.prod hu)
    have h3 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem
      (encMixedGraphInstance_arcs_polyTime hG) (hu.prod hv))
    have h4 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem
      (encMixedGraphInstance_arcs_polyTime hG) (hv.prod hu))
    have hall := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_or' h1 h2)) h3) h4
    exact hall.of_enc_eq fun _ ↦ by simp
  have harc : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦
        bagHasArcBool q.1.1.1 (q.1.1.2.getD q.1.2 0) (q.1.1.2.getD q.2 0))
      enc2 encBool := by
    unfold bagHasArcBool
    have hne := ComputableInPolyTime.decide_ne hu hv
    have h1 := ComputableInPolyTime.decide_mem
      (encMixedGraphInstance_arcs_polyTime hG) (hu.prod hv)
    exact (ComputableInPolyTime.bool_and' hne h1).of_enc_eq fun _ ↦ by simp
  have hl1 : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦
        if bagHasEdgeBool q.1.1.1 (q.1.1.2.getD q.1.2 0) (q.1.1.2.getD q.2 0) then
          [((q.1.2, q.2), false)]
        else [])
      enc2 (encList encC) :=
    ComputableInPolyTime.ite' hedge
      (((hp.prod hq).prod (ComputableInPolyTime.const false)).cons'
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have hl2 : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦
        if bagHasArcBool q.1.1.1 (q.1.1.2.getD q.1.2 0) (q.1.1.2.getD q.2 0) then
          [((q.1.2, q.2), true)]
        else [])
      enc2 (encList encC) :=
    ComputableInPolyTime.ite' harc
      (((hp.prod hq).prod (ComputableInPolyTime.const true)).cons'
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.listAppend' hl1 hl2

/-- Linear-in-`k ^ B.length` `ComputableInO` certificate for `validBagTable`. -/
theorem computableInO_validBagTable :
    ∃ D : ℕ, ComputableInO
      (fun q : (MixedGraphInstance × ℕ) × List ℕ ↦ validBagTable q.1.1 q.1.2 q.2)
      (encPair (encPair encMixedGraphInstance encUnary) (encList encNat)) encBits
      (fun q ↦ (q.1.2 ^ q.2.length + 1) *
        ((encPair (encPair encMixedGraphInstance encUnary) (encList encNat) q).length + 1) ^ D)
      (fun q ↦ (q.1.2 ^ q.2.length + 1) *
        ((encPair (encPair encMixedGraphInstance encUnary) (encList encNat) q).length +
          1) ^ D) := by
  obtain ⟨D0, hneq⟩ := computableInO_enforcePair false
  obtain ⟨D1, hlt⟩ := computableInO_enforcePair true
  let encIn := encPair (encPair encMixedGraphInstance encUnary) (encList encNat)
  let In := (MixedGraphInstance × ℕ) × List ℕ
  let encC := encPair (encPair encUnary encUnary) encBool
  let encKL := encPair encUnary encUnary
  have hGB : ComputableInPolyTime (fun q : In ↦ (q.1.1, q.2)) encIn
      (encPair encMixedGraphInstance (encList encNat)) :=
    ((ComputableInPolyTime.fst encMixedGraphInstance encUnary).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have hcs_poly_raw := computableInPolyTime_validBagConstraints.comp hGB
  have hcs_poly : ComputableInPolyTime (fun q : In ↦ validBagConstraints q.1.1 q.2) encIn
      (encList encC) := hcs_poly_raw.of_enc_eq fun _ ↦ rfl
  obtain ⟨Tcs, Scs, hTcs, hScs, hcsO⟩ := hcs_poly.exists_computableInO
  obtain ⟨c_cs1, d_cs1, hc_cs1⟩ := hTcs.exists_le
  obtain ⟨c_cs2, d_cs2, hc_cs2⟩ := hScs.exists_le
  obtain ⟨c_len, d_len, hc_len⟩ := hcs_poly.polyBounded_length.exists_le
  have hkl_poly : ComputableInPolyTime (fun q : In ↦ (q.1.2, q.2.length)) encIn encKL :=
    ((ComputableInPolyTime.snd encMixedGraphInstance encUnary).comp
      (ComputableInPolyTime.fst _ _)).prod
      ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _))
  obtain ⟨Tkl, Skl, hTkl, hSkl, hklO⟩ := hkl_poly.exists_computableInO
  obtain ⟨c_kl1, d_kl1, hc_kl1⟩ := hTkl.exists_le
  obtain ⟨c_kl2, d_kl2, hc_kl2⟩ := hSkl.exists_le
  have hpow_poly : ComputableInPolyTime (fun q : In ↦ q.1.2 ^ q.2.length) encIn encNat :=
    computableInPolyTime_natPowUnaryPair.comp hkl_poly
  have hid : ComputableInO (id : In → In) encIn encIn (fun q ↦ (encIn q).length)
      (fun q ↦ (encIn q).length) := ComputableInO.of_eq (f := id) fun _ ↦ rfl
  obtain ⟨Di, hinit⟩ := computableInO_bvRepeat_proj hid
    (ComputableInO.const (encIn := encIn) (encMid := encBits) [true]) hpow_poly
  let encStep := encPair (encPair encKL encBits) encC
  let StepIn := ((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × Bool)
  have hflag : ComputableInO (fun s : StepIn ↦ s.2.2) encStep encBool
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd (encPair encUnary encUnary) encBool).comp_linear
      (ComputableInO.snd (encPair encKL encBits) encC)
  have harg : ComputableInO (fun s : StepIn ↦ (((s.1.1, s.2.1.1), s.2.1.2), s.1.2))
      encStep (encPair (encPair (encPair encKL encUnary) encUnary) encBits)
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) := by
    have hkl := (ComputableInO.fst encKL encBits).comp_linear
      (ComputableInO.fst (encPair encKL encBits) encC)
    have hacc := (ComputableInO.snd encKL encBits).comp_linear
      (ComputableInO.fst (encPair encKL encBits) encC)
    have hpq := (ComputableInO.fst (encPair encUnary encUnary) encBool).comp_linear
      (ComputableInO.snd (encPair encKL encBits) encC)
    have hp := (ComputableInO.fst encUnary encUnary).comp_linear hpq
    have hq := (ComputableInO.snd encUnary encUnary).comp_linear hpq
    exact (((hkl.prod hp).prod hq).prod hacc).mono 8 (fun _ ↦ by dsimp only [encStep]; omega)
      (fun _ ↦ by dsimp only [encStep]; omega)
  set Dm := max D0 D1 + 2
  have hstep_raw := hflag.ite ((hlt.comp harg).of_enc_eq fun _ ↦ rfl)
    ((hneq.comp harg).of_enc_eq fun _ ↦ rfl)
  have hstep : ComputableInO
      (fun s : StepIn ↦
        if s.2.2 = true then enforceLt s.1.1.1 s.1.1.2 s.2.1.1 s.2.1.2 s.1.2
        else enforceNeq s.1.1.1 s.1.1.2 s.2.1.1 s.2.1.2 s.1.2)
      encStep encBits
      (fun s ↦ 2 * (encStep s).length +
        (s.1.1.1 ^ s.1.1.2 + s.1.2.length + 1) *
          (s.1.1.1 + s.1.1.2 + s.2.1.1 + s.2.1.2 + 1) ^ Dm)
      (fun s ↦ 2 * (encStep s).length +
        (s.1.1.1 ^ s.1.1.2 + s.1.2.length + 1) *
          (s.1.1.1 + s.1.1.2 + s.2.1.1 + s.2.1.2 + 1) ^ Dm) := by
    have hbd : ∀ s : StepIn,
        (encStep s).length +
          (if s.2.2 = true then
            (encStep s).length + (s.1.1.1 ^ s.1.1.2 + s.1.2.length + 1) *
              (s.1.1.1 + s.1.1.2 + s.2.1.1 + s.2.1.2 + 1) ^ D1
          else
            (encStep s).length + (s.1.1.1 ^ s.1.1.2 + s.1.2.length + 1) *
              (s.1.1.1 + s.1.1.2 + s.2.1.1 + s.2.1.2 + 1) ^ D0) ≤
          2 * (encStep s).length +
            (s.1.1.1 ^ s.1.1.2 + s.1.2.length + 1) *
              (s.1.1.1 + s.1.1.2 + s.2.1.1 + s.2.1.2 + 1) ^ Dm := fun s ↦ by
      have h1 : 1 ≤ s.1.1.1 + s.1.1.2 + s.2.1.1 + s.2.1.2 + 1 := by omega
      split_ifs
      · have hle := Nat.pow_le_pow_right h1 (by dsimp only [Dm]; omega : D1 ≤ Dm)
        have hm := Nat.mul_le_mul_left (s.1.1.1 ^ s.1.1.2 + s.1.2.length + 1) hle
        omega
      · have hle := Nat.pow_le_pow_right h1 (by dsimp only [Dm]; omega : D0 ≤ Dm)
        have hm := Nat.mul_le_mul_left (s.1.1.1 ^ s.1.1.2 + s.1.2.length + 1) hle
        omega
    exact (hstep_raw.of_enc_eq fun _ ↦ rfl).mono_le hbd hbd
  have hfold_len : ∀ (k len : ℕ) (cs : List ((ℕ × ℕ) × Bool)) (init : List Bool),
      init.length ≤ k ^ len →
      (cs.foldl (fun acc c ↦
        if c.2 then enforceLt k len c.1.1 c.1.2 acc else enforceNeq k len c.1.1 c.1.2 acc)
        init).length ≤ k ^ len := by
    intro k len cs
    induction cs with
    | nil => intro init h; exact h
    | cons c cs ih =>
      intro init h
      simp only [List.foldl_cons]
      apply ih
      cases c.2
      · simp only [Bool.false_eq_true, ↓reduceIte, enforceNeq, bvAnd_length]
        exact (min_le_left _ _).trans h
      · simp only [↓reduceIte, enforceLt, bvAnd_length]
        exact (min_le_left _ _).trans h
  have hstep_bd : ∀ (q : In) (i : ℕ) (hi : i < (validBagConstraints q.1.1 q.2).length),
      let c := (validBagConstraints q.1.1 q.2)[i]
      let acc := ((validBagConstraints q.1.1 q.2).take i).foldl
        (fun acc c ↦ if c.2 then enforceLt q.1.2 q.2.length c.1.1 c.1.2 acc
          else enforceNeq q.1.2 q.2.length c.1.1 c.1.2 acc)
        (bvRepeat [true] (q.1.2 ^ q.2.length))
      2 * (encStep (((q.1.2, q.2.length), acc), c)).length +
        (q.1.2 ^ q.2.length + acc.length + 1) *
          (q.1.2 + q.2.length + c.1.1 + c.1.2 + 1) ^ Dm ≤
        42 * (q.1.2 ^ q.2.length + 1) * (4 * ((encIn q).length + 1)) ^ Dm := by
    intro q i hi
    have hmem : (validBagConstraints q.1.1 q.2)[i] ∈ validBagConstraints q.1.1 q.2 :=
      List.getElem_mem hi
    set c := (validBagConstraints q.1.1 q.2)[i]
    have hc_lt : c.1.1 < q.2.length ∧ c.1.2 < q.2.length := by
      have h := (mem_validBagConstraints_iff q.1.1 q.2 c.1.1 c.1.2 c.2).mp hmem
      exact ⟨h.1, h.2.1⟩
    have hacc_le : (((validBagConstraints q.1.1 q.2).take i).foldl
        (fun acc c ↦ if c.2 then enforceLt q.1.2 q.2.length c.1.1 c.1.2 acc
          else enforceNeq q.1.2 q.2.length c.1.1 c.1.2 acc)
        (bvRepeat [true] (q.1.2 ^ q.2.length))).length ≤ q.1.2 ^ q.2.length :=
      hfold_len _ _ _ _ (by rw [bvRepeat_length, List.length_singleton, mul_one])
    generalize ((validBagConstraints q.1.1 q.2).take i).foldl
      (fun acc c ↦ if c.2 then enforceLt q.1.2 q.2.length c.1.1 c.1.2 acc
        else enforceNeq q.1.2 q.2.length c.1.1 c.1.2 acc)
      (bvRepeat [true] (q.1.2 ^ q.2.length)) = acc at hacc_le ⊢
    set L := (encIn q).length + 1
    have hk_le : q.1.2 ≤ (encIn q).length := by
      have h1 : q.1.2 = (encUnary q.1.2).length := by simp [encUnary_apply]
      rw [h1]; enc_len [encIn]
    have hB_le : q.2.length ≤ (encIn q).length :=
      (length_le_length_encList encNat q.2).trans (by enc_len [encIn])
    have hsum_le : q.1.2 + q.2.length + c.1.1 + c.1.2 + 1 ≤ 4 * L := by
      dsimp only [L]; omega
    have hLstep : (encStep (((q.1.2, q.2.length), acc), c)).length ≤
        64 * L + 4 * q.1.2 ^ q.2.length := by
      simp only [encStep, encKL, encC, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encBool_apply, List.length_singleton]
      dsimp only [L]; omega
    have hpow : (q.1.2 + q.2.length + c.1.1 + c.1.2 + 1) ^ Dm ≤ (4 * L) ^ Dm :=
      Nat.pow_le_pow_left hsum_le Dm
    have hL_le : 4 * L ≤ (4 * L) ^ Dm := Nat.le_self_pow (by omega) _
    have h1_le : 1 ≤ (4 * L) ^ Dm := Nat.one_le_pow _ _ (by dsimp only [L]; omega)
    have hB : 4 * L ≤ (q.1.2 ^ q.2.length + 1) * (4 * L) ^ Dm :=
      hL_le.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hC : q.1.2 ^ q.2.length ≤ (q.1.2 ^ q.2.length + 1) * (4 * L) ^ Dm :=
      (by omega : q.1.2 ^ q.2.length ≤ q.1.2 ^ q.2.length + 1).trans
        (Nat.le_mul_of_pos_right _ h1_le)
    have hA : (q.1.2 ^ q.2.length + acc.length + 1) *
        (q.1.2 + q.2.length + c.1.1 + c.1.2 + 1) ^ Dm ≤
        2 * ((q.1.2 ^ q.2.length + 1) * (4 * L) ^ Dm) := by
      calc _ ≤ (2 * (q.1.2 ^ q.2.length + 1)) * (4 * L) ^ Dm := Nat.mul_le_mul (by omega) hpow
        _ = 2 * ((q.1.2 ^ q.2.length + 1) * (4 * L) ^ Dm) := by ring
    set U := (q.1.2 ^ q.2.length + 1) * (4 * L) ^ Dm
    change 2 * (encStep (((q.1.2, q.2.length), acc), c)).length +
      (q.1.2 ^ q.2.length + acc.length + 1) * (q.1.2 + q.2.length + c.1.1 + c.1.2 + 1) ^ Dm ≤
      42 * (q.1.2 ^ q.2.length + 1) * (4 * L) ^ Dm
    have h42 : 42 * (q.1.2 ^ q.2.length + 1) * (4 * L) ^ Dm = 42 * U := by dsimp only [U]; ring
    rw [h42]; omega
  have hfold := ComputableInO.foldlWith
    (par := fun q : In ↦ (q.1.2, q.2.length))
    (list := fun q : In ↦ validBagConstraints q.1.1 q.2)
    (init := fun q : In ↦ bvRepeat [true] (q.1.2 ^ q.2.length))
    (step := fun kl acc c ↦
      if c.2 then enforceLt kl.1 kl.2 c.1.1 c.1.2 acc else enforceNeq kl.1 kl.2 c.1.1 c.1.2 acc)
    hklO hcsO hinit hstep
    (R := fun q ↦ 42 * (q.1.2 ^ q.2.length + 1) * (4 * ((encIn q).length + 1)) ^ Dm)
    (Q := fun q ↦ 42 * (q.1.2 ^ q.2.length + 1) * (4 * ((encIn q).length + 1)) ^ Dm)
    (B := fun q ↦ q.1.2 ^ q.2.length)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q _ _ ↦ by
      simp only [encBits_apply]
      exact hfold_len _ _ _ _ (by rw [bvRepeat_length, List.length_singleton, mul_one]))
  set D := max (d_cs1 + d_cs2 + d_kl1 + d_kl2 + d_len + Di + 3) (max Dm d_len + d_len + 2) + 1
  set K := c_kl1 + c_kl2 + c_cs1 + c_cs2 + (c_len + 1) * (42 * 4 ^ Dm + c_len + 10) + 16
  have hts : ∀ q : In,
      let M := q.1.2 ^ q.2.length + 1
      let L := (encIn q).length + 1
      let inner := 42 * M * (4 * L) ^ Dm + q.1.2 ^ q.2.length +
        (encKL (q.1.2, q.2.length)).length + (encList encC (validBagConstraints q.1.1 q.2)).length
      Tkl q + Tcs q +
        (q.1.2 ^ q.2.length * 1 + 1 + (encIn q).length + (encIn q).length + 1) * L ^ Di +
        ((validBagConstraints q.1.1 q.2).length + 1) * inner ≤ K * (M * L ^ D) ∧
      Skl q + Scs q +
        (q.1.2 ^ q.2.length * 1 + 1 + (encIn q).length + (encIn q).length + 1) * L ^ Di +
        inner ≤ K * (M * L ^ D) := by
    intro q
    set L := (encIn q).length + 1
    set M := q.1.2 ^ q.2.length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hLpow : ∀ e ≤ D, L ^ e ≤ L ^ D := fun e he ↦ Nat.pow_le_pow_right hL1 he
    have hcs_enc : (encList encC (validBagConstraints q.1.1 q.2)).length ≤ c_len * L ^ d_len :=
      hc_len q
    have hcs_len : (validBagConstraints q.1.1 q.2).length ≤ c_len * L ^ d_len :=
      (length_le_length_encList encC _).trans hcs_enc
    have hk_le : q.1.2 ≤ (encIn q).length := by
      have h1 : q.1.2 = (encUnary q.1.2).length := by simp [encUnary_apply]
      rw [h1]; enc_len [encIn]
    have hB_le : q.2.length ≤ (encIn q).length :=
      (length_le_length_encList encNat q.2).trans (by enc_len [encIn])
    have hEncKL : (encKL (q.1.2, q.2.length)).length ≤ 4 * L := by
      simp only [encKL, length_encPair, encUnary_apply, List.length_replicate, L]; omega
    have hTkl_le : Tkl q ≤ c_kl1 * (M * L ^ D) :=
      (hc_kl1 q).trans (Nat.mul_le_mul_left _
        ((hLpow d_kl1 (by omega)).trans (Nat.le_mul_of_pos_left _ hM1)))
    have hSkl_le : Skl q ≤ c_kl2 * (M * L ^ D) :=
      (hc_kl2 q).trans (Nat.mul_le_mul_left _
        ((hLpow d_kl2 (by omega)).trans (Nat.le_mul_of_pos_left _ hM1)))
    have hTcs_le : Tcs q ≤ c_cs1 * (M * L ^ D) :=
      (hc_cs1 q).trans (Nat.mul_le_mul_left _
        ((hLpow d_cs1 (by omega)).trans (Nat.le_mul_of_pos_left _ hM1)))
    have hScs_le : Scs q ≤ c_cs2 * (M * L ^ D) :=
      (hc_cs2 q).trans (Nat.mul_le_mul_left _
        ((hLpow d_cs2 (by omega)).trans (Nat.le_mul_of_pos_left _ hM1)))
    have hinit_le : (q.1.2 ^ q.2.length * 1 + 1 + (encIn q).length + (encIn q).length + 1) *
        L ^ Di ≤ 6 * (M * L ^ D) := by
      have h1 : (q.1.2 ^ q.2.length * 1 + 1 + (encIn q).length + (encIn q).length + 1) * L ^ Di ≤
          (4 * M + 2 * L) * L ^ Di := Nat.mul_le_mul_right _ (by dsimp only [M, L]; omega)
      have h2 : 4 * M * L ^ Di ≤ 4 * (M * L ^ D) := by
        calc 4 * M * L ^ Di ≤ 4 * M * L ^ D := Nat.mul_le_mul_left _ (hLpow Di (by omega))
          _ = 4 * (M * L ^ D) := by ring
      have h3 : 2 * L * L ^ Di ≤ 2 * (M * L ^ D) := by
        rw [mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_left 2
          ((hLpow (Di + 1) (by omega)).trans (Nat.le_mul_of_pos_left _ hM1))
      have hdist : (4 * M + 2 * L) * L ^ Di = 4 * M * L ^ Di + 2 * L * L ^ Di := Nat.add_mul _ _ _
      omega
    have h4L : (4 * L) ^ Dm = 4 ^ Dm * L ^ Dm := Nat.mul_pow 4 L Dm
    have hinner : 42 * M * (4 * L) ^ Dm + q.1.2 ^ q.2.length +
        (encKL (q.1.2, q.2.length)).length +
        (encList encC (validBagConstraints q.1.1 q.2)).length ≤
        (42 * 4 ^ Dm + c_len + 6) * (M * L ^ (max Dm d_len + 1)) := by
      have h1 : 42 * M * (4 * L) ^ Dm ≤ 42 * 4 ^ Dm * (M * L ^ (max Dm d_len + 1)) := by
        rw [h4L]
        calc 42 * M * (4 ^ Dm * L ^ Dm) = 42 * 4 ^ Dm * (M * L ^ Dm) := by ring
          _ ≤ 42 * 4 ^ Dm * (M * L ^ (max Dm d_len + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hL1 (by omega)))
      have h2 : q.1.2 ^ q.2.length ≤ M * L ^ (max Dm d_len + 1) :=
        (by dsimp only [M]; omega : q.1.2 ^ q.2.length ≤ M).trans
          (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL1))
      have h3 : (encKL (q.1.2, q.2.length)).length ≤ 4 * (M * L ^ (max Dm d_len + 1)) :=
        hEncKL.trans (Nat.mul_le_mul_left 4 ((Nat.le_self_pow (by omega) L).trans
          (Nat.le_mul_of_pos_left _ hM1)))
      have h4 : (encList encC (validBagConstraints q.1.1 q.2)).length ≤
          c_len * (M * L ^ (max Dm d_len + 1)) :=
        hcs_enc.trans (Nat.mul_le_mul_left c_len
          ((Nat.pow_le_pow_right hL1 (by omega)).trans (Nat.le_mul_of_pos_left _ hM1)))
      set Y := M * L ^ (max Dm d_len + 1)
      have hdist : (42 * 4 ^ Dm + c_len + 6) * Y =
          42 * 4 ^ Dm * Y + c_len * Y + 6 * Y := by ring
      omega
    have hprod : ((validBagConstraints q.1.1 q.2).length + 1) *
        (42 * M * (4 * L) ^ Dm + q.1.2 ^ q.2.length + (encKL (q.1.2, q.2.length)).length +
          (encList encC (validBagConstraints q.1.1 q.2)).length) ≤
        (c_len + 1) * (42 * 4 ^ Dm + c_len + 6) * (M * L ^ D) := by
      have hcs1 : (validBagConstraints q.1.1 q.2).length + 1 ≤ (c_len + 1) * L ^ d_len := by
        have hLd : 1 ≤ L ^ d_len := Nat.one_le_pow _ _ hL1
        calc (validBagConstraints q.1.1 q.2).length + 1 ≤ c_len * L ^ d_len + L ^ d_len := by omega
          _ = (c_len + 1) * L ^ d_len := by rw [Nat.add_mul, one_mul]
      calc ((validBagConstraints q.1.1 q.2).length + 1) *
            (42 * M * (4 * L) ^ Dm + q.1.2 ^ q.2.length + (encKL (q.1.2, q.2.length)).length +
              (encList encC (validBagConstraints q.1.1 q.2)).length)
          ≤ ((c_len + 1) * L ^ d_len) *
              ((42 * 4 ^ Dm + c_len + 6) * (M * L ^ (max Dm d_len + 1))) :=
            Nat.mul_le_mul hcs1 hinner
        _ = (c_len + 1) * (42 * 4 ^ Dm + c_len + 6) *
              (M * (L ^ d_len * L ^ (max Dm d_len + 1))) := by ring
        _ = (c_len + 1) * (42 * 4 ^ Dm + c_len + 6) *
              (M * L ^ (d_len + (max Dm d_len + 1))) := by rw [← pow_add]
        _ ≤ (c_len + 1) * (42 * 4 ^ Dm + c_len + 6) * (M * L ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M (hLpow _ (by omega)))
    have hinner_sp : 42 * M * (4 * L) ^ Dm + q.1.2 ^ q.2.length +
        (encKL (q.1.2, q.2.length)).length +
        (encList encC (validBagConstraints q.1.1 q.2)).length ≤
        (c_len + 1) * (42 * 4 ^ Dm + c_len + 6) * (M * L ^ D) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hprod
    set Z := M * L ^ D
    have hK : K * Z = (c_kl1 + c_kl2 + c_cs1 + c_cs2) * Z +
        ((c_len + 1) * (42 * 4 ^ Dm + c_len + 10) + 16) * Z := by
      dsimp only [K]; rw [← Nat.add_mul, Nat.add_assoc]
    have hZ1 : (c_kl1 + c_kl2 + c_cs1 + c_cs2) * Z =
        c_kl1 * Z + c_kl2 * Z + c_cs1 * Z + c_cs2 * Z := by ring
    have hZ2 : (c_len + 1) * (42 * 4 ^ Dm + c_len + 6) * Z ≤
        (c_len + 1) * (42 * 4 ^ Dm + c_len + 10) * Z :=
      Nat.mul_le_mul_right Z (Nat.mul_le_mul_left _ (by omega))
    have hZ3 : ((c_len + 1) * (42 * 4 ^ Dm + c_len + 10) + 16) * Z =
        (c_len + 1) * (42 * 4 ^ Dm + c_len + 10) * Z + 16 * Z := Nat.add_mul _ _ _
    change Tkl q + Tcs q +
        (q.1.2 ^ q.2.length * 1 + 1 + (encIn q).length + (encIn q).length + 1) * L ^ Di +
        ((validBagConstraints q.1.1 q.2).length + 1) *
          (42 * M * (4 * L) ^ Dm + q.1.2 ^ q.2.length + (encKL (q.1.2, q.2.length)).length +
            (encList encC (validBagConstraints q.1.1 q.2)).length) ≤ K * Z ∧
      Skl q + Scs q +
        (q.1.2 ^ q.2.length * 1 + 1 + (encIn q).length + (encIn q).length + 1) * L ^ Di +
        (42 * M * (4 * L) ^ Dm + q.1.2 ^ q.2.length + (encKL (q.1.2, q.2.length)).length +
          (encList encC (validBagConstraints q.1.1 q.2)).length) ≤ K * Z
    exact ⟨by omega, by omega⟩
  have hfold_eq : ComputableInO (fun q : In ↦ validBagTable q.1.1 q.1.2 q.2) encIn encBits
      (fun q ↦ Tkl q + Tcs q +
        (q.1.2 ^ q.2.length * [true].length + [true].length + (encIn q).length +
          (encIn q).length + 1) * ((encIn q).length + 1) ^ Di +
        ((validBagConstraints q.1.1 q.2).length + 1) *
          (42 * (q.1.2 ^ q.2.length + 1) * (4 * ((encIn q).length + 1)) ^ Dm +
            q.1.2 ^ q.2.length + (encKL (q.1.2, q.2.length)).length +
            (encList encC (validBagConstraints q.1.1 q.2)).length))
      (fun q ↦ Skl q + Scs q +
        (q.1.2 ^ q.2.length * [true].length + [true].length + (encIn q).length +
          (encIn q).length + 1) * ((encIn q).length + 1) ^ Di +
        42 * (q.1.2 ^ q.2.length + 1) * (4 * ((encIn q).length + 1)) ^ Dm +
        q.1.2 ^ q.2.length + (encKL (q.1.2, q.2.length)).length +
        (encList encC (validBagConstraints q.1.1 q.2)).length) :=
    hfold.of_enc_eq fun _ ↦ rfl
  have hT_bd : ∀ q : In,
      Tkl q + Tcs q +
        (q.1.2 ^ q.2.length * [true].length + [true].length + (encIn q).length +
          (encIn q).length + 1) * ((encIn q).length + 1) ^ Di +
        ((validBagConstraints q.1.1 q.2).length + 1) *
          (42 * (q.1.2 ^ q.2.length + 1) * (4 * ((encIn q).length + 1)) ^ Dm +
            q.1.2 ^ q.2.length + (encKL (q.1.2, q.2.length)).length +
            (encList encC (validBagConstraints q.1.1 q.2)).length) ≤
      K * ((q.1.2 ^ q.2.length + 1) * ((encIn q).length + 1) ^ D + 1) := fun q ↦ by
    have h1 := (hts q).1
    have hKle : K * ((q.1.2 ^ q.2.length + 1) * ((encIn q).length + 1) ^ D) ≤
        K * ((q.1.2 ^ q.2.length + 1) * ((encIn q).length + 1) ^ D + 1) :=
      Nat.mul_le_mul_left K (Nat.le_succ _)
    dsimp only [List.length_singleton] at h1 ⊢
    omega
  have hS_bd : ∀ q : In,
      Skl q + Scs q +
        (q.1.2 ^ q.2.length * [true].length + [true].length + (encIn q).length +
          (encIn q).length + 1) * ((encIn q).length + 1) ^ Di +
        42 * (q.1.2 ^ q.2.length + 1) * (4 * ((encIn q).length + 1)) ^ Dm +
        q.1.2 ^ q.2.length + (encKL (q.1.2, q.2.length)).length +
        (encList encC (validBagConstraints q.1.1 q.2)).length ≤
      K * ((q.1.2 ^ q.2.length + 1) * ((encIn q).length + 1) ^ D + 1) := fun q ↦ by
    have h2 := (hts q).2
    have hKle : K * ((q.1.2 ^ q.2.length + 1) * ((encIn q).length + 1) ^ D) ≤
        K * ((q.1.2 ^ q.2.length + 1) * ((encIn q).length + 1) ^ D + 1) :=
      Nat.mul_le_mul_left K (Nat.le_succ _)
    dsimp only [List.length_singleton] at h2 ⊢
    omega
  exact ⟨D, hfold_eq.mono K hT_bd hS_bd⟩

end Papers.arxiv_2604_15274
