module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2608_15836.Algorithm
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.UnboundedGraph
public import Papers.arxiv_2608_15836.UnboundedLemma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15836.Reformulation

/-!
# Unbounded `O(n^5 m_min)` DP and End-to-End `O(n^5 m_min + n^3 m^2 m_min)` Algorithm (Section 5)

Implements the backward dynamic-programming algorithm on the reduced unbounded layered digraph
`G_u^\beta` (`main.tex:564--570`) in `Cslib.Algorithms.Lean.TimeM ℕ`:

* `udpBackwardLoopTime` & `udpSolveFromTablesTime`: exact `O(n^3)` shortest-path DP per `β`.
* `solveUnboundedDPTime_time_le`: exact `O(n^5 m_min)` shortest-path DP complexity across all
  `O(n^2 m_min)` candidate values `β ∈ unboundedBetaCandidates` (`main.tex:568--569`).
* `solveUnboundedRRRSTime_optimal` & `solveUnboundedRRRSTime_time_le`: end-to-end exact
  optimality for `IsOptimalUnboundedRRRS` and `O(n^5 m_min + n^3 m^2 m_min)` arithmetic complexity.
* `unbounded_totalItems_gt_dp_bound`: formal separation witness showing why `O(n^5 m_min)` bounds
  only the DP sweep and cannot bound end-to-end work for arbitrary `m`.
* `theorem_strongly_poly_unbounded_rrrs` & `unbounded_nonvacuity_witness`: neighborhood optimality
  across `inclusionNeighborhood`, `exclusionNeighborhood`, and `symmDiffNeighborhood`, and a
  non-degenerate joint witness on `ℚ`.
-/

public section

namespace Papers.arxiv_2608_15836

open Cslib.Algorithms.Lean

section UnboundedAlgorithm

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- Linear array index `a * (k + 1) + b` of state `(a, b)` in layer `k` of `G_u^\beta`. -/
def ustateIdx (k a b : ℕ) : ℕ := a * (k + 1) + b

private theorem ustateIdx_lt {k a b : ℕ} (ha : a < k + 1) (hb : b < k + 1) :
    ustateIdx k a b < (k + 1) * (k + 1) := by
  have h1 : a * (k + 1) ≤ k * (k + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ ha)
  unfold ustateIdx; nlinarith

private theorem ustateIdx_div {k a b : ℕ} (hb : b < k + 1) :
    ustateIdx k a b / (k + 1) = a := by
  unfold ustateIdx; rw [mul_comm a, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hb, add_zero]

private theorem ustateIdx_mod {k a b : ℕ} (hb : b < k + 1) :
    ustateIdx k a b % (k + 1) = b := by
  unfold ustateIdx; rw [mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- DP value stored at each state in layer `k` of `G_u^\beta`. -/
abbrev UDPVal (K : Type*) := Option (K × List UGammaTag)

/-- Semantic validity of a suffix tag list in `G_u^\beta` from `(k, a, b)`. -/
private def UValidSuffix (inst : RRRSInstance K) (β : K) (k a b : ℕ)
    (hk : k ≤ inst.n) (ha : a < k + 1) (hb : b < k + 1) (tags : List UGammaTag) : Prop :=
  ∃ hlen : tags.length = inst.n - k,
    (∀ t : Fin (inst.n - k),
      IsValidUGamma inst ⟨k + t.1, by omega⟩ β (ugammaVal β (tags[t.1]'(by omega)))) ∧
    (inst.r : K) ≤
      uvertexLabel inst.r β (ULayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ ⟨a, ha⟩ ⟨b, hb⟩) +
      ∑ t : Fin (inst.n - k), ugammaVal β (tags[t.1]'(by omega))

/-- Suffix arc cost in `G_u^\beta`. -/
private def usuffixCost (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k ≤ inst.n)
    (tags : List UGammaTag) : K :=
  ∑ t : Fin (inst.n - k),
    ugroupArcCost inst ⟨k + t.1, by omega⟩ β (ugammaVal β (tags.getD t.1 UGammaTag.zero))

/-- Base layer `k = n` of the unbounded backward DP in `O(n^2)` time. -/
def udpBaseLayerTime (inst : RRRSInstance K) (β : K) : TimeM ℕ (Array (UDPVal K)) :=
  let w := inst.n + 1
  buildArrayTime (w * w) fun idx ↦
    let a := idx.1 / w
    let b := idx.1 % w
    let lab : K := (a : K) * (1 - ((Nat.floor β⁻¹ : ℕ) : K) * β) + (b : K) * β
    if (inst.r : K) ≤ lab then (⟨some (0, []), 1⟩ : TimeM ℕ (UDPVal K)) else ⟨none, 1⟩

/-- Relax all 3 outgoing `UGammaTag` transitions from `(k, a, b)` in `O(1)` time. -/
def urelaxTagsTime (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k < inst.n)
    (a b : ℕ) (tab : UGroupArcTable K (inst.m ⟨k, hk⟩)) (nextLayer : Array (UDPVal K)) :
    List UGammaTag → UDPVal K → TimeM ℕ (UDPVal K)
  | [], acc => ⟨acc, 1⟩
  | tag :: rest, acc =>
    let γ := ugammaVal β tag
    let nextAcc :=
      if IsValidUGamma inst ⟨k, hk⟩ β γ then
        let nextIdx := ustateIdx (k + 1) (a + ugammaAInc tag) (b + ugammaBInc tag)
        match nextLayer.getD nextIdx none with
        | none => acc
        | some (tailCost, tailTags) =>
          optMin acc (some ((tab.lookup tag).1 + tailCost, tag :: tailTags))
      else acc
    let res := urelaxTagsTime inst β k hk a b tab nextLayer rest nextAcc
    ⟨res.ret, res.time + 1⟩

/-- Single backward DP step from layer `k + 1` to layer `k` in `O((k + 1)^2)` time. -/
def udpStepLayerTime (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k < inst.n)
    (tab : UGroupArcTable K (inst.m ⟨k, hk⟩)) (nextLayer : Array (UDPVal K)) :
    TimeM ℕ (Array (UDPVal K)) :=
  let w := k + 1
  buildArrayTime (w * w) fun idx ↦
    urelaxTagsTime inst β k hk (idx.1 / w) (idx.1 % w) tab nextLayer allUGammaTags none

/-- Backward DP loop from layer `n` down to `n - d` in `O(d * n^2)` time. -/
def udpBackwardLoopTime (inst : RRRSInstance K) (β : K)
    (tables : ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)) :
    (d : ℕ) → (hd : d ≤ inst.n) → TimeM ℕ (Array (UDPVal K))
  | 0, _ => udpBaseLayerTime inst β
  | d + 1, hd => do
    let nextLayer ← udpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)
    let k := inst.n - (d + 1)
    have hk : k < inst.n := by omega
    udpStepLayerTime inst β k hk (tables ⟨k, hk⟩) nextLayer

private def IsOptimalUDPLayer (inst : RRRSInstance K) (β : K) (k : ℕ) (hk : k ≤ inst.n)
    (arr : Array (UDPVal K)) : Prop :=
  arr.size = (k + 1) * (k + 1) ∧
  ∀ (a : ℕ) (ha : a < k + 1) (b : ℕ) (hb : b < k + 1),
    let entry := arr.getD (ustateIdx k a b) none
    (∀ c tags, entry = some (c, tags) →
      UValidSuffix inst β k a b hk ha hb tags ∧ c = usuffixCost inst β k hk tags) ∧
    (∀ tags, UValidSuffix inst β k a b hk ha hb tags →
      ∃ p, entry = some p ∧ p.1 ≤ usuffixCost inst β k hk tags)

private theorem uvalidSuffix_cons_iff {inst : RRRSInstance K} {β : K}
    {k a b : ℕ} (hk : k < inst.n) (ha : a < k + 1) (hb : b < k + 1)
    (tag : UGammaTag) (rest : List UGammaTag) :
    let a' := a + ugammaAInc tag
    let b' := b + ugammaBInc tag
    have ha' : a' < (k + 1) + 1 := by
      cases tag <;> (simp only [a', ugammaAInc_zero, ugammaAInc_beta, ugammaAInc_rem]; omega)
    have hb' : b' < (k + 1) + 1 := by
      cases tag <;> (simp only [b', ugammaBInc_zero, ugammaBInc_beta, ugammaBInc_rem]; omega)
    UValidSuffix inst β k a b (Nat.le_of_lt hk) ha hb (tag :: rest) ↔
      IsValidUGamma inst ⟨k, hk⟩ β (ugammaVal β tag) ∧
      UValidSuffix inst β (k + 1) a' b' hk ha' hb' rest := by
  intro a' b' ha' hb'
  have hstep : uvertexLabel inst.r β
      (ULayeredVertex.state ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⟨a', ha'⟩ ⟨b', hb'⟩) =
      uvertexLabel inst.r β
        (ULayeredVertex.state ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ⟨a, ha⟩ ⟨b, hb⟩) +
      ugammaVal β tag :=
    by
      rw [← ustepState_eq (i := ⟨k, by omega⟩) hk ⟨a, ha⟩ ⟨b, hb⟩ tag ha' hb']
      exact ustepState_label inst.r β (i := ⟨k, by omega⟩) hk ⟨a, ha⟩ ⟨b, hb⟩ tag
  have hsub : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
  constructor
  · rintro ⟨hlen, hval, hsum⟩
    have hlen_rest : rest.length = inst.n - (k + 1) := by
      simp only [List.length_cons] at hlen; omega
    refine ⟨by simpa using hval ⟨0, by omega⟩, hlen_rest, ?_, ?_⟩
    · intro t
      have hidx : (⟨k + (t.1 + 1), by omega⟩ : Fin inst.n) = ⟨k + 1 + t.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [hidx] using hval ⟨t.1 + 1, by omega⟩
    · let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hsub
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ] at hsum
      have h0 : (e.symm 0).1 = 0 := rfl
      have hs : ∀ t : Fin (inst.n - (k + 1)), (e.symm t.succ).1 = t.1 + 1 := fun _ ↦ rfl
      simp only [h0, hs, List.getElem_cons_zero, List.getElem_cons_succ] at hsum
      linarith
  · rintro ⟨hvt, hlen_rest, hval_rest, hsum_rest⟩
    refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro t
      rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
      · have hfin : (⟨k + t.1, by omega⟩ : Fin inst.n) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        simp only [ht0, List.getElem_cons_zero]; simpa [hfin] using hvt
      · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt htpos)
        simp only [hs, List.getElem_cons_succ]
        have hfin : (⟨k + (s + 1), by omega⟩ : Fin inst.n) = ⟨k + 1 + s, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [hfin] using hval_rest ⟨s, by omega⟩
    · let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hsub
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
      have h0 : (e.symm 0).1 = 0 := rfl
      have hs : ∀ t : Fin (inst.n - (k + 1)), (e.symm t.succ).1 = t.1 + 1 := fun _ ↦ rfl
      simp only [h0, hs, List.getElem_cons_zero, List.getElem_cons_succ]
      linarith

omit [IsStrictOrderedRing K] in
private theorem usuffixCost_cons {inst : RRRSInstance K} {β : K} {k : ℕ} (hk : k < inst.n)
    (tag : UGammaTag) (rest : List UGammaTag) :
    usuffixCost inst β k (Nat.le_of_lt hk) (tag :: rest) =
      ugroupArcCost inst ⟨k, hk⟩ β (ugammaVal β tag) + usuffixCost inst β (k + 1) hk rest := by
  have hsub : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
  let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hsub
  unfold usuffixCost
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hfin : (⟨k + (e.symm 0).1, by omega⟩ : Fin inst.n) = ⟨k, hk⟩ := Fin.ext (by simp [e])
    have h0 : (e.symm 0).1 = 0 := rfl
    rw [hfin, h0]; rfl
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfin : (⟨k + (e.symm t.succ).1, by omega⟩ : Fin inst.n) = ⟨k + 1 + t.1, by omega⟩ :=
      Fin.ext (by dsimp [e]; omega)
    have hs : (e.symm t.succ).1 = t.1 + 1 := rfl
    rw [hfin, hs]; rfl

private theorem urelaxTagsTime_spec {inst : RRRSInstance K} {β : K} {k : ℕ} (hk : k < inst.n)
    {a b : ℕ} (ha : a < k + 1) (hb : b < k + 1)
    {tab : UGroupArcTable K (inst.m ⟨k, hk⟩)}
    (htab : ∀ tag : UGammaTag, (tab.lookup tag).1 = ugroupArcCost inst ⟨k, hk⟩ β (ugammaVal β tag))
    {nextLayer : Array (UDPVal K)} (hnext : IsOptimalUDPLayer inst β (k + 1) hk nextLayer)
    (candTags : List UGammaTag) (acc : UDPVal K)
    (hacc_sound : ∀ c tags, acc = some (c, tags) →
      UValidSuffix inst β k a b (Nat.le_of_lt hk) ha hb tags ∧
      c = usuffixCost inst β k (Nat.le_of_lt hk) tags) :
    let res := (urelaxTagsTime inst β k hk a b tab nextLayer candTags acc).ret
    (∀ c tags, res = some (c, tags) →
      UValidSuffix inst β k a b (Nat.le_of_lt hk) ha hb tags ∧
      c = usuffixCost inst β k (Nat.le_of_lt hk) tags) ∧
    (∀ c0 t0, acc = some (c0, t0) → ∃ p, res = some p ∧ p.1 ≤ c0) ∧
    (∀ tag ∈ candTags, ∀ rest,
      UValidSuffix inst β k a b (Nat.le_of_lt hk) ha hb (tag :: rest) →
      ∃ p, res = some p ∧ p.1 ≤ usuffixCost inst β k (Nat.le_of_lt hk) (tag :: rest)) := by
  induction candTags generalizing acc with
  | nil =>
    exact ⟨hacc_sound, fun c0 t0 h0 ↦ ⟨(c0, t0), h0, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons tag restTags ih =>
    simp only [urelaxTagsTime]
    let a' := a + ugammaAInc tag
    let b' := b + ugammaBInc tag
    have ha' : a' < (k + 1) + 1 := by
      cases tag <;> (simp only [a', ugammaAInc_zero, ugammaAInc_beta, ugammaAInc_rem]; omega)
    have hb' : b' < (k + 1) + 1 := by
      cases tag <;> (simp only [b', ugammaBInc_zero, ugammaBInc_beta, ugammaBInc_rem]; omega)
    let nextAcc : UDPVal K :=
      if IsValidUGamma inst ⟨k, hk⟩ β (ugammaVal β tag) then
        match nextLayer.getD (ustateIdx (k + 1) a' b') none with
        | none => acc
        | some (tailCost, tailTags) =>
          optMin acc (some ((tab.lookup tag).1 + tailCost, tag :: tailTags))
      else acc
    have hnextAcc_sound : ∀ c tags, nextAcc = some (c, tags) →
        UValidSuffix inst β k a b (Nat.le_of_lt hk) ha hb tags ∧
        c = usuffixCost inst β k (Nat.le_of_lt hk) tags := by
      intro c tags hEq
      dsimp only [nextAcc] at hEq
      split_ifs at hEq with hvt
      · cases hlook : nextLayer.getD (ustateIdx (k + 1) a' b') none with
        | none => rw [hlook] at hEq; exact hacc_sound c tags hEq
        | some q =>
          rcases q with ⟨tailCost, tailTags⟩
          rw [hlook] at hEq
          rcases optMin_eq_some_or hEq with h1 | h2
          · exact hacc_sound c tags h1
          · cases h2
            obtain ⟨hvt', hct'⟩ := (hnext.2 a' ha' b' hb').1 tailCost tailTags hlook
            exact ⟨(uvalidSuffix_cons_iff hk ha hb tag tailTags).mpr ⟨hvt, hvt'⟩,
              by rw [usuffixCost_cons hk, htab tag, hct']⟩
      · exact hacc_sound c tags hEq
    have hnextAcc_le : ∀ c0 t0, acc = some (c0, t0) → ∃ p, nextAcc = some p ∧ p.1 ≤ c0 := by
      intro c0 t0 h0
      dsimp only [nextAcc]
      split_ifs with hvt
      · cases nextLayer.getD (ustateIdx (k + 1) a' b') none with
        | none => exact ⟨(c0, t0), h0, le_rfl⟩
        | some _ => exact optMin_le_left h0
      · exact ⟨(c0, t0), h0, le_rfl⟩
    have hih := ih nextAcc hnextAcc_sound
    refine ⟨hih.1, ?_, ?_⟩
    · intro c0 t0 h0
      obtain ⟨q, hq, hqle⟩ := hnextAcc_le c0 t0 h0
      obtain ⟨p, hp, hple⟩ := hih.2.1 q.1 q.2 hq
      exact ⟨p, hp, hple.trans hqle⟩
    · intro t ht rest hvalid
      rcases List.mem_cons.mp ht with hteq | hmem
      · subst hteq
        obtain ⟨hvt, hvalid_rest⟩ := (uvalidSuffix_cons_iff hk ha hb t rest).mp hvalid
        obtain ⟨q, hq_eq, hq_le⟩ := (hnext.2 a' ha' b' hb').2 rest hvalid_rest
        have hcand : ∃ p1, nextAcc = some p1 ∧
            p1.1 ≤ usuffixCost inst β k (Nat.le_of_lt hk) (t :: rest) := by
          dsimp only [nextAcc]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvt h), hq_eq]
          obtain ⟨p1, hp1, hp1_le⟩ := optMin_le_right
            (x := acc) (c := (tab.lookup t).1 + q.1) (a := t :: q.2) rfl
          refine ⟨p1, hp1, ?_⟩
          rw [usuffixCost_cons hk, ← htab t]; linarith
        obtain ⟨p1, hp1, hp1_le⟩ := hcand
        obtain ⟨p, hp, hp_le⟩ := hih.2.1 p1.1 p1.2 hp1
        exact ⟨p, hp, hp_le.trans hp1_le⟩
      · exact hih.2.2 t hmem rest hvalid

private theorem udpBackwardLoopTime_spec {inst : RRRSInstance K} {β : K}
    {tables : ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)}
    (htables : ∀ (i : Fin inst.n) (tag : UGammaTag),
      (tables i).lookup tag =
        (ugroupArcCost inst i β (ugammaVal β tag), ugroupArcItem inst i β (ugammaVal β tag)))
    (d : ℕ) (hd : d ≤ inst.n) :
    IsOptimalUDPLayer inst β (inst.n - d) (Nat.sub_le inst.n d)
      (udpBackwardLoopTime inst β tables d hd).ret := by
  induction d with
  | zero =>
    simp only [udpBackwardLoopTime, Nat.sub_zero]
    refine ⟨buildArrayTime_size _ _, fun a ha b hb ↦ ?_⟩
    have hlt : ustateIdx inst.n a b < (inst.n + 1) * (inst.n + 1) := ustateIdx_lt ha hb
    have hget : (udpBaseLayerTime inst β).ret.getD (ustateIdx inst.n a b) none =
        if (inst.r : K) ≤ uvertexLabel inst.r β
            (ULayeredVertex.state ⟨inst.n, Nat.lt_succ_self inst.n⟩ ⟨a, ha⟩ ⟨b, hb⟩)
        then some (0, []) else none := by
      dsimp only [udpBaseLayerTime]
      rw [buildArrayTime_getD _ _ _ hlt]
      simp only [ustateIdx_div hb, ustateIdx_mod hb, uvertexLabel_state]
      split_ifs <;> rfl
    rw [hget]
    constructor
    · intro c tags hEq
      split_ifs at hEq with hr
      cases hEq
      refine ⟨⟨by simp, fun t ↦ absurd t.2 (by omega), by simpa [Nat.sub_self] using hr⟩,
        by simp [usuffixCost]⟩
    · intro tags ⟨_, _, hr⟩
      have hlab : (inst.r : K) ≤ uvertexLabel inst.r β
          (ULayeredVertex.state ⟨inst.n, Nat.lt_succ_self inst.n⟩ ⟨a, ha⟩ ⟨b, hb⟩) := by
        simpa [Nat.sub_self] using hr
      simp only [hlab, ↓reduceIte]
      exact ⟨(0, []), rfl, by simp [usuffixCost]⟩
  | succ d ih =>
    simp only [udpBackwardLoopTime, TimeM.ret_bind]
    have hprev := ih (Nat.le_of_succ_le hd)
    have hk : inst.n - (d + 1) < inst.n := by omega
    have hsucc : inst.n - (d + 1) + 1 = inst.n - d := by omega
    have hprev' : IsOptimalUDPLayer inst β (inst.n - (d + 1) + 1) hk
        (udpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret := by
      simpa [hsucc] using hprev
    refine ⟨buildArrayTime_size _ _, fun a ha b hb ↦ ?_⟩
    let k := inst.n - (d + 1)
    have hlt : ustateIdx k a b < (k + 1) * (k + 1) := ustateIdx_lt ha hb
    have hget : (udpStepLayerTime inst β k hk (tables ⟨k, hk⟩)
        (udpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret).ret.getD
        (ustateIdx k a b) none =
        (urelaxTagsTime inst β k hk a b (tables ⟨k, hk⟩)
          (udpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret
          allUGammaTags none).ret := by
      dsimp only [udpStepLayerTime]
      rw [buildArrayTime_getD _ _ _ hlt]
      have hb' : b < k + 1 := hb
      simp only [ustateIdx_div hb', ustateIdx_mod hb']
    rw [hget]
    have hrel := urelaxTagsTime_spec hk ha hb
      (fun tag ↦ congrArg Prod.fst (htables ⟨k, hk⟩ tag)) hprev' allUGammaTags none
      (fun _ _ h ↦ by cases h)
    refine ⟨hrel.1, fun tags hvalid ↦ ?_⟩
    cases tags with
    | nil => obtain ⟨hlen, _, _⟩ := hvalid; simp only [List.length_nil] at hlen; omega
    | cons tag rest => exact hrel.2.2 tag (mem_allUGammaTags tag) rest hvalid

omit [IsStrictOrderedRing K] in
/-- Cubic `O(n^3)` time bound for the unbounded backward DP for one candidate `β` (`main.tex:568`).
-/
theorem udpBackwardLoopTime_time_le (inst : RRRSInstance K) (β : K)
    (tables : ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)) (d : ℕ) (hd : d ≤ inst.n) :
    (udpBackwardLoopTime inst β tables d hd).time ≤
      (d + 1) * (6 * (inst.n + 1) ^ 2 + 2) := by
  have hrel_le : ∀ (k : ℕ) (hk : k < inst.n) (a b : ℕ) (tab : UGroupArcTable K (inst.m ⟨k, hk⟩))
      (next : Array (UDPVal K)) (tags : List UGammaTag) (acc : UDPVal K),
      (urelaxTagsTime inst β k hk a b tab next tags acc).time ≤ tags.length + 1 := by
    intro k hk a b tab next tags
    induction tags with
    | nil => intro acc; simp [urelaxTagsTime]
    | cons _ _ ih =>
      intro acc; simp only [urelaxTagsTime, List.length_cons]
      exact Nat.add_le_add_right (ih _) 1
  induction d with
  | zero =>
    simp only [udpBackwardLoopTime, udpBaseLayerTime]
    have h := buildArrayTime_time_le ((inst.n + 1) * (inst.n + 1))
      (fun idx ↦
        let w := inst.n + 1
        let a := idx.1 / w
        let b := idx.1 % w
        let lab : K := (a : K) * (1 - ((Nat.floor β⁻¹ : ℕ) : K) * β) + (b : K) * β
        if (inst.r : K) ≤ lab then (⟨some (0, []), 1⟩ : TimeM ℕ (UDPVal K)) else ⟨none, 1⟩)
      1 (fun _ ↦ by dsimp only; split_ifs <;> exact le_rfl)
    exact h.trans (by nlinarith)
  | succ d ih =>
    simp only [udpBackwardLoopTime, TimeM.time_bind]
    have h1 := ih (Nat.le_of_succ_le hd)
    let k := inst.n - (d + 1)
    have hk : k < inst.n := by omega
    have hstep : (udpStepLayerTime inst β k hk (tables ⟨k, hk⟩)
        (udpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret).time ≤
        (k + 1) * (k + 1) * 6 + 2 := by
      simp only [udpStepLayerTime]
      exact buildArrayTime_time_le ((k + 1) * (k + 1))
        (fun idx ↦ urelaxTagsTime inst β k hk (idx.1 / (k + 1)) (idx.1 % (k + 1))
          (tables ⟨k, hk⟩) (udpBackwardLoopTime inst β tables d (Nat.le_of_succ_le hd)).ret
          allUGammaTags none)
        4 (fun idx ↦ by
          simpa using hrel_le k hk (idx.1 / (k + 1)) (idx.1 % (k + 1)) (tables ⟨k, hk⟩) _
            allUGammaTags none)
    have hkle : (k + 1) * (k + 1) ≤ (inst.n + 1) ^ 2 := by
      have : k + 1 ≤ inst.n + 1 := by omega
      nlinarith
    nlinarith

/-- Solve the unbounded shortest-path DP for one fixed `β` given its `n` group arc tables in
`O(n^3)` time. -/
def udpSolveFromTablesTime (inst : RRRSInstance K) (β : K)
    (tables : ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)) :
    TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))) :=
  do
    let layer0 ← udpBackwardLoopTime inst β tables inst.n le_rfl
    match layer0.getD 0 none with
    | none => ⟨none, 1⟩
    | some (pathC, tags) =>
      let σ : ∀ i : Fin inst.n, Fin (inst.m i) := fun i ↦
        ((tables i).lookup (tags.getD i.1 UGammaTag.zero)).2
      ⟨some (pathC + β * inst.gamma, σ), inst.n + 1⟩

omit [IsStrictOrderedRing K] in
/-- Cubic `O(n^3)` shortest-path DP time bound per candidate `β` (`main.tex:568`). -/
theorem udpSolveFromTablesTime_time_le (inst : RRRSInstance K) (β : K)
    (tables : ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)) :
    (udpSolveFromTablesTime inst β tables).time ≤ 9 * (inst.n + 1) ^ 3 := by
  simp only [udpSolveFromTablesTime, TimeM.time_bind]
  have h1 := udpBackwardLoopTime_time_le inst β tables inst.n le_rfl
  have h2 : (match (udpBackwardLoopTime inst β tables inst.n le_rfl).ret.getD 0 none with
    | none => (⟨none, 1⟩ : TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))))
    | some (pathC, tags) =>
      ⟨some (pathC + β * inst.gamma, fun i ↦ ((tables i).lookup (tags.getD i.1 UGammaTag.zero)).2),
        inst.n + 1⟩).time ≤ inst.n + 1 := by
    cases (udpBackwardLoopTime inst β tables inst.n le_rfl).ret.getD 0 none with
    | none => dsimp only; omega
    | some q => rcases q with ⟨_, _⟩; dsimp only; exact le_rfl
  have hpos : 1 ≤ (inst.n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
  nlinarith

/-- Sweep `udpSolveFromTablesTime` across a list of `β` candidates (graph DP phase only). -/
def usweepDPOnlyTime (inst : RRRSInstance K)
    (tableGen : K → ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)) :
    List K → Option (K × (∀ i : Fin inst.n, Fin (inst.m i))) →
      TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i))))
  | [], acc => ⟨acc, 1⟩
  | β :: rest, acc => do
    let cand ← udpSolveFromTablesTime inst β (tableGen β)
    usweepDPOnlyTime inst tableGen rest (optMin acc cand)

/-- Complete `O(n^5 m_min)` shortest-path DP sweep across all `β ∈ unboundedBetaCandidates`
(`main.tex:568--569`). -/
def solveUnboundedDPTime (inst : RRRSInstance K)
    (tableGen : K → ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)) :
    TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))) :=
  usweepDPOnlyTime inst tableGen (unboundedBetaCandidates inst.n inst.minGroupSize inst.r) none

omit [IsStrictOrderedRing K] in
/-- Exact `O(n^5 m_min)` complexity bound for the unbounded layered-graph DP sweep across all
`O(n^2 m_min)` candidate values `β ∈ B_u` (`main.tex:568--569`). -/
theorem solveUnboundedDPTime_time_le (inst : RRRSInstance K)
    (tableGen : K → ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)) :
    (solveUnboundedDPTime inst tableGen).time ≤
      28 * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) := by
  have hsw : ∀ (betas : List K) (acc : Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))),
      (usweepDPOnlyTime inst tableGen betas acc).time ≤
        betas.length * (9 * (inst.n + 1) ^ 3) + 1 := by
    intro betas
    induction betas with
    | nil => intro acc; simp [usweepDPOnlyTime]
    | cons β rest ih =>
      intro acc
      simp only [usweepDPOnlyTime, TimeM.time_bind, List.length_cons]
      have h1 := udpSolveFromTablesTime_time_le inst β (tableGen β)
      have h2 := ih (optMin acc (udpSolveFromTablesTime inst β (tableGen β)).ret)
      nlinarith
  have hlen := unboundedBetaCandidates_length_le (K := K) inst.n inst.minGroupSize inst.r
  have hlen3 : (unboundedBetaCandidates (K := K) inst.n inst.minGroupSize inst.r).length ≤
      3 * (inst.n + 1) ^ 2 * (inst.minGroupSize + 1) := by
    have h1 : inst.n * (inst.minGroupSize + 1) + 1 ≤
        (inst.n + 1) * (inst.minGroupSize + 1) := by nlinarith
    have h2 : (inst.n + 1) * (inst.n * (inst.minGroupSize + 1) + 1) ≤
        (inst.n + 1) ^ 2 * (inst.minGroupSize + 1) := by
      have := Nat.mul_le_mul_left (inst.n + 1) h1; nlinarith
    have h3 : inst.minGroupSize ≤ (inst.n + 1) ^ 2 * (inst.minGroupSize + 1) := by
      have : 1 ≤ (inst.n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      nlinarith
    nlinarith
  have hmain := hsw (unboundedBetaCandidates inst.n inst.minGroupSize inst.r) none
  have hprod : (unboundedBetaCandidates (K := K) inst.n inst.minGroupSize inst.r).length *
      (9 * (inst.n + 1) ^ 3) ≤ 27 * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) := by
    have := Nat.mul_le_mul_right (9 * (inst.n + 1) ^ 3) hlen3
    nlinarith
  have hpos : 1 ≤ (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  unfold solveUnboundedDPTime
  nlinarith

/-- Compute all `n` `UGroupArcTable`s for fixed `β` in `O(n m^2)` time. -/
private def utransportTable {inst : RRRSInstance K} {i j : Fin inst.n} (h : i = j)
    (t : UGroupArcTable K (inst.m i)) : UGroupArcTable K (inst.m j) :=
  h ▸ t

omit [IsStrictOrderedRing K] [FloorSemiring K] in
private theorem utransportTable_lookup {inst : RRRSInstance K} {i j : Fin inst.n} (h : i = j)
    (t : UGroupArcTable K (inst.m i)) (tag : UGammaTag) :
    (utransportTable h t).lookup tag = h ▸ (t.lookup tag) := by
  subst h; rfl

/-- Compute all `n` `UGroupArcTable`s for fixed `β`. -/
def computeAllUGroupTablesLoopTime (inst : RRRSInstance K) (β : K) :
    (k : ℕ) → (hk : k ≤ inst.n) →
      TimeM ℕ (∀ i : Fin k, UGroupArcTable K (inst.m ⟨i.1, lt_of_lt_of_le i.2 hk⟩))
  | 0, _ => ⟨fun i ↦ Fin.elim0 i, 1⟩
  | k + 1, hk => do
    let prev ← computeAllUGroupTablesLoopTime inst β k (Nat.le_of_succ_le hk)
    let tab ← computeUGroupArcCostsTime inst ⟨k, hk⟩ β
    ⟨fun i ↦
      if hi : i.1 < k then prev ⟨i.1, hi⟩
      else utransportTable (Fin.ext (show k = i.1 by omega)) tab, 1⟩

omit [IsStrictOrderedRing K] in
private theorem computeAllUGroupTablesLoopTime_spec (inst : RRRSInstance K) (β : K)
    (k : ℕ) (hk : k ≤ inst.n) (i : Fin k) (tag : UGammaTag) :
    ((computeAllUGroupTablesLoopTime inst β k hk).ret i).lookup tag =
      (ugroupArcCost inst ⟨i.1, lt_of_lt_of_le i.2 hk⟩ β (ugammaVal β tag),
       ugroupArcItem inst ⟨i.1, lt_of_lt_of_le i.2 hk⟩ β (ugammaVal β tag)) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [computeAllUGroupTablesLoopTime, TimeM.ret_bind]
    split_ifs with hi
    · exact ih (Nat.le_of_succ_le hk) ⟨i.1, hi⟩
    · have hfin : (⟨k, hk⟩ : Fin inst.n) = ⟨i.1, lt_of_lt_of_le i.2 hk⟩ :=
        Fin.ext (by dsimp; omega)
      rw [utransportTable_lookup hfin]
      have hspec := computeUGroupArcCostsTime_spec inst ⟨k, hk⟩ β tag
      have hgen : ∀ (q : Fin inst.n) (hq : (⟨k, hk⟩ : Fin inst.n) = q),
          hq ▸ ((computeUGroupArcCostsTime inst ⟨k, hk⟩ β).ret.lookup tag) =
            (ugroupArcCost inst q β (ugammaVal β tag),
              ugroupArcItem inst q β (ugammaVal β tag)) := by
        intro q hq; subst hq; exact hspec
      exact hgen ⟨i.1, lt_of_lt_of_le i.2 hk⟩ hfin

/-- Solve one candidate `β` end-to-end (computing all `n` 3-entry arc tables + backward DP). -/
def udpSolveForBetaTime (inst : RRRSInstance K) (β : K) :
    TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))) :=
  do
    let tables ← computeAllUGroupTablesLoopTime inst β inst.n le_rfl
    udpSolveFromTablesTime inst β tables

/-- End-to-end sweep across `unboundedBetaCandidates`. -/
def usweepBetaListTime (inst : RRRSInstance K) :
    List K → Option (K × (∀ i : Fin inst.n, Fin (inst.m i))) →
      TimeM ℕ (Option (K × (∀ i : Fin inst.n, Fin (inst.m i))))
  | [], acc => ⟨acc, 1⟩
  | β :: rest, acc => do
    let cand ← udpSolveForBetaTime inst β
    usweepBetaListTime inst rest (optMin acc cand)

/-- Complete end-to-end strongly polynomial-time solver for the unbounded RR-RS problem
(Section 5 of `arXiv:2608.15836`). -/
def solveUnboundedRRRSTime (inst : RRRSInstance K) : TimeM ℕ ((ItemIdx inst → K) × K) :=
  do
    let best ← usweepBetaListTime inst
      (unboundedBetaCandidates inst.n inst.minGroupSize inst.r) none
    match best with
    | none => ⟨(choiceToVec inst fun i ↦ ⟨0, inst.hm i⟩, 0), 1⟩
    | some (v, σ) => ⟨(choiceToVec inst σ, v), 1⟩

private theorem udpSolveFromTablesTime_spec {inst : RRRSInstance K} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1)
    {tables : ∀ i : Fin inst.n, UGroupArcTable K (inst.m i)}
    (htables : ∀ (i : Fin inst.n) (tag : UGammaTag),
      (tables i).lookup tag =
        (ugroupArcCost inst i β (ugammaVal β tag), ugroupArcItem inst i β (ugammaVal β tag))) :
    (∀ val σ, (udpSolveFromTablesTime inst β tables).ret = some (val, σ) →
      ∃ y, UnboundedMipFeasible inst (choiceToVec inst σ) y β ∧
        unboundedMipObj inst (choiceToVec inst σ) y β = val) ∧
    (∀ p : (unboundedLayeredDigraph inst β).Path (ulayeredSource inst.n) (ulayeredSink inst.n),
      ∃ val σ, (udpSolveFromTablesTime inst β tables).ret = some (val, σ) ∧
        val ≤ upathCost inst β p + β * inst.gamma) := by
  have hdp := udpBackwardLoopTime_spec htables inst.n le_rfl
  have hdp0 : IsOptimalUDPLayer inst β 0 (Nat.zero_le inst.n)
      (udpBackwardLoopTime inst β tables inst.n le_rfl).ret := by
    simpa [Nat.sub_self] using hdp
  have h0 := hdp0.2 0 (Nat.zero_lt_succ 0) 0 (Nat.zero_lt_succ 0)
  have hidx0 : ustateIdx 0 0 0 = 0 := rfl
  rw [hidx0] at h0
  set layer0 := (udpBackwardLoopTime inst β tables inst.n le_rfl).ret
  constructor
  · intro val σ hret
    simp only [udpSolveFromTablesTime, TimeM.ret_bind] at hret
    cases hget : layer0.getD 0 none with
    | none =>
      have hget' : (udpBackwardLoopTime inst β tables inst.n le_rfl).ret.getD 0 none = none := hget
      rw [hget'] at hret; cases hret
    | some q =>
      rcases q with ⟨pathC, tags⟩
      have hget' : (udpBackwardLoopTime inst β tables inst.n le_rfl).ret.getD 0 none =
          some (pathC, tags) := hget
      rw [hget'] at hret; simp only at hret; cases hret
      obtain ⟨⟨hlen, hval_t, hsum_t⟩, hcost_eq⟩ := h0.1 pathC tags hget
      let tagFn : Fin inst.n → UGammaTag := fun i ↦ tags.getD i.1 UGammaTag.zero
      have htag_get : ∀ i : Fin inst.n, tagFn i = tags[i.1]'(by omega) := fun i ↦ by
        simp only [tagFn]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.1 < tags.length),
          Option.getD_some]
      have hvalid_fn : ∀ i : Fin inst.n, IsValidUGamma inst i β (ugammaVal β (tagFn i)) :=
        fun i ↦ by
        rw [htag_get i]; simpa using hval_t ⟨i.1, by omega⟩
      have hsum_fn : (inst.r : K) ≤ ∑ i : Fin inst.n, ugammaVal β (tagFn i) := by
        have hlab0 : uvertexLabel inst.r β (ULayeredVertex.state ⟨0, Nat.zero_lt_succ inst.n⟩
            ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by
          rw [uvertexLabel_state]; simp
        rw [hlab0, zero_add] at hsum_t
        let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
        rw [← Equiv.sum_comp e.symm] at hsum_t
        have hse : ∑ i : Fin inst.n, ugammaVal β (tags[(e.symm i).1]'(by omega)) =
            ∑ i : Fin inst.n, ugammaVal β (tagFn i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [htag_get i]; rfl
        rwa [hse] at hsum_t
      have hcost_fn : pathC = ∑ i : Fin inst.n, ugroupArcCost inst i β (ugammaVal β (tagFn i)) := by
        rw [hcost_eq]; unfold usuffixCost
        let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [tagFn, e]
      have hσ_eq : (fun i : Fin inst.n ↦ ((tables i).lookup (tags.getD i.1 UGammaTag.zero)).2) =
          fun i : Fin inst.n ↦ ugroupArcItem inst i β (ugammaVal β (tagFn i)) := by
        funext i; exact congrArg Prod.snd (htables i (tagFn i))
      rw [hσ_eq]
      have hlocal : ∀ i : Fin inst.n, ∃ y_i,
          USubproblemFeasible inst i β (ugroupArcItem inst i β (ugammaVal β (tagFn i)))
            (ugammaVal β (tagFn i)) y_i ∧
          inst.C i (ugroupArcItem inst i β (ugammaVal β (tagFn i))) + usubproblemObj inst i y_i =
            ugroupArcCost inst i β (ugammaVal β (tagFn i)) :=
        fun i ↦ (ugroupArcCost_spec hβ (hvalid_fn i)).1
      choose yLoc hfeasLoc hobjLoc using hlocal
      let σ' := fun i : Fin inst.n ↦ ugroupArcItem inst i β (ugammaVal β (tagFn i))
      refine ⟨fun q ↦ yLoc q.1 q.2, ?_, ?_⟩
      · rw [unboundedMipFeasible_iff]
        refine ⟨choiceToVec_mem_firstStageSet inst σ',
          fun i ↦ (usubproblemFeasible_iff.mp (hfeasLoc i)).1, ?_,
          fun ⟨i, j⟩ ↦ (usubproblemFeasible_iff.mp (hfeasLoc i)).2.1 j, hβ.1⟩
        rw [overlap_choiceToVec]
        have hse : ∑ i : Fin inst.n, yLoc i (σ' i) = ∑ i : Fin inst.n, ugammaVal β (tagFn i) :=
          Finset.sum_congr rfl fun i _ ↦ (usubproblemFeasible_iff.mp (hfeasLoc i)).2.2
        rw [hse]; exact hsum_fn
      · rw [unboundedMipObj_eq, hcost_fn]
        have h1 : itemDot inst (firstStageCostVec inst) (choiceToVec inst σ') =
            ∑ i : Fin inst.n, inst.C i (σ' i) := by
          simp only [itemDot_eq_sum, Fintype.sum_sigma, firstStageCostVec_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (σ' i)]
          · simp [choiceToVec_apply]
          · intro j _ hne; simp [choiceToVec_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : itemDot inst (nomCostVec inst) (fun q ↦ yLoc q.1 q.2) =
            ∑ i : Fin inst.n, usubproblemObj inst i (yLoc i) := by
          simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply, usubproblemObj_eq]
        have h3 : ∑ i : Fin inst.n, (inst.C i (σ' i) + usubproblemObj inst i (yLoc i)) =
            ∑ i : Fin inst.n, ugroupArcCost inst i β (ugammaVal β (tagFn i)) :=
          Finset.sum_congr rfl fun i _ ↦ hobjLoc i
        rw [Finset.sum_add_distrib] at h3; linarith
  · intro p
    obtain ⟨tagsFn, hvalid, hsum, hpcost⟩ := uvalid_tags_of_path inst β p
    let tagsList : List UGammaTag := (List.finRange inst.n).map tagsFn
    have hvalid_suf : UValidSuffix inst β 0 0 0 (Nat.zero_le inst.n)
        (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) tagsList := by
      refine ⟨by simp [tagsList], fun t ↦ ?_, ?_⟩
      · have hfin : (⟨0 + t.1, by omega⟩ : Fin inst.n) = ⟨t.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [tagsList, List.getElem_map, List.getElem_finRange, hfin]
        exact hvalid ⟨t.1, by omega⟩
      · have hlab0 : uvertexLabel inst.r β (ULayeredVertex.state ⟨0, Nat.zero_lt_succ inst.n⟩
            ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by
          rw [uvertexLabel_state]; simp
        rw [hlab0, zero_add]
        let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
        have htl : tagsList.length = inst.n := by simp [tagsList]
        rw [← Equiv.sum_comp e.symm]
        have hse : ∑ i : Fin inst.n, ugammaVal β (tagsList[(e.symm i).1]'(by omega)) =
            ∑ i : Fin inst.n, ugammaVal β (tagsFn i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [tagsList, List.getElem_map, List.getElem_finRange]; rfl
        rw [hse]; exact hsum
    obtain ⟨q, hq_eq, hq_le⟩ := h0.2 tagsList hvalid_suf
    have hsuf_eq : usuffixCost inst β 0 (Nat.zero_le inst.n) tagsList = upathCost inst β p := by
      rw [hpcost]; unfold usuffixCost
      let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfin : (⟨0 + (e.symm i).1, by omega⟩ : Fin inst.n) = i := Fin.ext (by simp [e])
      have hgd : tagsList.getD (e.symm i).1 UGammaTag.zero = tagsFn i := by
        simp only [tagsList, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (show (e.symm i).1 < (List.finRange inst.n).length by simp [e]),
          Option.map_some, Option.getD_some, List.getElem_finRange]
        rfl
      rw [hfin, hgd]
    refine ⟨q.1 + β * inst.gamma,
      fun i ↦ ((tables i).lookup (q.2.getD i.1 UGammaTag.zero)).2, ?_, by linarith⟩
    simp only [udpSolveFromTablesTime, TimeM.ret_bind]
    have hq_eq' : (udpBackwardLoopTime inst β tables inst.n le_rfl).ret.getD 0 none = some q :=
      hq_eq
    rw [hq_eq']

/-- Exact optimality of `solveUnboundedRRRSTime` for the unbounded RR-RS problem (Section 5). -/
theorem solveUnboundedRRRSTime_optimal (inst : RRRSInstance K) :
    IsOptimalUnboundedRRRS inst (solveUnboundedRRRSTime inst).ret.1
      (solveUnboundedRRRSTime inst).ret.2 := by
  obtain ⟨vStar, hvRRRS, hvMip⟩ := unboundedRRRS_eq_mip_min inst
  have hsw_spec : ∀ (betas : List K) (hbounds : ∀ β ∈ betas, 0 ≤ β ∧ β ≤ 1)
      (acc : Option (K × (∀ i : Fin inst.n, Fin (inst.m i))))
      (hacc : ∀ val σ, acc = some (val, σ) →
        ∃ y β, UnboundedMipFeasible inst (choiceToVec inst σ) y β ∧
          unboundedMipObj inst (choiceToVec inst σ) y β = val),
      let res := (usweepBetaListTime inst betas acc).ret
      (∀ val σ, res = some (val, σ) →
        ∃ y β, UnboundedMipFeasible inst (choiceToVec inst σ) y β ∧
          unboundedMipObj inst (choiceToVec inst σ) y β = val) ∧
      (∀ val0 σ0, acc = some (val0, σ0) → ∃ p, res = some p ∧ p.1 ≤ val0) ∧
      (∀ β ∈ betas, ∀ p : (unboundedLayeredDigraph inst β).Path (ulayeredSource inst.n)
          (ulayeredSink inst.n),
        ∃ q, res = some q ∧ q.1 ≤ upathCost inst β p + β * inst.gamma) := by
    intro betas
    induction betas with
    | nil =>
      intro _ acc hacc
      exact ⟨hacc, fun v0 σ0 h0 ↦ ⟨(v0, σ0), h0, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons β rest ih =>
      intro hbounds acc hacc
      simp only [usweepBetaListTime, TimeM.ret_bind]
      have hβ := hbounds β (List.mem_cons_self ..)
      have hsp := udpSolveFromTablesTime_spec hβ
        (computeAllUGroupTablesLoopTime_spec inst β inst.n le_rfl)
      set cand := (udpSolveForBetaTime inst β).ret
      have hcand_eq : cand = (udpSolveFromTablesTime inst β
          (computeAllUGroupTablesLoopTime inst β inst.n le_rfl).ret).ret := rfl
      have hacc' : ∀ val σ, optMin acc cand = some (val, σ) →
          ∃ y β', UnboundedMipFeasible inst (choiceToVec inst σ) y β' ∧
            unboundedMipObj inst (choiceToVec inst σ) y β' = val := by
        intro val σ hEq
        rcases optMin_eq_some_or hEq with h1 | h2
        · exact hacc val σ h1
        · obtain ⟨y, hf, ho⟩ := hsp.1 val σ (hcand_eq ▸ h2); exact ⟨y, β, hf, ho⟩
      have hih := ih (fun b hb ↦ hbounds b (List.mem_cons_of_mem β hb)) (optMin acc cand) hacc'
      refine ⟨hih.1, ?_, ?_⟩
      · intro v0 σ0 h0
        obtain ⟨p1, hp1, hp1le⟩ := optMin_le_left (y := cand) h0
        obtain ⟨p, hp, hple⟩ := hih.2.1 p1.1 p1.2 hp1
        exact ⟨p, hp, hple.trans hp1le⟩
      · intro b hb p
        rcases List.mem_cons.mp hb with rfl | hmem
        · obtain ⟨val, σ, hce, hle⟩ := hsp.2 p
          obtain ⟨p1, hp1, hp1le⟩ := optMin_le_right (x := acc) (hcand_eq.symm ▸ hce)
          obtain ⟨q, hq, hqle⟩ := hih.2.1 p1.1 p1.2 hp1
          exact ⟨q, hq, hqle.trans (hp1le.trans hle)⟩
        · exact hih.2.2 b hmem p
  have hm_pos : (0 : K) < (inst.minGroupSize : K) := by exact_mod_cast inst.minGroupSize_pos
  have hsw := hsw_spec (unboundedBetaCandidates inst.n inst.minGroupSize inst.r)
    (fun _ hb ↦ ⟨(inv_pos.mpr hm_pos).le.trans (mem_unboundedBetaCandidates_bounds hb).1,
      (mem_unboundedBetaCandidates_bounds hb).2⟩)
    none (fun _ _ h ↦ by cases h)
  obtain ⟨x0, y0, β0, hfeas0, hobj0⟩ := hvMip.1
  obtain ⟨β_opt, hβ_mem, p_opt, hp_le⟩ :=
    (ulsp_iff_exists_beta inst vStar).mp ⟨x0, y0, β0, hfeas0, le_of_eq hobj0.symm⟩
  obtain ⟨q, hq_eq, hq_le⟩ := hsw.2.2 β_opt hβ_mem p_opt
  have hret_eq : (solveUnboundedRRRSTime inst).ret = (choiceToVec inst q.2, q.1) := by
    simp only [solveUnboundedRRRSTime, TimeM.ret_bind, hq_eq]
  rw [hret_eq]
  obtain ⟨y, β, hfeas, hobj⟩ := hsw.1 q.1 q.2 hq_eq
  have hq_ge : vStar ≤ q.1 := hvMip.2 ⟨choiceToVec inst q.2, y, β, hfeas, hobj.symm⟩
  have hq_val : q.1 = vStar := le_antisymm (hq_le.trans hp_le) hq_ge
  have hx_mem : choiceToVec inst q.2 ∈ firstStageSet inst := choiceToVec_mem_firstStageSet inst q.2
  obtain ⟨adv, hadv, hLP, _⟩ := unboundedAdversarial_eq_lp hx_mem
  have hmem_poly : uadvPack y β ∈ unboundedAdvPolyhedron inst (choiceToVec inst q.2) :=
    (unboundedMipFeasible_iff_unboundedAdvPolyhedron.mp hfeas).2
  have hadv_le : adv ≤ unboundedAdvObj inst (uadvPack y β) :=
    hLP.2 ⟨uadvPack y β, hmem_poly, rfl⟩
  have htot_le : itemDot inst (firstStageCostVec inst) (choiceToVec inst q.2) + adv ≤ vStar := by
    have hm := unboundedMipObj_eq_add_unboundedAdvObj inst (choiceToVec inst q.2) y β
    linarith
  have htot_ge : vStar ≤ itemDot inst (firstStageCostVec inst) (choiceToVec inst q.2) + adv :=
    (isUnboundedRRRSVal_iff.mp hvRRRS).2 ⟨choiceToVec inst q.2, hx_mem, adv, hadv, rfl⟩
  rw [isOptimalUnboundedRRRS_iff]
  exact ⟨hx_mem, adv, hadv, by linarith, hq_val ▸ hvRRRS⟩

omit [IsStrictOrderedRing K] in
/-- Strongly polynomial end-to-end arithmetic operation bound for `solveUnboundedRRRSTime`
(combining the `O(n^5 m_min)` layered-graph DP phase and `O(n^3 m^2 m_min)` group arc-cost
computation across all `O(n^2 m_min)` candidates `β ∈ B_u`). -/
theorem solveUnboundedRRRSTime_time_le (inst : RRRSInstance K) :
    (solveUnboundedRRRSTime inst).time ≤
      30 * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) +
      40 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 * (inst.minGroupSize + 1) := by
  have htabs_le : ∀ (β : K) (k : ℕ) (hk : k ≤ inst.n),
      (computeAllUGroupTablesLoopTime inst β k hk).time ≤
        k * (12 * (inst.maxGroupSize + 1) ^ 2 + 1) + 1 := by
    intro β k
    induction k with
    | zero => intro _; simp [computeAllUGroupTablesLoopTime]
    | succ k ih =>
      intro hk
      simp only [computeAllUGroupTablesLoopTime, TimeM.time_bind]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := computeUGroupArcCostsTime_time_le inst ⟨k, hk⟩ β
      nlinarith
  have hbeta_le : ∀ β : K, (udpSolveForBetaTime inst β).time ≤
      9 * (inst.n + 1) ^ 3 + 13 * (inst.n + 1) * (inst.maxGroupSize + 1) ^ 2 := by
    intro β
    simp only [udpSolveForBetaTime, TimeM.time_bind]
    have h1 := htabs_le β inst.n le_rfl
    have h2 := udpSolveFromTablesTime_time_le inst β
      (computeAllUGroupTablesLoopTime inst β inst.n le_rfl).ret
    have hm1 : 1 ≤ (inst.maxGroupSize + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    nlinarith
  have hsw : ∀ (betas : List K) (acc : Option (K × (∀ i : Fin inst.n, Fin (inst.m i)))),
      (usweepBetaListTime inst betas acc).time ≤
        betas.length *
          (9 * (inst.n + 1) ^ 3 + 13 * (inst.n + 1) * (inst.maxGroupSize + 1) ^ 2) + 1 := by
    intro betas
    induction betas with
    | nil => intro acc; simp [usweepBetaListTime]
    | cons β rest ih =>
      intro acc
      simp only [usweepBetaListTime, TimeM.time_bind, List.length_cons]
      have h1 := hbeta_le β
      have h2 := ih (optMin acc (udpSolveForBetaTime inst β).ret)
      nlinarith
  have hlen := unboundedBetaCandidates_length_le (K := K) inst.n inst.minGroupSize inst.r
  have hlen3 : (unboundedBetaCandidates (K := K) inst.n inst.minGroupSize inst.r).length ≤
      3 * (inst.n + 1) ^ 2 * (inst.minGroupSize + 1) := by
    have h1 : inst.n * (inst.minGroupSize + 1) + 1 ≤
        (inst.n + 1) * (inst.minGroupSize + 1) := by nlinarith
    have h2 : (inst.n + 1) * (inst.n * (inst.minGroupSize + 1) + 1) ≤
        (inst.n + 1) ^ 2 * (inst.minGroupSize + 1) := by
      have := Nat.mul_le_mul_left (inst.n + 1) h1; nlinarith
    have h3 : inst.minGroupSize ≤ (inst.n + 1) ^ 2 * (inst.minGroupSize + 1) := by
      have : 1 ≤ (inst.n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      nlinarith
    nlinarith
  simp only [solveUnboundedRRRSTime, TimeM.time_bind]
  have hmain := hsw (unboundedBetaCandidates inst.n inst.minGroupSize inst.r) none
  have htail : (match (usweepBetaListTime inst
      (unboundedBetaCandidates inst.n inst.minGroupSize inst.r) none).ret with
    | none => (⟨(choiceToVec inst fun i ↦ ⟨0, inst.hm i⟩, 0), 1⟩ :
        TimeM ℕ ((ItemIdx inst → K) × K))
    | some (v, σ) => ⟨(choiceToVec inst σ, v), 1⟩).time ≤ 1 := by
    cases (usweepBetaListTime inst
      (unboundedBetaCandidates inst.n inst.minGroupSize inst.r) none).ret <;> exact le_rfl
  have hprod := Nat.mul_le_mul_right
    (9 * (inst.n + 1) ^ 3 + 13 * (inst.n + 1) * (inst.maxGroupSize + 1) ^ 2) hlen3
  have hpos : 1 ≤ (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  nlinarith

omit [IsStrictOrderedRing K] in
private theorem computeAllUGroupTablesLoopTime_time_ge (inst : RRRSInstance K) (β : K)
    (k : ℕ) (hk : k ≤ inst.n) (j : Fin inst.n) (hj : j.1 < k) :
    inst.m j ≤ (computeAllUGroupTablesLoopTime inst β k hk).time := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [computeAllUGroupTablesLoopTime, TimeM.time_bind]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjeq
    · have h := ih (Nat.le_of_succ_le hk) hj'
      omega
    · have hfin : (⟨k, hk⟩ : Fin inst.n) = j := Fin.ext hjeq.symm
      have h := computeUGroupArcCostsTime_time_ge inst ⟨k, hk⟩ β
      have hm_eq : inst.m j = inst.m ⟨k, hk⟩ := congrArg inst.m hfin.symm
      omega

/-- Formal separation witness for Section 5 (`main.tex:564--570`): while the layered-graph DP
sweep takes `O(n^5 m_min)` time given precomputed arc tables (`solveUnboundedDPTime_time_le`), no
multiple of `(n + 1)^5 * (m_min + 1)` can bound either the input item count `inst.totalItems` or
the end-to-end running time `(solveUnboundedRRRSTime inst).time` when the maximum group size `m`
grows independently of `n` and `m_min` (here `n = 2`, `m_1 = 1`, `m_2 = M`). -/
theorem unbounded_totalItems_gt_dp_bound (C : ℕ) :
    ∃ inst : RRRSInstance ℚ,
      inst.n = 2 ∧
      inst.minGroupSize = 1 ∧
      C * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) < inst.totalItems ∧
      C * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) < (solveUnboundedRRRSTime inst).time := by
  let M : ℕ := C * 3 ^ 5 * 2 + 1
  let inst : RRRSInstance ℚ :=
    { n := 2
      hn := Nat.zero_lt_two
      m := fun i ↦ if i.1 = 0 then 1 else M
      hm := fun i ↦ by fin_cases i <;> dsimp <;> omega
      r := 1
      hr := by decide
      C := fun _ _ ↦ 1
      hC := fun _ _ ↦ by norm_num
      cNom := fun _ _ ↦ 1
      hcNom := fun _ _ ↦ by norm_num
      delta := fun _ _ ↦ 1
      hdelta := fun _ _ ↦ by norm_num
      gamma := 1
      hgamma := by norm_num }
  have hmin : inst.minGroupSize = 1 := by
    apply le_antisymm
    · exact inst.minGroupSize_le (0 : Fin 2)
    · obtain ⟨i, hi⟩ := inst.exists_eq_minGroupSize
      rw [← hi]
      exact inst.hm i
  have htot : C * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) < inst.totalItems := by
    have hsum : inst.totalItems = 1 + M := by
      rw [← card_itemIdx inst]
      change Fintype.card (Σ i : Fin 2, Fin (inst.m i)) = 1 + M
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Fin.sum_univ_two]
      simp [inst]
    rw [hsum, hmin]
    dsimp [inst, M]
    omega
  have htime : C * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) <
      (solveUnboundedRRRSTime inst).time := by
    have hm1 : M ≤ (solveUnboundedRRRSTime inst).time := by
      simp only [solveUnboundedRRRSTime, TimeM.time_bind]
      have hne : unboundedBetaCandidates (K := ℚ) inst.n inst.minGroupSize inst.r ≠ [] := by
        intro hnil
        have h1mem :
            (1 : ℚ) ∈ unboundedBetaCandidates (K := ℚ) inst.n inst.minGroupSize inst.r :=
          mem_unboundedBetaCandidates_iff.mpr (Or.inl ⟨0, hmin ▸ Nat.zero_lt_one, by norm_num⟩)
        rw [hnil] at h1mem
        exact List.not_mem_nil h1mem
      cases hbc : unboundedBetaCandidates (K := ℚ) inst.n inst.minGroupSize inst.r with
      | nil => exact absurd hbc hne
      | cons β rest =>
        simp only [usweepBetaListTime, udpSolveForBetaTime, TimeM.time_bind]
        have hge := computeAllUGroupTablesLoopTime_time_ge inst β inst.n le_rfl
          ⟨1, by dsimp [inst]; omega⟩ (by dsimp [inst]; omega)
        have hm1_eq : inst.m ⟨1, by dsimp [inst]; omega⟩ = M := by simp [inst]
        rw [hm1_eq] at hge
        omega
    rw [hmin]
    dsimp [inst, M] at hm1 ⊢
    omega
  exact ⟨inst, rfl, hmin, htot, htime⟩

end UnboundedAlgorithm

section UnboundedNeighborhoods

variable {K : Type*} [Field K] [LinearOrder K]

/-- General three-level unbounded RR-RS optimality specification (`Δ = ∞`, Section 5)
parameterized by an arbitrary recovery neighborhood family
`N : (ItemIdx inst → K) → Set (ItemIdx inst → K)`. -/
def IsOptimalUnboundedRRRSWithNeighborhood (inst : RRRSInstance K)
    (N : (ItemIdx inst → K) → Set (ItemIdx inst → K))
    (x : ItemIdx inst → K) (v : K) : Prop :=
  let isAdv (x' : ItemIdx inst → K) (adv : K) : Prop :=
    IsGreatest {w | ∃ c ∈ unboundedUncertaintySet inst,
      IsLeast ((fun y ↦ itemDot inst c y) '' N x') w} adv
  x ∈ firstStageSet inst ∧
  ∃ adv, isAdv x adv ∧
    v = itemDot inst (firstStageCostVec inst) x + adv ∧
    IsLeast {w | ∃ x' ∈ firstStageSet inst, ∃ adv',
      isAdv x' adv' ∧ w = itemDot inst (firstStageCostVec inst) x' + adv'} v

/-- Unfolding `IsOptimalUnboundedRRRSWithNeighborhood`. -/
theorem isOptimalUnboundedRRRSWithNeighborhood_iff {inst : RRRSInstance K}
    {N : (ItemIdx inst → K) → Set (ItemIdx inst → K)} {x : ItemIdx inst → K} {v : K} :
    IsOptimalUnboundedRRRSWithNeighborhood inst N x v ↔
      x ∈ firstStageSet inst ∧
      ∃ adv,
        IsGreatest {w | ∃ c ∈ unboundedUncertaintySet inst,
          IsLeast ((fun y ↦ itemDot inst c y) '' N x) w} adv ∧
        v = itemDot inst (firstStageCostVec inst) x + adv ∧
        IsLeast {w | ∃ x' ∈ firstStageSet inst, ∃ adv',
          IsGreatest {u | ∃ c ∈ unboundedUncertaintySet inst,
            IsLeast ((fun y ↦ itemDot inst c y) '' N x') u} adv' ∧
          w = itemDot inst (firstStageCostVec inst) x' + adv'} v :=
  Iff.rfl

/-- Equivalence between `IsOptimalUnboundedRRRSWithNeighborhood` and `IsOptimalUnboundedRRRS`
whenever `N x` coincides with `neighborhood inst x r'` on `firstStageSet inst`. -/
theorem isOptimalUnboundedRRRSWithNeighborhood_of_eq {inst : RRRSInstance K} {r' : ℕ}
    (hr' : r' ≤ inst.n) {N : (ItemIdx inst → K) → Set (ItemIdx inst → K)}
    (hN : ∀ x ∈ firstStageSet inst, N x = neighborhood inst x r')
    {x : ItemIdx inst → K} {v : K}
    (hopt : IsOptimalUnboundedRRRS { inst with r := r', hr := hr' } x v) :
    IsOptimalUnboundedRRRSWithNeighborhood inst N x v := by
  let inst' : RRRSInstance K := { inst with r := r', hr := hr' }
  have hadv_iff : ∀ x' ∈ firstStageSet inst, ∀ adv',
      IsUnboundedAdversarialVal inst' x' adv' ↔
        IsGreatest {w | ∃ c ∈ unboundedUncertaintySet inst,
          IsLeast ((fun y ↦ itemDot inst c y) '' N x') w} adv' := by
    intro x' hx' adv'
    rw [isUnboundedAdversarialVal_iff]
    have hset : {w | ∃ c ∈ unboundedUncertaintySet inst', IsIncrementalVal inst' x' c w} =
        {w | ∃ c ∈ unboundedUncertaintySet inst,
          IsLeast ((fun y ↦ itemDot inst c y) '' N x') w} := by
      ext w
      simp only [Set.mem_ofPred_eq, isIncrementalVal_iff, inst',
        unboundedUncertaintySet_with_r, itemDot_with_r, neighborhood_with_r, hN x' hx']
    rw [hset]
  obtain ⟨hx, adv, hadv, hv, hleast⟩ := isOptimalUnboundedRRRS_iff.mp hopt
  simp only [firstStageSet_with_r, firstStageCostVec_with_r, itemDot_with_r] at hx hv
  refine ⟨hx, adv, (hadv_iff x hx adv).mp hadv, hv, ?_⟩
  have hleast' := isUnboundedRRRSVal_iff.mp hleast
  have hvals : {w | ∃ x' ∈ firstStageSet inst', ∃ adv',
      IsUnboundedAdversarialVal inst' x' adv' ∧
      w = itemDot inst' (firstStageCostVec inst') x' + adv'} =
      {w | ∃ x' ∈ firstStageSet inst, ∃ adv',
        IsGreatest {u | ∃ c ∈ unboundedUncertaintySet inst,
          IsLeast ((fun y ↦ itemDot inst c y) '' N x') u} adv' ∧
        w = itemDot inst (firstStageCostVec inst) x' + adv'} := by
    ext w
    simp only [Set.mem_ofPred_eq, inst', firstStageSet_with_r, firstStageCostVec_with_r,
      itemDot_with_r]
    constructor <;> rintro ⟨x', hx', adv', ha', rfl⟩ <;> refine ⟨x', hx', adv', ?_, rfl⟩
    · exact (hadv_iff x' hx' adv').mp ha'
    · exact (hadv_iff x' hx' adv').mpr ha'
  rwa [← hvals]

variable [IsStrictOrderedRing K] [FloorSemiring K]

/-- Strongly polynomial-time (`O(n^5 m_min + n^3 m^2 m_min)` arithmetic operations) exact
algorithm for the unbounded RR-RS problem (Section 5) across all three recovery neighborhoods:
1. Element-inclusion neighborhood `inclusionNeighborhood inst · k` (`r = n - k`),
2. Element-exclusion neighborhood `exclusionNeighborhood inst · k` (`r = n - k`),
3. Element-symmetric-difference neighborhood `symmDiffNeighborhood inst · k` (`r = n - ⌊k/2⌋`). -/
theorem theorem_strongly_poly_unbounded_rrrs (inst : RRRSInstance K) (k : ℕ) :
    (let instInc : RRRSInstance K := { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
     let res := solveUnboundedRRRSTime instInc
     IsOptimalUnboundedRRRSWithNeighborhood inst (fun x ↦ inclusionNeighborhood inst x k)
       res.ret.1 res.ret.2 ∧
     res.time ≤
       30 * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) +
       40 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 * (inst.minGroupSize + 1)) ∧
    (let instExc : RRRSInstance K := { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
     let res := solveUnboundedRRRSTime instExc
     IsOptimalUnboundedRRRSWithNeighborhood inst (fun x ↦ exclusionNeighborhood inst x k)
       res.ret.1 res.ret.2 ∧
     res.time ≤
       30 * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) +
       40 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 * (inst.minGroupSize + 1)) ∧
    (let instSym : RRRSInstance K :=
       { inst with r := inst.n - k / 2, hr := Nat.sub_le inst.n (k / 2) }
     let res := solveUnboundedRRRSTime instSym
     IsOptimalUnboundedRRRSWithNeighborhood inst (fun x ↦ symmDiffNeighborhood inst x k)
       res.ret.1 res.ret.2 ∧
     res.time ≤
       30 * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) +
       40 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 * (inst.minGroupSize + 1)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact isOptimalUnboundedRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n k)
      (fun x hx ↦ inclusionNeighborhood_eq hx k)
      (solveUnboundedRRRSTime_optimal { inst with r := inst.n - k, hr := Nat.sub_le inst.n k })
  · simpa [RRRSInstance.minGroupSize_with_r, RRRSInstance.maxGroupSize_with_r] using
      solveUnboundedRRRSTime_time_le { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
  · exact isOptimalUnboundedRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n k)
      (fun x hx ↦ exclusionNeighborhood_eq hx k)
      (solveUnboundedRRRSTime_optimal { inst with r := inst.n - k, hr := Nat.sub_le inst.n k })
  · simpa [RRRSInstance.minGroupSize_with_r, RRRSInstance.maxGroupSize_with_r] using
      solveUnboundedRRRSTime_time_le { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
  · exact isOptimalUnboundedRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n (k / 2))
      (fun x hx ↦ symmDiffNeighborhood_eq hx k)
      (solveUnboundedRRRSTime_optimal
        { inst with r := inst.n - k / 2, hr := Nat.sub_le inst.n (k / 2) })
  · simpa [RRRSInstance.minGroupSize_with_r, RRRSInstance.maxGroupSize_with_r] using
      solveUnboundedRRRSTime_time_le
        { inst with r := inst.n - k / 2, hr := Nat.sub_le inst.n (k / 2) }

/-- Unconditional non-degenerate joint non-vacuity witness for Section 5 on an explicit
`RRRSInstance ℚ` with `n = 2`, distinct group sizes `m = (2, 3)`, `r = 1`, `Γ = 3/2`, and
strictly positive first-stage and nominal costs, verifying `solveUnboundedRRRSTime_optimal` and
`solveUnboundedRRRSTime_time_le`. -/
theorem unbounded_nonvacuity_witness :
    ∃ inst : RRRSInstance ℚ,
      inst.n = 2 ∧ inst.minGroupSize = 2 ∧ inst.maxGroupSize = 3 ∧
      inst.r = 1 ∧ inst.gamma = 3 / 2 ∧
      IsOptimalUnboundedRRRS inst (solveUnboundedRRRSTime inst).ret.1
        (solveUnboundedRRRSTime inst).ret.2 ∧
      0 < (solveUnboundedRRRSTime inst).ret.2 ∧
      (solveUnboundedRRRSTime inst).time ≤
        30 * (inst.n + 1) ^ 5 * (inst.minGroupSize + 1) +
        40 * (inst.n + 1) ^ 3 * (inst.maxGroupSize + 1) ^ 2 * (inst.minGroupSize + 1) := by
  let inst : RRRSInstance ℚ :=
    { n := 2
      hn := by decide
      m := fun i ↦ if i.1 = 0 then 2 else 3
      hm := fun i ↦ by fin_cases i <;> decide
      r := 1
      hr := by decide
      C := fun i j ↦ (i.1 + j.1 + 1 : ℚ)
      hC := fun i j ↦ by positivity
      cNom := fun i j ↦ (2 * i.1 + j.1 + 1 : ℚ)
      hcNom := fun i j ↦ by positivity
      delta := fun i j ↦ (i.1 + 2 * j.1 + 1 : ℚ)
      hdelta := fun i j ↦ by positivity
      gamma := 3 / 2
      hgamma := by norm_num }
  have hmin : inst.minGroupSize = 2 := by
    apply le_antisymm
    · exact inst.minGroupSize_le (0 : Fin 2)
    · obtain ⟨i, hi⟩ := inst.exists_eq_minGroupSize
      rw [← hi]; fin_cases i <;> decide
  have hmax : inst.maxGroupSize = 3 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := inst.exists_eq_maxGroupSize
      rw [← hi]; fin_cases i <;> decide
    · exact inst.le_maxGroupSize (1 : Fin 2)
  have hopt := solveUnboundedRRRSTime_optimal inst
  have hpos : 0 < (solveUnboundedRRRSTime inst).ret.2 := by
    obtain ⟨hx, adv, hadv, hv, _⟩ := isOptimalUnboundedRRRS_iff.mp hopt
    obtain ⟨σ, hσ, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
    have hCpos : 0 < itemDot inst (firstStageCostVec inst) (solveUnboundedRRRSTime inst).ret.1 := by
      rw [itemDot_eq_sum, Fintype.sum_sigma, hσ]
      have hterm : ∀ i : Fin inst.n,
          0 < ∑ j : Fin (inst.m i),
            firstStageCostVec inst ⟨i, j⟩ * choiceToVec inst σ ⟨i, j⟩ := by
        intro i
        rw [Finset.sum_eq_single (σ i)]
        · simp only [firstStageCostVec_apply, choiceToVec_apply, ↓reduceIte, mul_one, inst]
          positivity
        · intro j _ hne; simp [choiceToVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact Finset.sum_pos (fun i _ ↦ hterm i) ⟨⟨0, inst.hn⟩, Finset.mem_univ _⟩
    have hadv_nonneg : 0 ≤ adv := by
      obtain ⟨w, hw_inc, _⟩ := incremental_relaxation_eq hx (nomCostVec inst)
      have hw_le : w ≤ adv :=
        (isUnboundedAdversarialVal_iff.mp hadv).2
          ⟨nomCostVec inst, nomCostVec_mem_unboundedUncertaintySet inst, hw_inc⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := (isIncrementalVal_iff.mp hw_inc).1
      have hw0 : 0 ≤ w := by
        dsimp only at hy_eq
        rw [mem_neighborhood_iff, mem_firstStageSet_iff] at hy_mem
        rw [← hy_eq, itemDot_eq_sum]
        refine Finset.sum_nonneg fun p _ ↦
          mul_nonneg (by rw [nomCostVec_apply]; exact inst.hcNom p.1 p.2) ?_
        rcases hy_mem.1.1 p with h0 | h1 <;> linarith
      linarith
    linarith
  exact ⟨inst, rfl, hmin, hmax, rfl, rfl, hopt, hpos, solveUnboundedRRRSTime_time_le inst⟩

end UnboundedNeighborhoods

end Papers.arxiv_2608_15836
