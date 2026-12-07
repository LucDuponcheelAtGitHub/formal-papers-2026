module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.ZamirWalk

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-2 walk dichotomy and `Δ = 0` base case for Zamir's algorithm

This module proves the Type-2 leaf dichotomy for `zamirWalk` (`zamirWalk_dichotomy`), real
exponential bounds for block-solver state counts (`block_rpow_le`), and the `Δ = 0` base case
(`zamir_base`) of Zamir's inductive `k`-list-coloring theorem (`thm:zamir`).

## Main definitions

* `Papers.arxiv_2607_27159.exactDegMask`: indicator bitvector of vertices of exact degree `d`.
* `Papers.arxiv_2607_27159.allNonempty`: checks that every vertex has a nonempty color list.

## Main results

* `Papers.arxiv_2607_27159.zamirWalk_dichotomy`: Type-2 leaf characterization of `zamirWalk`,
  yielding a linear-size distance-2 independent set of exact-degree `Δ + 1` vertices.
* `Papers.arxiv_2607_27159.zamir_base`: base case `Δ = 0` of Zamir's induction.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Helper predicates and polynomial-time combinators -/

/-- Indicator bitvector of vertices of exact degree `d` in `G`. -/
def exactDegMask (d : ℕ) (G : AdjGraph) : List Bool :=
  (List.range G.n).map fun v => decide (degInMask G (List.replicate G.n true) v = d)

/-- `exactDegMask d` is polynomial-time computable. -/
theorem computableInPolyTime_exactDegMask (d : ℕ) :
    ComputableInPolyTime (exactDegMask d) AdjGraph.encAdjGraph encBits := by
  have hn := computableInPolyTime_adjGraph_n_unary
  have hall := (bitsReplicate true).comp hn
  have hcell : ComputableInPolyTime
      (fun q : AdjGraph × ℕ => decide (degInMask q.1 (List.replicate q.1.n true) q.2 = d))
      (encPair AdjGraph.encAdjGraph encUnary) encBool :=
    (unary_beq
      (computableInPolyTime_degInMask.comp
        ((((fst _ _).prod (hall.comp (fst _ _))).prod (snd _ _))))
      (const d)).of_enc_eq fun q => by
        dsimp only [Function.comp_apply, beq_iff_eq]
        cases h : decide (degInMask q.1 (List.replicate q.1.n true) q.2 = d) <;> simp_all
  exact (mapToBitsWithInput (unary_range' hn) hcell).of_enc_eq fun _ => rfl

/-- Check whether every vertex `u < inst.G.n` has at least one available color in `Fin k`. -/
def allNonempty (k : ℕ) (inst : ListColorInstance) : Bool :=
  (List.range inst.G.n).all fun u =>
    (List.range k).any fun c => (inst.lists.getD u []).getD c false

/-- Characterization of `allNonempty k inst = true`. -/
theorem allNonempty_eq_true_iff (k : ℕ) (inst : ListColorInstance) :
    allNonempty k inst = true ↔
      ∀ u < inst.G.n, ∃ c < k, (inst.lists.getD u []).getD c false = true := by
  change ((List.range inst.G.n).all fun u =>
    (List.range k).any fun c => (inst.lists.getD u []).getD c false) = true ↔ _
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range]

/-- `allNonempty k` is polynomial-time computable. -/
theorem computableInPolyTime_allNonempty (k : ℕ) :
    ComputableInPolyTime (allNonempty k) encListColorInstance encBool := by
  have hL := computableInPolyTime_listColor_lists
  have hn := computableInPolyTime_adjGraph_n_unary.comp computableInPolyTime_listColor_G
  have hinner : ComputableInPolyTime
      (fun p : ListColorInstance × ℕ =>
        (List.range k).any fun c => (p.1.lists.getD p.2 []).getD c false)
      (encPair encListColorInstance encUnary) encBool :=
    anyWithInput (test := fun (p : ListColorInstance × ℕ) (c : ℕ) =>
        (p.1.lists.getD p.2 []).getD c false)
      (const (List.range k))
      ((bitsGetDWithInput
        (listGetDWithInput (hL.comp ((fst _ _).comp (fst _ _)))
          ((snd _ _).comp (fst _ _)) [])
        (snd _ _) false).of_enc_eq fun _ => rfl)
  exact (allWithInput (test := fun (inst : ListColorInstance) (u : ℕ) =>
      (List.range k).any fun c => (inst.lists.getD u []).getD c false)
    (unary_range' hn) hinner).of_enc_eq fun _ => rfl

/-- Monotonicity of `isFracBounded` in the inverse density `M`. -/
theorem isFracBounded_mono_M {M₁ M₂ Δ : ℕ} (hM : M₁ ≤ M₂) {G : AdjGraph}
    (h : isFracBounded M₁ Δ G = true) : isFracBounded M₂ Δ G = true := by
  rw [isFracBounded_eq_true_iff] at h ⊢
  exact h.trans (Nat.mul_le_mul_right _ hM)

/-- If `G` is `(1/M, Δ + 1)`-bounded but not `(1/(2M), Δ)`-bounded, then at least `G.n / (2M)`
vertices have exact degree `Δ + 1`. -/
private theorem exactDeg_card_of_fracBounded {M Δ : ℕ} {G : AdjGraph}
    (h1 : isFracBounded M (Δ + 1) G = true) (h2 : isFracBounded (2 * M) Δ G = false) :
    G.n ≤ 2 * M * bitWeight (exactDegMask (Δ + 1) G) := by
  rw [isFracBounded_eq_true_iff] at h1
  have h2' : ¬ (G.n ≤ 2 * M *
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v ≤ Δ).card) := by
    intro hc; rw [(isFracBounded_eq_true_iff (2 * M) Δ G).mpr hc] at h2; exact absurd h2 (by decide)
  have hbw : bitWeight (exactDegMask (Δ + 1) G) =
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v = Δ + 1).card := by
    rw [bitWeight_eq_card_setOfBits (n := G.n) (by simp [exactDegMask])]
    congr 1; ext v
    rw [mem_setOfBits_iff]
    simp only [exactDegMask, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getD_eq_getElem _ false (by simp [v.isLt]), List.getElem_map, List.getElem_range,
      decide_eq_true_eq, degInMask_all_eq_degree G v.isLt, Fin.eta]
  rw [hbw]
  have hpart :
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v ≤ Δ + 1) =
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v ≤ Δ) ∪
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v = Δ + 1) := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v ≤ Δ)
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v = Δ + 1) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  have hsum : (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v ≤ Δ + 1).card =
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v ≤ Δ).card +
      (Finset.univ.filter fun v : Fin G.n => G.toSimpleGraph.degree v = Δ + 1).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  nlinarith

/-! ### Type-2 leaf dichotomy for `zamirWalk` -/

/-- Removing an active neighbor `w` drops the masked degree of `u` by exactly `1`. -/
private theorem degInMask_setBit_false_of_adj {G : AdjGraph} {active : List Bool}
    (hA : active.length = G.n) {u w : ℕ} (hu : u < G.n) (hw : w < G.n)
    (hwA : active.getD w false = true) (hadj : adjBit G w u = true) :
    degInMask G (setBit active w false) u + 1 = degInMask G active u := by
  rw [degInMask_eq_card G (setBit active w false) hu, degInMask_eq_card G active hu]
  set S := Finset.univ.filter fun v : Fin G.n =>
    active.getD v.val false = true ∧ G.toSimpleGraph.Adj ⟨u, hu⟩ v
  have hmem : (⟨w, hw⟩ : Fin G.n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨_, _, hwu⟩ := (adjBit_eq_true_iff G w u).mp hadj
    exact ⟨hwA, hwu.symm⟩
  have heq : (Finset.univ.filter fun v : Fin G.n =>
      (setBit active w false).getD v.val false = true ∧ G.toSimpleGraph.Adj ⟨u, hu⟩ v) =
      S.erase ⟨w, hw⟩ := by
    ext v
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]
    rw [getD_setBit (hA.symm ▸ v.isLt)]
    by_cases hvw : v.val = w
    · simp [hvw]
    · simp [hvw]
  rw [heq, Finset.card_erase_add_one hmem]

/-- Clearing an active vertex `w ∉ I_mask` increases `|lowInIMask|` by at least its degree into
`curInIMask`. -/
private theorem bitWeight_lowInIMask_step_ge {G : AdjGraph} {I_mask active : List Bool} {Δ w : ℕ}
    (hA : active.length = G.n)
    (hw : w < G.n) (hwA : active.getD w false = true) (hwI : I_mask.getD w false = false) :
    bitWeight (lowInIMask G I_mask active Δ) + degInMask G (curInIMask G I_mask active Δ) w ≤
      bitWeight (lowInIMask G I_mask (setBit active w false) Δ) := by
  rw [bitWeight_eq_card_setOfBits (lowInIMask_length G I_mask active Δ),
    bitWeight_eq_card_setOfBits (lowInIMask_length G I_mask (setBit active w false) Δ),
    degInMask_eq_card G (curInIMask G I_mask active Δ) hw]
  set L := setOfBits G.n (lowInIMask G I_mask active Δ)
  set N := Finset.univ.filter fun v : Fin G.n =>
    (curInIMask G I_mask active Δ).getD v.val false = true ∧ G.toSimpleGraph.Adj ⟨w, hw⟩ v
  set L' := setOfBits G.n (lowInIMask G I_mask (setBit active w false) Δ)
  have hdisj : Disjoint L N := by
    rw [Finset.disjoint_left]
    intro v hvL hvN
    rw [mem_setOfBits_iff, lowInIMask_getD G I_mask active Δ v.isLt] at hvL
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hvN
    rw [curInIMask_getD G I_mask active Δ v.isLt] at hvN
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvL hvN
    omega
  have hsub : L ∪ N ⊆ L' := by
    intro v hv
    rw [mem_setOfBits_iff, lowInIMask_getD G I_mask (setBit active w false) Δ v.isLt]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rcases Finset.mem_union.mp hv with hvL | hvN
    · rw [mem_setOfBits_iff, lowInIMask_getD G I_mask active Δ v.isLt] at hvL
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvL
      have hne : v.val ≠ w := fun h => by
        rw [h, hwI] at hvL; exact absurd hvL.1.1 Bool.false_ne_true
      have hact' : (setBit active w false).getD v.val false = true := by
        rw [getD_setBit (hA.symm ▸ v.isLt)]; simp only [hne, ↓reduceIte]; exact hvL.1.2
      have hle : degInMask G (setBit active w false) v.val ≤ degInMask G active v.val := by
        refine degInMask_mono fun u hu h => ?_
        rw [getD_setBit (hA.symm ▸ hu)] at h
        split_ifs at h; exact h
      exact ⟨⟨hvL.1.1, hact'⟩, hle.trans hvL.2⟩
    · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hvN
      rw [curInIMask_getD G I_mask active Δ v.isLt] at hvN
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvN
      have hne : v.val ≠ w := fun h => by
        rw [h, hwI] at hvN; exact absurd hvN.1.1.1 Bool.false_ne_true
      have hact' : (setBit active w false).getD v.val false = true := by
        rw [getD_setBit (hA.symm ▸ v.isLt)]; simp only [hne, ↓reduceIte]; exact hvN.1.1.2
      have hadj : adjBit G w v.val = true :=
        (adjBit_eq_true_iff G w v.val).mpr ⟨hw, v.isLt, hvN.2⟩
      have hdrop := degInMask_setBit_false_of_adj hA v.isLt hw hwA hadj
      exact ⟨⟨hvN.1.1.1, hact'⟩, by omega⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-- **Type-2 leaf dichotomy of `zamirWalk`**: on an `(1/M, Δ + 1)`-bounded graph that is not
`(1/(2M), Δ)`-bounded, any `ok = true` branch that does not trigger Type 1 produces a distance-2
independent set `iStar` of exact-degree `Δ + 1` vertices in `inst' = walkInducedInstance G st`
satisfying `inst.G.n ≤ 4 * M * (Δ + 2) * ((Δ + 1) * D + 1) * bitWeight iStar`. -/
theorem zamirWalk_dichotomy {k Δ M M_β D b idx : ℕ}
    (hM_β : 4 * M * (Δ + 2) ≤ M_β) (hM : 1 ≤ M) (hD : 1 ≤ D)
    {inst : ListColorInstance} (hL : inst.lists.length = inst.G.n)
    (hLw : ∀ l ∈ inst.lists, l.length ≤ k)
    (h1 : isFracBounded M (Δ + 1) inst.G = true)
    (h2 : isFracBounded (2 * M) Δ inst.G = false) :
    let I_mask := greedyIS inst.G (exactDegMask (Δ + 1) inst.G)
    let st := zamirWalk k Δ M_β D b inst I_mask idx
    st.2.2 = true → isWalkType1 M_β Δ inst.G I_mask st.1.1 = false →
    let inst' := walkInducedInstance inst.G st
    let iStar := greedyDist2IS inst'.G (walkInducedICur Δ inst.G I_mask st)
    inst'.G.n ≤ inst.G.n ∧
    inst'.lists.length = inst'.G.n ∧
    (∀ l ∈ inst'.lists, l.length ≤ k) ∧
    iStar.length = inst'.G.n ∧
    (∀ u < inst'.G.n, ∀ v < inst'.G.n, u ≠ v →
      iStar.getD u false = true → iStar.getD v false = true →
      adjBit inst'.G u v = false ∧
        ∀ w < inst'.G.n, !(adjBit inst'.G u w && adjBit inst'.G v w) = true) ∧
    (∀ v < inst'.G.n, iStar.getD v false = true →
      degInMask inst'.G (List.replicate inst'.G.n true) v = Δ + 1) ∧
    inst.G.n ≤ 4 * M * (Δ + 2) * ((Δ + 1) * D + 1) * bitWeight iStar := by
  intro I_mask st hok hnt1 inst' iStar
  have hM_β_pos : 1 ≤ M_β := by nlinarith
  set cand := exactDegMask (Δ + 1) inst.G
  obtain ⟨hI_len, hI_sub, hI_ind, _⟩ := greedyIS_spec inst.G cand
  have hI_deg : ∀ v < inst.G.n, I_mask.getD v false = true →
      degInMask inst.G (List.replicate inst.G.n true) v = Δ + 1 := by
    intro v hv hvI
    have hc := hI_sub v hv hvI
    dsimp only [cand, exactDegMask] at hc
    rw [List.getD_eq_getElem _ false (by simp [hv]), List.getElem_map, List.getElem_range,
      decide_eq_true_eq] at hc
    exact hc
  have hcand_card : inst.G.n ≤ 2 * M * bitWeight cand := exactDeg_card_of_fracBounded h1 h2
  have hI_card : inst.G.n ≤ 2 * M * (Δ + 2) * bitWeight I_mask := by
    have hgb := greedyIS_card_bound (G := inst.G) (cand := cand) (Δ := Δ + 1) fun v hv hvc => by
      dsimp only [cand, exactDegMask] at hvc
      rw [List.getD_eq_getElem _ false (by simp [hv]), List.getElem_map, List.getElem_range,
        decide_eq_true_eq] at hvc
      exact le_of_eq hvc
    have htake : cand.take inst.G.n = cand := List.take_of_length_le (by simp [cand, exactDegMask])
    rw [htake] at hgb
    calc inst.G.n ≤ 2 * M * bitWeight cand := hcand_card
      _ ≤ 2 * M * ((Δ + 2) * bitWeight I_mask) := Nat.mul_le_mul_left _ hgb
      _ = 2 * M * (Δ + 2) * bitWeight I_mask := by ring
  -- Track trajectory invariants for every `t ≤ L_max`
  set L_max := zamirMaxDepth M_β D inst.G.n
  set initSt : WalkState := ((List.replicate inst.G.n true, inst.lists), (Nat.bits idx, true))
  set stepF := zamirWalkStep k Δ M_β D b (inst.G, I_mask)
  have hst_eq : st = stepF^[L_max] initSt := zamirWalk_iterate k Δ M_β D b inst I_mask idx
  have hpres : ∀ t,
      (stepF^[t] initSt).1.1.length = inst.G.n ∧
      (stepF^[t] initSt).1.2.length = inst.G.n ∧
      (∀ l ∈ (stepF^[t] initSt).1.2, l.length ≤ k) ∧
      (∀ v < inst.G.n, I_mask.getD v false = true →
        (stepF^[t] initSt).1.1.getD v false = true) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp [initSt], hL, hLw, fun v hv _ => ?_⟩
      simp only [Function.iterate_zero_apply, initSt]
      rw [List.getD_eq_getElem _ false (by simp [hv]), List.getElem_replicate]
    | succ t ih =>
      obtain ⟨hA, hLt, hLwt, hIt⟩ := ih
      rw [Function.iterate_succ_apply']
      have hp := zamirWalkStep_preserves (k := k) (Δ := Δ) (M_β := M_β) (D := D) (b := b)
        (G := inst.G) (I_mask := I_mask) (remLen := (stepF^[t] initSt).2.1.length)
        hA hLt hLwt le_rfl hIt
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1⟩
  have hok_all : ∀ t ≤ L_max, (stepF^[t] initSt).2.2 = true := by
    intro t ht
    have hback : ∀ d, t + d ≤ L_max → (stepF^[t + d] initSt).2.2 = true →
        (stepF^[t] initSt).2.2 = true := by
      intro d
      induction d with
      | zero => intro _ h; simpa using h
      | succ d ih =>
        intro hle hok'
        have hstep : (stepF^[t + d + 1] initSt).2.2 = true := hok'
        rw [Function.iterate_succ_apply'] at hstep
        exact ih (by omega) (zamirWalkStep_active_of_ok hstep).1
    exact hback (L_max - t) (by omega) (by rw [Nat.add_sub_cancel' ht, ← hst_eq]; exact hok)
  have hnt1_all : ∀ t ≤ L_max, isWalkType1 M_β Δ inst.G I_mask (stepF^[t] initSt).1.1 = false := by
    intro t ht
    cases h : isWalkType1 M_β Δ inst.G I_mask (stepF^[t] initSt).1.1
    · rfl
    · exfalso
      have hfix : ∀ d, t + d ≤ L_max → stepF^[t + d] initSt = stepF^[t] initSt := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          rw [show t + (d + 1) = (t + d) + 1 by omega, Function.iterate_succ_apply',
            ih (by omega)]
          have hok_next := hok_all (t + d + 1) (by omega)
          rw [Function.iterate_succ_apply', ih (by omega)] at hok_next
          exact (zamirWalkStep_active_of_ok hok_next).2.1 (Or.inl h)
      have heq := hfix (L_max - t) (by omega)
      rw [Nat.add_sub_cancel' ht, ← hst_eq] at heq
      rw [heq, h] at hnt1
      exact absurd hnt1 (by decide)
  -- Show `findHighBranchVertex Δ D inst.G I_mask st.1.1 = inst.G.n`
  have hfind_end : findHighBranchVertex Δ D inst.G I_mask st.1.1 = inst.G.n := by
    by_contra hne_end
    have hne_all : ∀ t ≤ L_max,
        findHighBranchVertex Δ D inst.G I_mask (stepF^[t] initSt).1.1 ≠ inst.G.n := by
      intro t ht heq
      have hfix : ∀ d, t + d ≤ L_max → stepF^[t + d] initSt = stepF^[t] initSt := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          rw [show t + (d + 1) = (t + d) + 1 by omega, Function.iterate_succ_apply',
            ih (by omega)]
          have hok_next := hok_all (t + d + 1) (by omega)
          rw [Function.iterate_succ_apply', ih (by omega)] at hok_next
          exact (zamirWalkStep_active_of_ok hok_next).2.1 (Or.inr heq)
      have heqL := hfix (L_max - t) (by omega)
      rw [Nat.add_sub_cancel' ht, ← hst_eq] at heqL
      exact hne_end (heqL ▸ heq)
    have hprog : ∀ t ≤ L_max,
        t * D ≤ bitWeight (lowInIMask inst.G I_mask (stepF^[t] initSt).1.1 Δ) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hok' := hok_all (t + 1) ht
        rw [Function.iterate_succ_apply'] at hok' ⊢
        have hact := (zamirWalkStep_active_of_ok hok').2.2
          (hnt1_all t (by omega)) (hne_all t (by omega))
        rw [hact]
        obtain ⟨hw_lt, hw_A, hw_I, hw_deg⟩ := findHighBranchVertex_spec (hne_all t (by omega))
        have hstep_ge := bitWeight_lowInIMask_step_ge (Δ := Δ) (hpres t).1 hw_lt hw_A hw_I
        have hih := ih (by omega)
        have hmul : (t + 1) * D = t * D + D := by ring
        omega
    have hL_ge := hprog L_max le_rfl
    rw [← hst_eq] at hL_ge
    have hn_le : inst.G.n ≤ M_β * bitWeight (lowInIMask inst.G I_mask st.1.1 Δ) := by
      calc inst.G.n ≤ M_β * D * L_max := zamirMaxDepth_mul_ge hM_β_pos hD inst.G.n
        _ = M_β * (L_max * D) := by ring
        _ ≤ M_β * bitWeight (lowInIMask inst.G I_mask st.1.1 Δ) := Nat.mul_le_mul_left _ hL_ge
    have ht1 := (isWalkType1_eq_true_iff M_β Δ inst.G I_mask st.1.1).mpr hn_le
    rw [ht1] at hnt1
    exact absurd hnt1 (by decide)
  -- Establish `inst.G.n ≤ 4 * M * (Δ + 2) * bitWeight (curInIMask inst.G I_mask st.1.1 Δ)`
  obtain ⟨hA_end, hL_end, hLw_end, hI_end⟩ := hst_eq ▸ hpres L_max
  obtain ⟨hn_le, hL'_len, hLw'⟩ := walkInducedInstance_wf hL_end hLw_end
  have hI_split : bitWeight I_mask ≤
      bitWeight (lowInIMask inst.G I_mask st.1.1 Δ) +
      bitWeight (curInIMask inst.G I_mask st.1.1 Δ) := by
    rw [bitWeight_eq_card_setOfBits hI_len,
      bitWeight_eq_card_setOfBits (lowInIMask_length _ _ _ _),
      bitWeight_eq_card_setOfBits (curInIMask_length _ _ _ _)]
    have hsub_u : setOfBits inst.G.n I_mask ⊆
        setOfBits inst.G.n (lowInIMask inst.G I_mask st.1.1 Δ) ∪
        setOfBits inst.G.n (curInIMask inst.G I_mask st.1.1 Δ) := by
      intro v hv
      have hvI : I_mask.getD v.val false = true := mem_setOfBits_iff.mp hv
      have hvA : st.1.1.getD v.val false = true := hI_end v.val v.isLt hvI
      have hdeg_le : degInMask inst.G st.1.1 v.val ≤ Δ + 1 := by
        have hmono : degInMask inst.G st.1.1 v.val ≤
            degInMask inst.G (List.replicate inst.G.n true) v.val :=
          degInMask_mono fun u hu _ => by
            rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate]
        exact hmono.trans (le_of_eq (hI_deg v.val v.isLt hvI))
      by_cases hleΔ : degInMask inst.G st.1.1 v.val ≤ Δ
      · refine Finset.mem_union_left _ (mem_setOfBits_iff.mpr ?_)
        rw [lowInIMask_getD _ _ _ _ v.isLt, hvI, hvA]; simp [hleΔ]
      · refine Finset.mem_union_right _ (mem_setOfBits_iff.mpr ?_)
        rw [curInIMask_getD _ _ _ _ v.isLt, hvI, hvA]
        simp [show degInMask inst.G st.1.1 v.val = Δ + 1 by omega]
    exact (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
  have hlow_lt : M_β * bitWeight (lowInIMask inst.G I_mask st.1.1 Δ) < inst.G.n := by
    by_contra hge; push Not at hge
    have ht1 := (isWalkType1_eq_true_iff M_β Δ inst.G I_mask st.1.1).mpr hge
    rw [ht1] at hnt1; exact absurd hnt1 (by decide)
  have hcur_card : inst.G.n ≤ 4 * M * (Δ + 2) * bitWeight (curInIMask inst.G I_mask st.1.1 Δ) := by
    have hlow_le : 4 * M * (Δ + 2) * bitWeight (lowInIMask inst.G I_mask st.1.1 Δ) < inst.G.n :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hM_β) hlow_lt
    have h2n : 2 * inst.G.n ≤ 4 * M * (Δ + 2) * bitWeight I_mask := by nlinarith
    have hmul : 4 * M * (Δ + 2) * bitWeight I_mask ≤
        4 * M * (Δ + 2) * bitWeight (lowInIMask inst.G I_mask st.1.1 Δ) +
        4 * M * (Δ + 2) * bitWeight (curInIMask inst.G I_mask st.1.1 Δ) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hI_split
    omega
  -- Transfer `curInIMask` properties to `iCur' := walkInducedICur Δ inst.G I_mask st` in `inst'.G`
  set U := (List.range inst.G.n).filter fun u => st.1.1.getD u false
  set iCur' := walkInducedICur Δ inst.G I_mask st
  have hU_eq : inst'.G = induceAdjGraph inst.G U := by
    dsimp only [inst']; rw [walkInducedInstance_eq_induce, induceListColor_G]
  have hG'n : inst'.G.n = U.length := by rw [hU_eq, induceAdjGraph_n]
  have hiCur'_eq : iCur' = U.map fun u => (curInIMask inst.G I_mask st.1.1 Δ).getD u false :=
    walkInducedICur_eq_map Δ inst.G I_mask st
  have hiCur'_len : iCur'.length = inst'.G.n := by rw [hiCur'_eq, List.length_map, hG'n]
  have hU_mem : ∀ u < inst'.G.n, U.getD u 0 < inst.G.n ∧ st.1.1.getD (U.getD u 0) false = true := by
    intro u hu
    have huU : u < U.length := hG'n ▸ hu
    have hm : U.getD u 0 ∈ U := by rw [List.getD_eq_getElem _ 0 huU]; exact List.getElem_mem huU
    exact ⟨List.mem_range.mp (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩
  have hiCur'_get : ∀ u < inst'.G.n,
      iCur'.getD u false = (curInIMask inst.G I_mask st.1.1 Δ).getD (U.getD u 0) false := by
    intro u hu
    have huU : u < U.length := hG'n ▸ hu
    rw [hiCur'_eq, List.getD_eq_getElem _ false (by simp [huU]), List.getElem_map,
      ← List.getD_eq_getElem _ 0 huU]
  have hiCur'_bw : bitWeight iCur' = bitWeight (curInIMask inst.G I_mask st.1.1 Δ) := by
    rw [bitWeight_eq_card_setOfBits hiCur'_len,
      bitWeight_eq_card_setOfBits (curInIMask_length _ _ _ _)]
    have hUnd : U.Nodup := List.nodup_range.filter _
    refine Finset.card_bij (fun (i : Fin inst'.G.n) _ =>
        (⟨U.getD i.val 0, (hU_mem i.val i.isLt).1⟩ : Fin inst.G.n)) ?_ ?_ ?_
    · intro i hi
      rw [mem_setOfBits_iff] at hi ⊢
      rwa [hiCur'_get i.val i.isLt] at hi
    · intro i1 _ i2 _ heq
      have h1 : i1.val < U.length := hG'n ▸ i1.isLt
      have h2 : i2.val < U.length := hG'n ▸ i2.isLt
      have hv := congrArg Fin.val heq
      dsimp only at hv
      rw [List.getD_eq_getElem _ 0 h1, List.getD_eq_getElem _ 0 h2] at hv
      have hfin : (⟨i1.val, h1⟩ : Fin U.length) = ⟨i2.val, h2⟩ :=
        List.nodup_iff_injective_getElem.mp hUnd hv
      exact Fin.ext (congrArg (Fin.val : Fin U.length → ℕ) hfin)
    · intro v hv
      rw [mem_setOfBits_iff, curInIMask_getD _ _ _ _ v.isLt] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hvU : v.val ∈ U := List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hv.1.2⟩
      rcases List.mem_iff_getElem.mp hvU with ⟨i, hi, heq⟩
      have hi' : i < inst'.G.n := hG'n.symm ▸ hi
      refine ⟨⟨i, hi'⟩, ?_, Fin.ext (by dsimp only; rw [List.getD_eq_getElem _ 0 hi]; exact heq)⟩
      rw [mem_setOfBits_iff, hiCur'_get i hi', List.getD_eq_getElem _ 0 hi, heq,
        curInIMask_getD _ _ _ _ v.isLt, hv.1.1, hv.1.2]
      simp [hv.2]
  have hmap_all : (U.map fun x => st.1.1.getD x false) = List.replicate U.length true :=
    List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
      rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      exact (List.mem_filter.mp hx).2⟩
  have hcur_sub : ∀ u < inst.G.n, (curInIMask inst.G I_mask st.1.1 Δ).getD u false = true →
      st.1.1.getD u false = true := by
    intro u hu hc
    rw [curInIMask_getD _ _ _ _ hu] at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.2
  have hiCur'_deg : ∀ v < inst'.G.n, iCur'.getD v false = true →
      degInMask inst'.G (List.replicate inst'.G.n true) v = Δ + 1 := by
    intro v hv hvc
    rw [hiCur'_get v hv, curInIMask_getD _ _ _ _ (hU_mem v hv).1] at hvc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc
    have hdi := degInMask_induced_eq (G := inst.G) (active := st.1.1) (mask := st.1.1)
      (fun _ _ h => h) v (hG'n ▸ hv)
    dsimp only at hdi
    rw [hmap_all] at hdi
    rw [hU_eq, induceAdjGraph_n, hdi]
    exact hvc.2
  have hiCur'_ind : ∀ u < inst'.G.n, ∀ v < inst'.G.n,
      iCur'.getD u false = true → iCur'.getD v false = true → adjBit inst'.G u v = false := by
    intro u hu v hv huc hvc
    rw [hiCur'_get u hu, curInIMask_getD _ _ _ _ (hU_mem u hu).1] at huc
    rw [hiCur'_get v hv, curInIMask_getD _ _ _ _ (hU_mem v hv).1] at hvc
    simp only [Bool.and_eq_true] at huc hvc
    cases ha : adjBit inst'.G u v
    · rfl
    · rw [hU_eq] at ha
      obtain ⟨_, _, hadj'⟩ := (adjBit_eq_true_iff (induceAdjGraph inst.G U) u v).mp ha
      rw [induceAdjGraph_adj_iff] at hadj'
      have hno := hI_ind _ (hU_mem u hu).1 _ (hU_mem v hv).1 huc.1.1 hvc.1.1
      rw [hno] at hadj'; exact absurd hadj' (by decide)
  have hiCur'_ext : ∀ w < inst'.G.n, iCur'.getD w false = false →
      degInMask inst'.G iCur' w ≤ D := by
    intro w hw hwc
    have hdi := degInMask_induced_eq (G := inst.G) (active := st.1.1)
      (mask := curInIMask inst.G I_mask st.1.1 Δ) hcur_sub w (hG'n ▸ hw)
    dsimp only at hdi
    rw [hU_eq, hiCur'_eq, hdi]
    by_cases hwI : I_mask.getD (U.getD w 0) false = true
    · have hzero : degInMask inst.G (curInIMask inst.G I_mask st.1.1 Δ) (U.getD w 0) = 0 := by
        rw [degInMask_eq_card _ _ (hU_mem w hw).1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hv
        rw [curInIMask_getD _ _ _ _ v.isLt] at hv
        simp only [Bool.and_eq_true] at hv
        have ha := (adjBit_eq_true_iff inst.G (U.getD w 0) v.val).mpr
          ⟨(hU_mem w hw).1, v.isLt, hv.2⟩
        have hno := hI_ind _ (hU_mem w hw).1 _ v.isLt hwI hv.1.1.1
        rw [hno] at ha; exact absurd ha (by decide)
      change degInMask inst.G (curInIMask inst.G I_mask st.1.1 Δ) (U.getD w 0) ≤ D
      rw [hzero]; exact Nat.zero_le D
    · have hwI' : I_mask.getD (U.getD w 0) false = false := by
        cases h : I_mask.getD (U.getD w 0) false <;> simp_all
      have hlt := (findHighBranchVertex_eq_n_iff Δ D inst.G I_mask st.1.1).mp hfind_end
        (U.getD w 0) (hU_mem w hw).1 (hU_mem w hw).2 hwI'
      change degInMask inst.G (curInIMask inst.G I_mask st.1.1 Δ) (U.getD w 0) ≤ D
      exact hlt.le
  obtain ⟨hiStar_len, hiStar_sub, hiStar_d2, _⟩ := greedyDist2IS_spec inst'.G iCur'
  have hiStar_card := greedyDist2IS_card_bound (G := inst'.G) (cand := iCur') (Δ := Δ) (D := D)
    hiCur'_ind (fun v hv hvc => le_of_eq (hiCur'_deg v hv hvc)) hiCur'_ext
  rw [List.take_of_length_le hiCur'_len.le, hiCur'_bw] at hiStar_card
  refine ⟨hn_le, hL'_len, hLw', hiStar_len, hiStar_d2,
    fun v hv hvs => hiCur'_deg v hv (hiStar_sub v hv hvs), ?_⟩
  calc inst.G.n ≤ 4 * M * (Δ + 2) * bitWeight (curInIMask inst.G I_mask st.1.1 Δ) := hcur_card
    _ ≤ 4 * M * (Δ + 2) * (((Δ + 1) * D + 1) * bitWeight iStar) := Nat.mul_le_mul_left _ hiStar_card
    _ = 4 * M * (Δ + 2) * ((Δ + 1) * D + 1) * bitWeight iStar := by ring

/-! ### Real parameter selection and exponential bounds -/

/-- For any `a : ℝ` and `b > 0`, there exists `N ≥ 1` with `a / N ≤ b`. -/
theorem exists_nat_pos_div_le {a b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, 1 ≤ N ∧ a / (N : ℝ) ≤ b := by
  refine ⟨max 1 (Nat.ceil (a / b)), le_max_left _ _, ?_⟩
  have hpos : (0 : ℝ) < (max 1 (Nat.ceil (a / b)) : ℕ) := by exact_mod_cast (by omega : 0 < max 1 _)
  rw [div_le_iff₀ hpos]
  have hceil : a / b ≤ (max 1 (Nat.ceil (a / b)) : ℕ) := by
    calc a / b ≤ (Nat.ceil (a / b) : ℝ) := Nat.le_ceil _
      _ ≤ (max 1 (Nat.ceil (a / b)) : ℕ) := by exact_mod_cast le_max_right 1 _
  have := mul_le_mul_of_nonneg_left hceil hb.le
  rw [mul_div_cancel₀ _ hb.ne'] at this
  exact this

/-- Real exponential upper bound on the block-solver state count
`(2 ^ d - 1) ^ m * 2 ^ (n' - m * d)`. -/
theorem block_rpow_le {d m n' n : ℕ} (hd : 1 ≤ d) (hmd : m * d ≤ n') (hn' : n' ≤ n) :
    (((2 ^ d - 1) ^ m * 2 ^ (n' - m * d) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - (-Real.logb 2 ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d)) * (m : ℝ)) := by
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2d_ge : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.pow_le_pow_right (by omega) hd
  have hr_pos : (0 : ℝ) < ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d) := div_pos (by linarith) h2d_pos
  have hcast : ((2 ^ d - 1 : ℕ) : ℝ) = (2 : ℝ) ^ d - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; rfl
  have hsplit : (((2 ^ d - 1) ^ m * 2 ^ (n' - m * d) : ℕ) : ℝ) =
      ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d) ^ m * (2 : ℝ) ^ n' := by
    push_cast
    rw [hcast, div_pow, ← pow_mul, mul_comm d m]
    have hpow : (2 : ℝ) ^ (m * d) * (2 : ℝ) ^ (n' - m * d) = (2 : ℝ) ^ n' := by
      rw [← pow_add, Nat.add_sub_cancel' hmd]
    have hne : (2 : ℝ) ^ (m * d) ≠ 0 := by positivity
    calc ((2 : ℝ) ^ d - 1) ^ m * (2 : ℝ) ^ (n' - m * d)
        = (((2 : ℝ) ^ d - 1) ^ m / (2 : ℝ) ^ (m * d)) *
            ((2 : ℝ) ^ (m * d) * (2 : ℝ) ^ (n' - m * d)) := by field_simp [hne]
      _ = ((2 : ℝ) ^ d - 1) ^ m / (2 : ℝ) ^ (m * d) * (2 : ℝ) ^ n' := by rw [hpow]
  rw [hsplit]
  have hpow_le : (2 : ℝ) ^ n' ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hn'
  have hr_eq : ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d) =
      (2 : ℝ) ^ (Real.logb 2 ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hr_pos).symm
  calc ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d) ^ m * (2 : ℝ) ^ n'
      ≤ ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d) ^ m * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = ((2 : ℝ) ^ (Real.logb 2 ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d))) ^ m * (2 : ℝ) ^ n := by
        rw [← hr_eq]
    _ = (2 : ℝ) ^ (Real.logb 2 ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d) * (m : ℝ)) *
          (2 : ℝ) ^ (n : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((n : ℝ) - (-Real.logb 2 ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d)) * (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- Quadratic bit-length bound for well-formed `ListColorInstance` encodings. -/
theorem encLen_wf_poly (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (inst : ListColorInstance),
      inst.lists.length ≤ inst.G.n → (∀ l ∈ inst.lists, l.length ≤ k) →
      (encListColorInstance inst).length + 1 ≤ K * (inst.G.n + 1) ^ 2 := by
  refine ⟨2 * k + 18, by omega, fun inst hL hLw => ?_⟩
  have h := length_encListColorInstance_le_of_wf hL hLw
  nlinarith

/-! ### Base case (`Δ = 0`) of Zamir's induction -/

/-- Base-case algorithm (`Δ = 0`): remove degree-0 vertices and run `blockListColorDecide k 1 · 0`
on the positive-degree core when `isFracBounded M 0 inst₀.G = true`. -/
private def zamirBaseAlg (k M : ℕ) (inst : ListColorInstance) : Bool :=
  let inst₀ := normListColor k inst
  if isFracBounded M 0 inst₀.G then
    let Z := (List.range inst₀.G.n).filter fun u =>
      decide (degInMask inst₀.G (List.replicate inst₀.G.n true) u = 0)
    let U := (List.range inst₀.G.n).filter fun u =>
      decide (0 < degInMask inst₀.G (List.replicate inst₀.G.n true) u)
    if Z.all fun u => (List.range k).any fun c => (inst₀.lists.getD u []).getD c false then
      blockListColorDecide k 1 (induceListColor inst₀ U) 0
    else false
  else false

/-- Base case `Δ = 0` of Zamir's inductive bounded-degree `k`-list-coloring algorithm. -/
theorem zamir_base (k M : ℕ) (hM : 1 ≤ M) :
    ∃ (μ : ℝ) (alg : ListColorInstance → Bool) (T S : ListColorInstance → ℕ) (C e : ℕ),
      0 < μ ∧ μ < 1 ∧
      ComputableInO alg encListColorInstance encBool T S ∧
      (∀ inst, isFracBounded M 0 inst.G = true → (alg inst = true ↔ HasListColoringAdj k inst)) ∧
      (∀ inst, alg inst = true → HasListColoringAdj k inst) ∧
      (∀ inst, (T inst + S inst : ℝ) ≤
        (C : ℝ) * ((encListColorInstance inst).length + 1 : ℝ) ^ e +
        (C : ℝ) * (2 - μ) ^ inst.G.n) := by
  have hnorm := computableInPolyTime_normListColor k
  have hG0 := computableInPolyTime_listColor_G.comp hnorm
  have hL0 := computableInPolyTime_listColor_lists.comp hnorm
  have hn0 := computableInPolyTime_adjGraph_n_unary.comp hG0
  have hall0 := (bitsReplicate true).comp hn0
  have hdeg0 : ComputableInPolyTime
      (fun p : ListColorInstance × ℕ =>
        degInMask (normListColor k p.1).G (List.replicate (normListColor k p.1).G.n true) p.2)
      (encPair encListColorInstance encUnary) encUnary :=
    computableInPolyTime_degInMask.comp
      (((hG0.comp (fst _ _)).prod (hall0.comp (fst _ _))).prod (snd _ _))
  have hZ : ComputableInPolyTime
      (fun inst : ListColorInstance =>
        (List.range (normListColor k inst).G.n).filter fun u =>
          decide (degInMask (normListColor k inst).G
            (List.replicate (normListColor k inst).G.n true) u = 0))
      encListColorInstance (encList encUnary) :=
    filterWithInput (test := fun (inst : ListColorInstance) (u : ℕ) =>
        decide (degInMask (normListColor k inst).G
          (List.replicate (normListColor k inst).G.n true) u = 0))
      (unary_range' hn0)
      ((unary_beq hdeg0 (const 0)).of_enc_eq fun q => by
        cases h : decide (degInMask (normListColor k q.1).G
          (List.replicate (normListColor k q.1).G.n true) q.2 = 0) <;> simp_all)
  have hU : ComputableInPolyTime
      (fun inst : ListColorInstance =>
        (List.range (normListColor k inst).G.n).filter fun u =>
          decide (0 < degInMask (normListColor k inst).G
            (List.replicate (normListColor k inst).G.n true) u))
      encListColorInstance (encList encUnary) :=
    filterWithInput (test := fun (inst : ListColorInstance) (u : ℕ) =>
        decide (0 < degInMask (normListColor k inst).G
          (List.replicate (normListColor k inst).G.n true) u))
      (unary_range' hn0)
      ((unary_lt' (const 0) hdeg0).of_enc_eq fun _ => rfl)
  have hZok : ComputableInPolyTime
      (fun inst : ListColorInstance =>
        ((List.range (normListColor k inst).G.n).filter fun u =>
          decide (degInMask (normListColor k inst).G
            (List.replicate (normListColor k inst).G.n true) u = 0)).all fun u =>
          (List.range k).any fun c => ((normListColor k inst).lists.getD u []).getD c false)
      encListColorInstance encBool :=
    allWithInput (test := fun (inst : ListColorInstance) (u : ℕ) =>
        (List.range k).any fun c => ((normListColor k inst).lists.getD u []).getD c false)
      hZ
      (anyWithInput (test := fun (p : ListColorInstance × ℕ) (c : ℕ) =>
          ((normListColor k p.1).lists.getD p.2 []).getD c false)
        (const (List.range k))
        ((bitsGetDWithInput
          (listGetDWithInput (hL0.comp ((fst _ _).comp (fst _ _)))
            ((snd _ _).comp (fst _ _)) [])
          (snd _ _) false).of_enc_eq fun _ => rfl))
  have hinstU : ComputableInPolyTime
      (fun inst : ListColorInstance =>
        (induceListColor (normListColor k inst)
          ((List.range (normListColor k inst).G.n).filter fun u =>
            decide (0 < degInMask (normListColor k inst).G
              (List.replicate (normListColor k inst).G.n true) u)), (0 : ℕ)))
      encListColorInstance (encPair encListColorInstance encUnary) :=
    (computableInPolyTime_induceListColor.comp (hnorm.prod hU)).prod (const 0)
  have hcond : ComputableInPolyTime
      (fun inst : ListColorInstance =>
        isFracBounded M 0 (normListColor k inst).G &&
        ((List.range (normListColor k inst).G.n).filter fun u =>
          decide (degInMask (normListColor k inst).G
            (List.replicate (normListColor k inst).G.n true) u = 0)).all fun u =>
          (List.range k).any fun c => ((normListColor k inst).lists.getD u []).getD c false)
      encListColorInstance encBool :=
    bool_and' ((computableInPolyTime_isFracBounded M 0).comp hG0) hZok
  obtain ⟨e_blk, hblk⟩ := computableInO_blockListColorDecide k 1 le_rfl
  obtain ⟨d_u, _, hinstU_deg⟩ := hinstU.exists_degree
  obtain ⟨d_c, _, hcond_deg⟩ := hcond.exists_degree
  obtain ⟨d_f, _, hf_deg⟩ :=
    (ComputableInPolyTime.const (α := ListColorInstance) (encIn := encListColorInstance)
      false).exists_degree
  have hcall := hblk.comp hinstU_deg.inO
  have halg_raw := ComputableInO.ite hcond_deg.inO hcall hf_deg.inO
  have halg_eq : (fun inst : ListColorInstance =>
      if (isFracBounded M 0 (normListColor k inst).G &&
          ((List.range (normListColor k inst).G.n).filter fun u =>
            decide (degInMask (normListColor k inst).G
              (List.replicate (normListColor k inst).G.n true) u = 0)).all fun u =>
            (List.range k).any fun c => ((normListColor k inst).lists.getD u []).getD c false) then
        blockListColorDecide k 1 (induceListColor (normListColor k inst)
          ((List.range (normListColor k inst).G.n).filter fun u =>
            decide (0 < degInMask (normListColor k inst).G
              (List.replicate (normListColor k inst).G.n true) u))) 0
      else false) = zamirBaseAlg k M := by
    funext inst; dsimp only [zamirBaseAlg]
    cases isFracBounded M 0 (normListColor k inst).G <;>
      cases ((List.range (normListColor k inst).G.n).filter fun u =>
        decide (degInMask (normListColor k inst).G
          (List.replicate (normListColor k inst).G.n true) u = 0)).all _ <;> rfl
  have halg : ComputableInO (zamirBaseAlg k M) encListColorInstance encBool _ _ :=
    halg_eq ▸ halg_raw
  -- Exponent `δ = 1 - 1 / M < 1`
  have hδ : 1 - (1 : ℝ) / (M : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / (M : ℝ) := div_pos zero_lt_one (by exact_mod_cast hM)
    linarith
  obtain ⟨K_wf, hK_wf_pos, hK_wf⟩ := encLen_wf_poly k
  obtain ⟨μ, hμ0, hμ1, C_sub, hC_sub_pos, hsub⟩ :=
    exists_subtwo_of_exp_lt_one hδ (2 * e_blk)
  let e_poly := max (max d_c d_u) d_f
  let C_blk : ℕ := (K_wf + 1) ^ e_blk
  let C_tot : ℕ := Nat.ceil (C_sub * (2 * (C_blk : ℝ) + 4)) + 8
  refine ⟨μ, zamirBaseAlg k M, _, _, C_tot, e_poly, hμ0, hμ1, halg, ?_, ?_, ?_⟩
  · intro inst hbdd
    dsimp only [zamirBaseAlg]
    set inst₀ := normListColor k inst
    have hbdd0 : isFracBounded M 0 inst₀.G = true := by
      dsimp only [inst₀]; rw [normListColor_G]; exact hbdd
    rw [hbdd0]; simp only [↓reduceIte]
    have hrem := hasListColoringAdj_iff_remove_degZero (k := k) inst₀
    dsimp only at hrem
    rw [← hasListColoringAdj_normListColor_iff k inst, hrem]
    set Z := (List.range inst₀.G.n).filter fun u =>
      decide (degInMask inst₀.G (List.replicate inst₀.G.n true) u = 0)
    set U := (List.range inst₀.G.n).filter fun u =>
      decide (0 < degInMask inst₀.G (List.replicate inst₀.G.n true) u)
    have hlay : ValidBlockLayout k 1 (induceListColor inst₀ U) 0 := by
      rw [validBlockLayout_iff]
      exact ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    by_cases hZa : Z.all (fun u => (List.range k).any fun c =>
        (inst₀.lists.getD u []).getD c false) = true
    · simp only [hZa, ↓reduceIte, blockListColorDecide_eq_true_iff le_rfl hlay]
      have hZp : ∀ u ∈ Z, ∃ c < k, (inst₀.lists.getD u []).getD c false = true := by
        intro u hu
        obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp (List.all_eq_true.mp hZa u hu)
        exact ⟨c, List.mem_range.mp hc1, hc2⟩
      exact ⟨fun h => ⟨hZp, h⟩, fun h => h.2⟩
    · simp only [hZa, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨hZp, _⟩
      exact hZa (List.all_eq_true.mpr fun u hu => by
        obtain ⟨c, hck, hc⟩ := hZp u hu
        exact List.any_eq_true.mpr ⟨c, List.mem_range.mpr hck, hc⟩)
  · intro inst htrue
    dsimp only [zamirBaseAlg] at htrue
    set inst₀ := normListColor k inst
    split_ifs at htrue with hbdd hZa
    have hrem := hasListColoringAdj_iff_remove_degZero (k := k) inst₀
    dsimp only at hrem
    rw [← hasListColoringAdj_normListColor_iff k inst, hrem]
    set U := (List.range inst₀.G.n).filter fun u =>
      decide (0 < degInMask inst₀.G (List.replicate inst₀.G.n true) u)
    have hlay : ValidBlockLayout k 1 (induceListColor inst₀ U) 0 := by
      rw [validBlockLayout_iff]
      exact ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    refine ⟨fun u hu => ?_, (blockListColorDecide_eq_true_iff le_rfl hlay).mp htrue⟩
    obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp (List.all_eq_true.mp hZa u hu)
    exact ⟨c, List.mem_range.mp hc1, hc2⟩
  · intro inst
    dsimp only
    set L := (encListColorInstance inst).length + 1
    have hL_pos : 1 ≤ L := by omega
    have hpow_le : ∀ d ≤ e_poly, (L ^ d : ℝ) ≤ (L : ℝ) ^ e_poly := fun d hd => by
      exact_mod_cast Nat.pow_le_pow_right hL_pos hd
    have h1 := hpow_le d_c (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 := hpow_le d_u (le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 := hpow_le d_f (le_max_right _ _)
    split_ifs with hcond_t
    · simp only [Bool.and_eq_true, normListColor_G] at hcond_t
      have hbdd := (isFracBounded_eq_true_iff M 0 inst.G).mp hcond_t.1
      set inst₀ := normListColor k inst
      set U := (List.range inst₀.G.n).filter fun u =>
        decide (0 < degInMask inst₀.G (List.replicate inst₀.G.n true) u)
      set instU := induceListColor inst₀ U
      have hUn : instU.G.n = U.length := by rw [induceListColor_G, induceAdjGraph_n]
      have hU_le : M * U.length ≤ (M - 1) * inst.G.n := by
        have hsum : U.length +
            ((List.range inst.G.n).filter fun u =>
              decide (degInMask inst.G (List.replicate inst.G.n true) u = 0)).length =
            inst.G.n := by
          have hcomp : ∀ (l : List ℕ) (p : ℕ → Bool),
              (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
            intro l p; induction l with
            | nil => simp
            | cons a l ih => cases hpa : p a <;> simp [hpa] <;> omega
          have heq : (fun u => !decide (0 < degInMask inst.G (List.replicate inst.G.n true) u)) =
              (fun u => decide (degInMask inst.G (List.replicate inst.G.n true) u = 0)) := by
            funext u; cases h : degInMask inst.G (List.replicate inst.G.n true) u <;> simp
          have h := hcomp (List.range inst.G.n)
            (fun u => decide (0 < degInMask inst.G (List.replicate inst.G.n true) u))
          rw [heq, List.length_range] at h
          simpa [U, inst₀, normListColor_G] using h
        have hZ_eq : ((List.range inst.G.n).filter fun u =>
            decide (degInMask inst.G (List.replicate inst.G.n true) u = 0)).length =
            (Finset.univ.filter fun v : Fin inst.G.n =>
              inst.G.toSimpleGraph.degree v ≤ 0).card := by
          have hlen_bw : ∀ (l : List ℕ) (p : ℕ → Bool),
              (l.filter p).length = bitWeight (l.map p) := by
            intro l p; induction l with
            | nil => simp [bitWeight_nil]
            | cons a l ih =>
              rw [List.filter_cons, List.map_cons, bitWeight_cons]
              cases p a <;> simp [ih]; omega
          rw [hlen_bw, bitWeight_eq_card_setOfBits (n := inst.G.n) (by simp)]
          congr 1; ext v
          rw [mem_setOfBits_iff]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [List.getD_eq_getElem _ false (by simp [v.isLt]), List.getElem_map, List.getElem_range,
            decide_eq_true_eq, degInMask_all_eq_degree inst.G v.isLt, Fin.eta]
          omega
        rw [hZ_eq] at hsum
        have hM1 : (M - 1) * inst.G.n + inst.G.n = M * inst.G.n := by
          cases M with
          | zero => omega
          | succ M' => simp [Nat.succ_mul]
        nlinarith
      have hU_real : (U.length : ℝ) ≤ (1 - (1 : ℝ) / (M : ℝ)) * (inst.G.n : ℝ) := by
        have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have h1' : (M : ℝ) * (U.length : ℝ) ≤ ((M : ℝ) - 1) * (inst.G.n : ℝ) := by
          have hsubM : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hM
          rw [← hsubM]; exact_mod_cast hU_le
        have hdiv : (U.length : ℝ) ≤ (((M : ℝ) - 1) * (inst.G.n : ℝ)) / (M : ℝ) :=
          (le_div_iff₀' hMp).mpr h1'
        have heq : (((M : ℝ) - 1) * (inst.G.n : ℝ)) / (M : ℝ) =
            (1 - (1 : ℝ) / (M : ℝ)) * (inst.G.n : ℝ) := by field_simp [hMp.ne']
        rwa [heq] at hdiv
      have heff0 : effBlocks 1 instU 0 = 0 := by simp [effBlocks_eq]
      have hU_wf : instU.lists.length ≤ instU.G.n ∧ ∀ l ∈ instU.lists, l.length ≤ k := by
        refine ⟨by simp [instU, induceListColor_lists, induceListColor_G, induceAdjGraph_n],
          fun l hl => ?_⟩
        rw [induceListColor_lists, List.mem_map] at hl
        rcases hl with ⟨u, hu, rfl⟩
        have hult : u < inst.G.n := by
          have := List.mem_range.mp (List.mem_filter.mp hu).1; rwa [normListColor_G] at this
        have hwf := normListColor_wf k inst
        rw [List.getD_eq_getElem _ [] (hwf.1.symm ▸ hult)]
        exact (hwf.2 _ (List.getElem_mem (hwf.1.symm ▸ hult))).le
      have hU_len_le : instU.G.n ≤ inst.G.n := by
        rw [hUn]; exact (List.length_filter_le _ _).trans (by simp [inst₀, normListColor_G])
      have hencU : (encListColorInstance instU).length + 0 + 1 ≤
          (K_wf + 1) * (inst.G.n + 1) ^ 2 := by
        have h1 := hK_wf instU hU_wf.1 hU_wf.2
        have hsq : (instU.G.n + 1) ^ 2 ≤ (inst.G.n + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        nlinarith
      have hblk_real : (((2 ^ 1 - 1) ^ effBlocks 1 instU 0 *
          2 ^ (instU.G.n - effBlocks 1 instU 0 * 1) *
          ((encListColorInstance instU).length + 0 + 1) ^ e_blk : ℕ) : ℝ) ≤
          (C_blk : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) := by
        rw [heff0, pow_zero, one_mul, Nat.zero_mul, Nat.sub_zero, hUn]
        push_cast
        have h2U : (2 : ℝ) ^ U.length ≤ (2 : ℝ) ^ ((1 - (1 : ℝ) / (M : ℝ)) * (inst.G.n : ℝ)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hU_real
        have hpowU : (((encListColorInstance instU).length + 0 + 1 : ℕ) : ℝ) ^ e_blk ≤
            (C_blk : ℝ) * ((inst.G.n : ℝ) + 1) ^ (2 * e_blk) := by
          have h1 : (((encListColorInstance instU).length + 0 + 1 : ℕ) : ℝ) ≤
              ((K_wf + 1 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 := by exact_mod_cast hencU
          calc _ ≤ (((K_wf + 1 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2) ^ e_blk :=
                pow_le_pow_left₀ (by positivity) h1 e_blk
            _ = (((K_wf + 1 : ℕ) : ℝ) ^ e_blk) * (((inst.G.n : ℝ) + 1) ^ 2) ^ e_blk :=
                mul_pow _ _ _
            _ = (C_blk : ℝ) * ((inst.G.n : ℝ) + 1) ^ (2 * e_blk) := by
                rw [← pow_mul]; push_cast [C_blk]; rfl
        have hmul := mul_le_mul h2U hpowU (by positivity) (by positivity)
        have hsubn := hsub inst.G.n
        calc (2 : ℝ) ^ U.length * (((encListColorInstance instU).length : ℝ) + 0 + 1) ^ e_blk
            = (2 : ℝ) ^ U.length *
                (((encListColorInstance instU).length + 0 + 1 : ℕ) : ℝ) ^ e_blk := by
              push_cast; ring
          _ ≤ (2 : ℝ) ^ ((1 - (1 : ℝ) / (M : ℝ)) * (inst.G.n : ℝ)) *
                ((C_blk : ℝ) * ((inst.G.n : ℝ) + 1) ^ (2 * e_blk)) := hmul
          _ = (C_blk : ℝ) * ((2 : ℝ) ^ ((1 - (1 : ℝ) / (M : ℝ)) * (inst.G.n : ℝ)) *
                ((inst.G.n : ℝ) + 1) ^ (2 * e_blk)) := by ring
          _ ≤ (C_blk : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) :=
                mul_le_mul_of_nonneg_left hsubn (Nat.cast_nonneg _)
      have hC_ge : C_sub * (2 * (C_blk : ℝ) + 4) ≤ (C_tot : ℝ) := by
        have := Nat.le_ceil (C_sub * (2 * (C_blk : ℝ) + 4))
        have h1 : (C_tot : ℝ) = (Nat.ceil (C_sub * (2 * (C_blk : ℝ) + 4)) : ℝ) + 8 := by
          dsimp only [C_tot]; push_cast; rfl
        linarith
      have hC_ge8 : (8 : ℝ) ≤ (C_tot : ℝ) := by
        dsimp only [C_tot]; push_cast
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (C_sub * (2 * (C_blk : ℝ) + 4)))]
      have h2m_pos : (0 : ℝ) ≤ (2 - μ) ^ inst.G.n := by
        exact pow_nonneg (by linarith) _
      have hLp_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ e_poly := by
        exact_mod_cast Nat.one_le_pow e_poly L hL_pos
      have hL_cast : ((encListColorInstance inst).length : ℝ) + 1 = (L : ℝ) := by
        dsimp only [L]; push_cast; rfl
      have hblk_r : (((2 ^ 1 - 1 : ℕ) ^ effBlocks 1 instU 0 : ℕ) : ℝ) *
          (2 : ℝ) ^ (instU.G.n - effBlocks 1 instU 0 * 1) *
          (((encListColorInstance instU).length : ℝ) + 0 + 1) ^ e_blk ≤
          (C_blk : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) := by
        push_cast at hblk_real ⊢; exact hblk_real
      push_cast
      rw [hL_cast]
      have hblk_r' : (1 : ℝ) ^ effBlocks 1 instU 0 *
          (2 : ℝ) ^ (instU.G.n - effBlocks 1 instU 0 * 1) *
          (((encListColorInstance instU).length : ℝ) + 0 + 1) ^ e_blk ≤
          (C_blk : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) := by
        simpa [Nat.cast_pow] using hblk_r
      nlinarith
    · have hC_ge8 : (8 : ℝ) ≤ (C_tot : ℝ) := by
        dsimp only [C_tot]; push_cast
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (C_sub * (2 * (C_blk : ℝ) + 4)))]
      have h2m_pos : (0 : ℝ) ≤ (2 - μ) ^ inst.G.n := pow_nonneg (by linarith) _
      have hLp_nn : (0 : ℝ) ≤ (L : ℝ) ^ e_poly := by positivity
      have hL_cast : ((encListColorInstance inst).length : ℝ) + 1 = (L : ℝ) := by
        dsimp only [L]; push_cast; rfl
      push_cast
      rw [hL_cast]
      nlinarith


end Papers.arxiv_2607_27159
