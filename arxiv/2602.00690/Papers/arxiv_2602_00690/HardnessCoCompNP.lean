module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00690.HardnessCommon

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# `NP` Membership for Co-comparability and AT-Free Miniature Painting (`arXiv:2602.00690v1`)

This module proves unconditionally under standard Lean axioms that **Miniature Painting** restricted
to co-comparability graphs (`IsCoComparabilityGraph`) and AT-free graphs (`IsATFree`) both belong to
`Cslib.Complexity.NP encPaintingDecisionInstance`.

## Main results

* `miniaturePainting_coComparability_mem_NP`: `MiniaturePaintingLang` on co-comparability graphs
  lies in `NP` (via an `n × n` strict-partial-order witness matrix for `Gᶜ`).
* `miniaturePainting_atFree_mem_NP`: `MiniaturePaintingLang` on AT-free graphs lies in `NP` (via a
  direct polynomial-time BFS asteroidal-triple recognizer).
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### `NP` membership for co-comparability graphs -/

section CoCompNP

/-- Matrix verifier for `IsCoComparabilityGraph`: `w[i * n + j]` encodes `r.lt V[i] V[j]`. -/
private def checkCoCompPred (p : PaintingInstance × List Bool) : Bool :=
  let G := p.1.graph
  let V := G.distinctVertices
  let n := V.length
  let idx := List.range n
  let lt := fun i j ↦ p.2.getD (i * n + j) false
  (idx.all fun i ↦ !lt i i) &&
  (idx.all fun i ↦ idx.all fun j ↦ idx.all fun k ↦ (!lt i j || !lt j k) || lt i k) &&
  (idx.all fun i ↦ idx.all fun j ↦
    decide (i = j) ||
      decide ((!G.adjBool (V.getD i 0) (V.getD j 0)) = (lt i j || lt j i)))

private theorem computableInPolyTime_checkCoCompPred :
    ComputableInPolyTime checkCoCompPred (encPair encPaintingInstance encBits) encBool := by
  unfold checkCoCompPred
  set e0 := encPair encPaintingInstance encBits
  have hG0 : ComputableInPolyTime (fun p : PaintingInstance × List Bool ↦ p.1.graph)
      e0 encGraph :=
    encPaintingInstance_graph_polyTime (ComputableInPolyTime.fst encPaintingInstance encBits)
  have hV0 : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦ p.1.graph.distinctVertices) e0 (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG0
  have hn0 : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦ p.1.graph.distinctVertices.length) e0 encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV0
  have hidx0 : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦ List.range p.1.graph.distinctVertices.length)
      e0 (encList encUnary) :=
    ComputableInPolyTime.range.comp hn0
  have hirrefl : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (List.range p.1.graph.distinctVertices.length).all fun i ↦
          !p.2.getD (i * p.1.graph.distinctVertices.length + i) false) e0 encBool := by
    refine ComputableInPolyTime.allWithInput hidx0 ?_
    set e1 := encPair e0 encUnary
    have hw : ComputableInPolyTime (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.1.2)
        e1 encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hn : ComputableInPolyTime
        (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.1.1.graph.distinctVertices.length)
        e1 encUnary := hn0.comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.2)
        e1 encUnary := ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hw
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi hn) hi) false)
  have htrans : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (List.range p.1.graph.distinctVertices.length).all fun i ↦
          (List.range p.1.graph.distinctVertices.length).all fun j ↦
            (List.range p.1.graph.distinctVertices.length).all fun k ↦
              (!p.2.getD (i * p.1.graph.distinctVertices.length + j) false ||
                !p.2.getD (j * p.1.graph.distinctVertices.length + k) false) ||
              p.2.getD (i * p.1.graph.distinctVertices.length + k) false) e0 encBool := by
    have hidx1 := hidx0.comp (ComputableInPolyTime.fst e0 encUnary)
    have hidx2 := hidx1.comp (ComputableInPolyTime.fst (encPair e0 encUnary) encUnary)
    refine ComputableInPolyTime.allWithInput hidx0
      (ComputableInPolyTime.allWithInput hidx1 (ComputableInPolyTime.allWithInput hidx2 ?_))
    set e3 := encPair (encPair (encPair e0 encUnary) encUnary) encUnary
    have hp0 : ComputableInPolyTime
        (fun q : (((PaintingInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.1) e3 e0 :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hw := (ComputableInPolyTime.snd encPaintingInstance encBits).comp hp0
    have hn := hn0.comp hp0
    have hi : ComputableInPolyTime
        (fun q : (((PaintingInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) e3 encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hj : ComputableInPolyTime
        (fun q : (((PaintingInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.2) e3 encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hk : ComputableInPolyTime
        (fun q : (((PaintingInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ q.2) e3 encUnary :=
      ComputableInPolyTime.snd _ _
    have hij := ComputableInPolyTime.bitsGetDWithInput hw
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi hn) hj) false
    have hjk := ComputableInPolyTime.bitsGetDWithInput hw
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hj hn) hk) false
    have hik := ComputableInPolyTime.bitsGetDWithInput hw
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi hn) hk) false
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp hij) (ComputableInPolyTime.bool_not.comp hjk)) hik
  have hcomp : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (List.range p.1.graph.distinctVertices.length).all fun i ↦
          (List.range p.1.graph.distinctVertices.length).all fun j ↦
            decide (i = j) ||
              decide ((!p.1.graph.adjBool (p.1.graph.distinctVertices.getD i 0)
                  (p.1.graph.distinctVertices.getD j 0)) =
                (p.2.getD (i * p.1.graph.distinctVertices.length + j) false ||
                  p.2.getD (j * p.1.graph.distinctVertices.length + i) false))) e0 encBool := by
    have hidx1 := hidx0.comp (ComputableInPolyTime.fst e0 encUnary)
    refine ComputableInPolyTime.allWithInput hidx0 (ComputableInPolyTime.allWithInput hidx1 ?_)
    set e2 := encPair (encPair e0 encUnary) encUnary
    have hp0 : ComputableInPolyTime
        (fun q : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ q.1.1) e2 e0 :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hw := (ComputableInPolyTime.snd encPaintingInstance encBits).comp hp0
    have hG := hG0.comp hp0
    have hV := hV0.comp hp0
    have hn := hn0.comp hp0
    have hi : ComputableInPolyTime
        (fun q : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) e2 encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime
        (fun q : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ q.2) e2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hvi := ComputableInPolyTime.listGetDWithInput hV hi 0
    have hvj := ComputableInPolyTime.listGetDWithInput hV hj 0
    have hadj := Graph.computableInPolyTime_adjBool_comp hG hvi hvj
    have hij := ComputableInPolyTime.bitsGetDWithInput hw
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi hn) hj) false
    have hji := ComputableInPolyTime.bitsGetDWithInput hw
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hj hn) hi) false
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.unary_eq' hi hj)
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.bool_not.comp hadj)
        (ComputableInPolyTime.bool_or' hij hji))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hirrefl htrans) hcomp

/-- **NP membership for co-comparability graphs**. -/
theorem miniaturePainting_coComparability_mem_NP :
    MiniaturePaintingLang (fun inst ↦ IsCoComparabilityGraph inst.graph.induced) ∈
      Cslib.Complexity.NP encPaintingDecisionInstance := by
  refine miniaturePainting_mem_NP_of_npPred (Polynomial.X ^ 2) checkCoCompPred
    computableInPolyTime_checkCoCompPred ?_ ?_
  · intro inst w hw
    unfold checkCoCompPred at hw
    dsimp only at hw
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hirr, htr⟩, hcmp⟩ := hw
    set V := inst.graph.distinctVertices
    set n := V.length
    let rel (u v : {x // x ∈ inst.graph.vertices}) : Prop :=
      w.getD (V.idxOf u.1 * n + V.idxOf v.1) false = true
    have hidx : ∀ u : {x // x ∈ inst.graph.vertices}, V.idxOf u.1 < n := fun u ↦
      List.idxOf_lt_length_iff.mpr (inst.graph.mem_distinctVertices.mpr u.2)
    have hrel_irr : ∀ u, ¬ rel u u := fun u hu ↦
      Bool.noConfusion (hu.symm.trans (hirr (V.idxOf u.1) (hidx u)))
    have hrel_tr : ∀ u v z, rel u v → rel v z → rel u z := fun u v z huv hvz ↦ by
      have h := htr (V.idxOf u.1) (hidx u) (V.idxOf v.1) (hidx v) (V.idxOf z.1) (hidx z)
      rcases h with (h1 | h2) | h3
      · exact Bool.noConfusion (huv.symm.trans h1)
      · exact Bool.noConfusion (hvz.symm.trans h2)
      · exact h3
    let po : PartialOrder {x // x ∈ inst.graph.vertices} :=
      { le := fun u v ↦ u = v ∨ rel u v
        lt := rel
        le_refl := fun _ ↦ Or.inl rfl
        le_trans := fun a b c hab hbc ↦ by
          rcases hab with rfl | hab
          · exact hbc
          · rcases hbc with rfl | hbc
            · exact Or.inr hab
            · exact Or.inr (hrel_tr a b c hab hbc)
        lt_iff_le_not_ge := fun a b ↦ by
          constructor
          · intro hab
            refine ⟨Or.inr hab, ?_⟩
            rintro (hEq | hba)
            · exact hrel_irr a (hEq ▸ hab)
            · exact hrel_irr a (hrel_tr a b a hab hba)
          · rintro ⟨hEq | hab, hnot⟩
            · exact (hnot (Or.inl hEq.symm)).elim
            · exact hab
        le_antisymm := fun a b hab hba ↦ by
          rcases hab with rfl | hab
          · rfl
          · rcases hba with rfl | hba
            · rfl
            · exact (hrel_irr a (hrel_tr a b a hab hba)).elim }
    rw [isCoComparabilityGraph_iff]
    refine ⟨po, fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.compl_adj, ne_eq, not_true_eq_false, false_and, false_iff, not_or]
      exact ⟨hrel_irr u, hrel_irr u⟩
    · have hij : V.idxOf u.1 ≠ V.idxOf v.1 := by
        intro hEq
        have := congrArg (V.getD · 0) hEq
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hidx u), List.getElem?_eq_getElem (hidx v)] at this
        simp only [Option.getD_some, List.getElem_idxOf (hidx u),
          List.getElem_idxOf (hidx v)] at this
        exact huv (Subtype.ext this)
      have hc := hcmp (V.idxOf u.1) (hidx u) (V.idxOf v.1) (hidx v)
      rcases hc with hEq | hc
      · exact (hij hEq).elim
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hidx u), List.getElem?_eq_getElem (hidx v)] at hc
        simp only [Option.getD_some, List.getElem_idxOf (hidx u),
          List.getElem_idxOf (hidx v)] at hc
        rw [SimpleGraph.compl_adj]
        have hnonadj : ¬ inst.graph.induced.Adj u v ↔
            (!inst.graph.adjBool u.1 v.1) = true := by
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, inst.graph.adjBool_eq_true_iff]
          rfl
        have hiff : ((!inst.graph.adjBool u.1 v.1) = true) ↔
            ((w.getD (V.idxOf u.1 * n + V.idxOf v.1) false ||
              w.getD (V.idxOf v.1 * n + V.idxOf u.1) false) = true) := by
          rw [hc]
        simp only [huv, ne_eq, not_false_eq_true, true_and, hnonadj, hiff, Bool.or_eq_true]
        rfl
  · intro inst hcc
    classical
    obtain ⟨r, hr⟩ := isCoComparabilityGraph_iff.mp hcc
    have hr_irr : ∀ x, ¬ r.lt x x := fun x h ↦ ((r.lt_iff_le_not_ge x x).mp h).2 (r.le_refl x)
    have hr_tr : ∀ a b c, r.lt a b → r.lt b c → r.lt a c := fun a b c h1 h2 ↦
      (r.lt_iff_le_not_ge a c).mpr
        ⟨r.le_trans a b c ((r.lt_iff_le_not_ge a b).mp h1).1 ((r.lt_iff_le_not_ge b c).mp h2).1,
          fun hca ↦ ((r.lt_iff_le_not_ge a b).mp h1).2
            (r.le_trans b c a ((r.lt_iff_le_not_ge b c).mp h2).1 hca)⟩
    set V := inst.graph.distinctVertices
    set n := V.length
    let row (i : ℕ) : List Bool :=
      (List.range n).map fun j ↦
        if hi : i < n then
          if hj : j < n then
            decide (r.lt ⟨V[i], inst.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩
              ⟨V[j], inst.graph.mem_distinctVertices.mp (List.getElem_mem hj)⟩)
          else false
        else false
    let w : List Bool := ((List.range n).map row).flatten
    have hrow_len : ∀ i, (row i).length = n := fun i ↦ by simp [row]
    have hw_len : w.length = n * n := by
      have hlen_flat : ∀ (l : List (List Bool)),
          (∀ s ∈ l, s.length = n) → l.flatten.length = l.length * n := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons,
            hl a List.mem_cons_self, ih (fun s hs ↦ hl s (List.mem_cons_of_mem a hs))]
          ring
      rw [hlen_flat _ (fun s hs ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs; exact hrow_len i)]
      simp
    have hw_get : ∀ i j (hi : i < n) (hj : j < n) (k : ℕ),
        (w ++ List.replicate k false).getD (i * n + j) false =
          decide (r.lt ⟨V[i], inst.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩
            ⟨V[j], inst.graph.mem_distinctVertices.mp (List.getElem_mem hj)⟩) := by
      intro i j hi hj k
      have hij_lt : i * n + j < w.length := by
        rw [hw_len]
        calc i * n + j < i * n + n := Nat.add_lt_add_left hj _
          _ = (i + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hij_lt,
        List.getElem?_eq_getElem hij_lt, Option.getD_some]
      have hflat_get : ∀ (l : List (List Bool)) (a b : ℕ) (ha : a < l.length) (hb : b < n)
          (hl : ∀ s ∈ l, s.length = n) (hab : a * n + b < l.flatten.length),
          l.flatten[a * n + b]'hab =
            (l[a]'ha)[b]'(by rw [hl _ (List.getElem_mem ha)]; exact hb) := by
        intro l
        induction l with
        | nil => intro a _ ha; simp at ha
        | cons x xs ih =>
          intro a b ha hb hl hab
          have hx : x.length = n := hl x List.mem_cons_self
          cases a with
          | zero =>
            simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
            rw [List.getElem_append_left (by omega)]
          | succ a' =>
            simp only [List.flatten_cons, List.getElem_cons_succ]
            have hge : x.length ≤ (a' + 1) * n + b := by rw [hx]; nlinarith
            rw [List.getElem_append_right hge]
            have hsub : (a' + 1) * n + b - x.length = a' * n + b := by
              rw [hx, Nat.add_mul, Nat.one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
            have hab' : a' * n + b < xs.flatten.length := by
              rw [List.flatten_cons, List.length_append] at hab; omega
            have hstep := ih a' b (by simpa using ha) hb
              (fun s hs ↦ hl s (List.mem_cons_of_mem x hs)) hab'
            simpa only [hsub] using hstep
      have h := hflat_get ((List.range n).map row) i j (by simpa using hi) hj
        (fun s hs ↦ by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs; exact hrow_len r) hij_lt
      simpa [w, row, hi, hj] using h
    refine ⟨w, by simp [hw_len, pow_two], fun k ↦ ?_⟩
    unfold checkCoCompPred
    dsimp only
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rw [hw_get i i hi hi k]
      simp [hr_irr]
    · intro i hi j hj l hl
      rw [hw_get i j hi hj k, hw_get j l hj hl k, hw_get i l hi hl k]
      set ui : {x // x ∈ inst.graph.vertices} :=
        ⟨V[i], inst.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩
      set uj : {x // x ∈ inst.graph.vertices} :=
        ⟨V[j], inst.graph.mem_distinctVertices.mp (List.getElem_mem hj)⟩
      set ul : {x // x ∈ inst.graph.vertices} :=
        ⟨V[l], inst.graph.mem_distinctVertices.mp (List.getElem_mem hl)⟩
      by_cases h1 : r.lt ui uj <;> by_cases h2 : r.lt uj ul
      · exact Or.inr (by simp [hr_tr ui uj ul h1 h2])
      · exact Or.inl (Or.inr (by simp [h2]))
      · exact Or.inl (Or.inl (by simp [h1]))
      · exact Or.inl (Or.inl (by simp [h1]))
    · intro i hi j hj
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        rw [hw_get i j hi hj k, hw_get j i hj hi k]
        have hgetV : ∀ s (hs : s < n), V.getD s 0 = V[s] := fun s hs ↦ by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; rfl
        rw [hgetV i hi, hgetV j hj]
        set ui : {x // x ∈ inst.graph.vertices} :=
          ⟨V[i], inst.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩
        set uj : {x // x ∈ inst.graph.vertices} :=
          ⟨V[j], inst.graph.mem_distinctVertices.mp (List.getElem_mem hj)⟩
        have huij : ui ≠ uj := by
          intro hEq
          have hval : V[i] = V[j] := congrArg Subtype.val hEq
          have := List.nodup_iff_injective_getElem.mp inst.graph.nodup_distinctVertices
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hval
          exact hij (by simpa using this)
        rw [Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', Bool.eq_false_iff, Bool.or_eq_true, decide_eq_true_eq]
        have hcomp := hr ui uj
        rw [SimpleGraph.compl_adj] at hcomp
        constructor
        · intro hnot
          rw [ne_eq, inst.graph.adjBool_eq_true_iff] at hnot
          exact hcomp.mp ⟨huij, hnot⟩
        · intro hor hadj
          rw [inst.graph.adjBool_eq_true_iff] at hadj
          exact (hcomp.mpr hor).2 hadj

end CoCompNP

/-! ### `NP` membership for AT-free graphs -/

section ATFreeNP

/-- Computable neighbor-avoiding walk check via `bfsVerts`. -/
private def hasNeighborAvoidingWalkBool (G : Graph) (u v w : ℕ) : Bool :=
  !decide (u = w) && !decide (v = w) && !G.adjBool w u && !G.adjBool w v &&
    (bfsVerts G (G.distinctVertices.filter fun t ↦ !decide (t = w) && !G.adjBool w t) u).contains v

/-- Computable AT-free recognizer. -/
private def isATFreeBool (G : Graph) : Bool :=
  let V := G.distinctVertices
  V.all fun x ↦
    V.all fun y ↦
      V.all fun z ↦
        !(hasNeighborAvoidingWalkBool G x y z &&
          hasNeighborAvoidingWalkBool G y z x &&
          hasNeighborAvoidingWalkBool G z x y)

private theorem hasNeighborAvoidingWalkBool_eq_true_iff (G : Graph)
    (u v w : {x // x ∈ G.vertices}) :
    hasNeighborAvoidingWalkBool G u.1 v.1 w.1 = true ↔
      HasNeighborAvoidingWalk G.induced u v w := by
  unfold hasNeighborAvoidingWalkBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    List.contains_iff_mem, mem_bfsVerts_iff, hasNeighborAvoidingWalk_iff]
  have hnot_adj : ∀ a : {x // x ∈ G.vertices},
      G.adjBool w.1 a.1 ≠ true ↔ ¬ G.induced.Adj w a := by
    intro a
    rw [ne_eq, G.adjBool_eq_true_iff]
    rfl
  have hmem_filt : ∀ a : {x // x ∈ G.vertices},
      a.1 ∈ (G.distinctVertices.filter fun t ↦ !decide (t = w.1) && !G.adjBool w.1 t) ↔
        (a ≠ w ∧ ¬ G.induced.Adj w a) := by
    intro a
    rw [List.mem_filter]
    simp only [G.mem_distinctVertices.mpr a.2, true_and, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, decide_eq_true_eq, hnot_adj a, ne_eq, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _, _, _, _, ⟨p⟩⟩
    refine ⟨p.map ⟨Subtype.val, fun h ↦ h⟩, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨q, _, rfl⟩ := hz
    exact (hmem_filt q.1).mp q.2
  · rintro ⟨p, hp⟩
    have hu_ok := hp u p.start_mem_support
    have hv_ok := hp v p.end_mem_support
    have huF := (hmem_filt u).mpr hu_ok
    have hvF := (hmem_filt v).mpr hv_ok
    have hreach : (G.induced.induce {x | x.1 ∈ G.distinctVertices.filter fun t ↦
        !decide (t = w.1) && !G.adjBool w.1 t}).Reachable ⟨u, huF⟩ ⟨v, hvF⟩ := by
      have hbuild : ∀ {a b : {x // x ∈ G.vertices}} (q : G.induced.Walk a b),
          (∀ z ∈ q.support, z ≠ w ∧ ¬ G.induced.Adj w z) →
          ∀ (ha : a.1 ∈ G.distinctVertices.filter fun t ↦ !decide (t = w.1) && !G.adjBool w.1 t)
            (hb : b.1 ∈ G.distinctVertices.filter fun t ↦ !decide (t = w.1) && !G.adjBool w.1 t),
            (G.induced.induce {x | x.1 ∈ G.distinctVertices.filter fun t ↦
              !decide (t = w.1) && !G.adjBool w.1 t}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
        | @cons a c b hadj q ih =>
          intro hq ha hb
          have hc_ok := hq c (List.mem_cons_of_mem a q.start_mem_support)
          have hcF := (hmem_filt c).mpr hc_ok
          have hstep : (G.induced.induce {x | x.1 ∈ G.distinctVertices.filter fun t ↦
              !decide (t = w.1) && !G.adjBool w.1 t}).Adj ⟨a, ha⟩ ⟨c, hcF⟩ := hadj
          exact hstep.reachable.trans
            (ih (fun z hz ↦ hq z (List.mem_cons_of_mem a hz)) hcF hb)
      exact hbuild p hp huF hvF
    exact ⟨⟨⟨⟨fun h ↦ hu_ok.1 (Subtype.ext (of_decide_eq_true h)),
      fun h ↦ hv_ok.1 (Subtype.ext (of_decide_eq_true h))⟩,
      (hnot_adj u).mpr hu_ok.2⟩, (hnot_adj v).mpr hv_ok.2⟩,
      u.2, v.2, huF, hvF, hreach⟩

private theorem computableInPolyTime_hasNeighborAvoidingWalkBool :
    ComputableInPolyTime
      (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ hasNeighborAvoidingWalkBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encBool := by
  unfold hasNeighborAvoidingWalkBool
  set e := encPair (encPair (encPair encGraph encNat) encNat) encNat
  have hG : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.1) e encGraph :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hu : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.2) e encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.2) e encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.2) e encNat :=
    ComputableInPolyTime.snd _ _
  have hV : ComputableInPolyTime
      (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.1.distinctVertices) e (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hfilt : ComputableInPolyTime
      (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦
        p.1.1.1.distinctVertices.filter fun t ↦ !decide (t = p.2) && !p.1.1.1.adjBool p.2 t)
      e (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    have hG' := hG.comp (ComputableInPolyTime.fst e encNat)
    have hw' := hw.comp (ComputableInPolyTime.fst e encNat)
    have ht : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2)
        (encPair e encNat) encNat := ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' ht hw'))
      (ComputableInPolyTime.bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG' hw' ht))
  have hbfs := computableInPolyTime_bfsVerts_comp hG hfilt hu
  have hcont := ComputableInPolyTime.contains hbfs hv
  have hadj_wu := Graph.computableInPolyTime_adjBool_comp hG hw hu
  have hadj_wv := Graph.computableInPolyTime_adjBool_comp hG hw hv
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hu hw))
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hv hw)))
        (ComputableInPolyTime.bool_not.comp hadj_wu))
      (ComputableInPolyTime.bool_not.comp hadj_wv))
    hcont

private theorem computableInPolyTime_isATFreeBool :
    ComputableInPolyTime isATFreeBool encGraph encBool := by
  unfold isATFreeBool
  have hV0 := Graph.computableInPolyTime_distinctVertices
  have hV1 := hV0.comp (ComputableInPolyTime.fst encGraph encNat)
  have hV2 := hV1.comp (ComputableInPolyTime.fst (encPair encGraph encNat) encNat)
  refine ComputableInPolyTime.allWithInput hV0
    (ComputableInPolyTime.allWithInput hV1 (ComputableInPolyTime.allWithInput hV2 ?_))
  set e := encPair (encPair (encPair encGraph encNat) encNat) encNat
  have hG : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.1) e encGraph :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hx : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.2) e encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hy : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.2) e encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.2) e encNat :=
    ComputableInPolyTime.snd _ _
  have mk := fun (a b c : (((Graph × ℕ) × ℕ) × ℕ) → ℕ)
      (ha : ComputableInPolyTime a e encNat) (hb : ComputableInPolyTime b e encNat)
      (hc : ComputableInPolyTime c e encNat) ↦
    have h1 := ComputableInPolyTime.pair (enc := encPair encGraph encNat) hG ha
    have h2 := ComputableInPolyTime.pair (enc := encPair (encPair encGraph encNat) encNat) h1 hb
    have h3 := ComputableInPolyTime.pair
      (enc := encPair (encPair (encPair encGraph encNat) encNat) encNat) h2 hc
    have h4 := computableInPolyTime_hasNeighborAvoidingWalkBool.comp' h3
    h4
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (mk _ _ _ hx hy hz) (mk _ _ _ hy hz hx))
      (mk _ _ _ hz hx hy))

/-- **NP membership for AT-free graphs**. -/
theorem miniaturePainting_atFree_mem_NP :
    MiniaturePaintingLang (fun inst ↦ IsATFree inst.graph.induced) ∈
      Cslib.Complexity.NP encPaintingDecisionInstance := by
  refine miniaturePainting_mem_NP (fun inst ↦ isATFreeBool inst.graph)
    (computableInPolyTime_isATFreeBool.comp
      (encPaintingInstance_graph_polyTime ComputableInPolyTime.id')) ?_
  intro inst
  unfold isATFreeBool
  dsimp only
  simp only [isATFree_iff, isAsteroidalTriple_iff, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff]
  constructor
  · intro h x hx y hy z hz htrip
    simp only [Bool.and_eq_true] at htrip
    have h' := h ⟨x, inst.graph.mem_distinctVertices.mp hx⟩
      ⟨y, inst.graph.mem_distinctVertices.mp hy⟩ ⟨z, inst.graph.mem_distinctVertices.mp hz⟩
    exact h' ⟨(hasNeighborAvoidingWalkBool_eq_true_iff inst.graph
        ⟨x, inst.graph.mem_distinctVertices.mp hx⟩ ⟨y, inst.graph.mem_distinctVertices.mp hy⟩
        ⟨z, inst.graph.mem_distinctVertices.mp hz⟩).mp htrip.1.1,
      (hasNeighborAvoidingWalkBool_eq_true_iff inst.graph
        ⟨y, inst.graph.mem_distinctVertices.mp hy⟩ ⟨z, inst.graph.mem_distinctVertices.mp hz⟩
        ⟨x, inst.graph.mem_distinctVertices.mp hx⟩).mp htrip.1.2,
      (hasNeighborAvoidingWalkBool_eq_true_iff inst.graph
        ⟨z, inst.graph.mem_distinctVertices.mp hz⟩ ⟨x, inst.graph.mem_distinctVertices.mp hx⟩
        ⟨y, inst.graph.mem_distinctVertices.mp hy⟩).mp htrip.2⟩
  · intro h x y z htrip
    have h' := h x.1 (inst.graph.mem_distinctVertices.mpr x.2)
      y.1 (inst.graph.mem_distinctVertices.mpr y.2)
      z.1 (inst.graph.mem_distinctVertices.mpr z.2)
    apply h'
    simp only [Bool.and_eq_true]
    exact ⟨⟨(hasNeighborAvoidingWalkBool_eq_true_iff inst.graph x y z).mpr htrip.1,
      (hasNeighborAvoidingWalkBool_eq_true_iff inst.graph y z x).mpr htrip.2.1⟩,
      (hasNeighborAvoidingWalkBool_eq_true_iff inst.graph z x y).mpr htrip.2.2⟩

end ATFreeNP

end Papers.arxiv_2602_00690
