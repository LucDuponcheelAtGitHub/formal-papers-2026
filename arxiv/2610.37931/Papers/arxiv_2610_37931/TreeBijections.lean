module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, "Generalised hyperbolic
   polynomials: combinatorial interpretation and real-rootedness", arXiv:2610.37931,
   https://arxiv.org/abs/2610.37931. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37931.CombinatorialInterp
public import Papers.arxiv_2610_37931.ReducedHyperbolicPoly

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Tree Bijections and Combinatorial Interpretation of Reduced Polynomials

This module establishes the structural tree bijections from Section 2.1 of Bishal Deb,
*Generalised hyperbolic polynomials: combinatorial interpretation and real-rootedness*
(`arXiv:2610.37931v1`), together with the combinatorial formula for the reduced hyperbolic
polynomials from Corollary `\label{cor.reduced.combinter}` in Section 3:

* The root-removal and label-shift bijection
  $\mathcal{T}_{n + 1}^{\langle p - 1, 1 \rangle} \simeq \mathcal{T}_n^{\langle 1, p - 1 \rangle}$
  intertwining weights via $(x, y) \mapsto (y, x)$ (`GenHyperbolic.arityParityTreeTwoShiftEquiv`,
  `GenHyperbolic.weight_arityParityTreeTwoShiftEquiv`).
* The edge-contraction bijection $\mathcal{C}_{2n}^{\langle k, 1 \rangle} \simeq
  \mathcal{I}_n^{(k)}$ between even-full $(k, 1)$-arity-parity trees of size $2n$ and increasing
  bilabelled $k$-ary trees on $n$ vertices (`GenHyperbolic.evenFullTreeOneEquivBilabelledTree`,
  `GenHyperbolic.card_evenFullTree_one_eq_bilabelledTree`).
* The combinatorial weight formula and degree identity for $\widehat{X}_n^{\langle p, q \rangle}$
  (`GenHyperbolic.reducedHypPoly_eq_sum_weight`,
  `GenHyperbolic.totalDegree_reducedHypPoly_eq_sub_ceilDiv`).

## Main declarations

* `Papers.arxiv_2610_37931.GenHyperbolic.arityParityTreeTwoShiftEquiv`: bijection between
  `ArityParityTree (p - 1) 1 (n + 1)` and `ArityParityTree 1 (p - 1) n` for `1 ≤ n`.
* `Papers.arxiv_2610_37931.GenHyperbolic.weight_arityParityTreeTwoShiftEquiv`:
  weight-preservation under `Equiv.swap 0 1` for `arityParityTreeTwoShiftEquiv`.
* `Papers.arxiv_2610_37931.GenHyperbolic.evenFullTreeOneEquivBilabelledTree`: edge-contraction
  bijection between `EvenFullTree k 1 (2 * n)` and `BilabelledTree k n`.
* `Papers.arxiv_2610_37931.GenHyperbolic.card_evenFullTree_one_eq_bilabelledTree`: cardinality
  equality `Fintype.card (EvenFullTree k 1 (2 * n)) = Fintype.card (BilabelledTree k n)`.
* `Papers.arxiv_2610_37931.GenHyperbolic.eval_one_zero_genHypPoly_two_eq_card_bilabelledTree`:
  equality $X_{2n}^{\langle k + 1, 2 \rangle}(1, 0) = |\mathcal{I}_n^{(k)}|$ for `1 ≤ n`.
* `Papers.arxiv_2610_37931.GenHyperbolic.reducedHypPoly_eq_sum_weight`: combinatorial expansion
  of $\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$ in terms of
  $\mathcal{T}_n^{\langle p - 1, q - 1 \rangle}$ for $2 \le p$, $2 \le q$, and $1 \le n$.
* `Papers.arxiv_2610_37931.GenHyperbolic.totalDegree_reducedHypPoly_eq_sub_ceilDiv`: degree
  formula $\deg \widehat{X}_n^{\langle p, q \rangle} =
  n - \lceil (n - 1) / p \rceil - \lceil n / q \rceil$.

## Source correspondence

From `Gentrig_realrooted_v2.tex` (`arXiv:2610.37931v1`):
* Section 2.1, `\label{eq.p2q2id}`: `GenHyperbolic.arityParityTreeTwoShiftEquiv`,
  `GenHyperbolic.weight_arityParityTreeTwoShiftEquiv`.
* Section 2.1, final proposition (bijection $\mathcal{I}_n^{(k)} \simeq
  \mathcal{C}_{2n}^{\langle k, 1 \rangle}$): `GenHyperbolic.evenFullTreeOneEquivBilabelledTree`,
  `GenHyperbolic.card_evenFullTree_one_eq_bilabelledTree`,
  `GenHyperbolic.eval_one_zero_genHypPoly_two_eq_card_bilabelledTree`.
* Section 3, `\label{cor.reduced.combinter}` and `\label{eq.reduced.combinter}`:
  `GenHyperbolic.reducedHypPoly_eq_sum_weight`,
  `GenHyperbolic.totalDegree_reducedHypPoly_eq_sub_ceilDiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37931

namespace GenHyperbolic

private def finOneZero {k : ℕ} : Fin (if false then k else 1) :=
  ⟨0, Nat.zero_lt_one⟩

private lemma fin_one_eq_finOneZero {k : ℕ} (i : Fin (if false then k else 1)) :
    i = finOneZero :=
  Fin.ext (Nat.lt_one_iff.mp i.isLt)

private lemma finRange_if_false (k : ℕ) :
    List.finRange (if false then k else 1) = [finOneZero] := by
  ext i a
  rcases i with _ | i <;> rfl

/-! ### Label-shifting and parity-flipping maps on `ParitySlotTree` -/

namespace ParitySlotTree

private def mapFlip {k l : ℕ} (f : ℕ → ℕ) :
    {b : Bool} → ParitySlotTree k l b → ParitySlotTree l k (!b)
  | false, .node lbl mask child =>
    ParitySlotTree.mkSlots (f lbl) fun i ↦
      if h : mask i = true then some ((child i h).mapFlip f) else none
  | true, .node lbl mask child =>
    ParitySlotTree.mkSlots (f lbl) fun i ↦
      if h : mask i = true then some ((child i h).mapFlip f) else none

@[simp]
private lemma label_mapFlip {k l : ℕ} (f : ℕ → ℕ) {b : Bool} (t : ParitySlotTree k l b) :
    (t.mapFlip f).label = f t.label := by
  cases b <;> cases t <;> rfl

@[simp]
private lemma slot_mapFlip_false {k l : ℕ} (f : ℕ → ℕ) (t : ParitySlotTree k l false)
    (i : Fin l) :
    (t.mapFlip f).slot i = (t.slot i).map (mapFlip f) := by
  rcases t with ⟨lbl, mask, child⟩
  simp only [mapFlip, slot_mkSlots, slot_node]
  by_cases hm : mask i = true <;> simp [hm]

@[simp]
private lemma slot_mapFlip_true {k l : ℕ} (f : ℕ → ℕ) (t : ParitySlotTree k l true)
    (i : Fin k) :
    (t.mapFlip f).slot i = (t.slot i).map (mapFlip f) := by
  rcases t with ⟨lbl, mask, child⟩
  simp only [mapFlip, slot_mkSlots, slot_node]
  by_cases hm : mask i = true <;> simp [hm]

private lemma labelsList_mapFlip {k l : ℕ} (f : ℕ → ℕ) {b : Bool} (t : ParitySlotTree k l b) :
    (t.mapFlip f).labelsList = t.labelsList.map f := by
  induction t with
  | @node b' lbl mask child ih =>
    cases b' with
    | false =>
      simp only [mapFlip, labelsList_mkSlots, labelsList_node, List.map_cons, List.map_flatMap,
        List.cons.injEq, true_and]
      refine List.flatMap_congr fun i _ ↦ ?_
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceDIte, Option.elim_some]; exact ih i hm
      · simp [hm]
    | true =>
      simp only [mapFlip, labelsList_mkSlots, labelsList_node, List.map_cons, List.map_flatMap,
        List.cons.injEq, true_and]
      refine List.flatMap_congr fun i _ ↦ ?_
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceDIte, Option.elim_some]; exact ih i hm
      · simp [hm]

private lemma isIncreasing_mapFlip {k l : ℕ} {f : ℕ → ℕ} (hf : StrictMono f)
    {b : Bool} {t : ParitySlotTree k l b} (ht : t.IsIncreasing) :
    (t.mapFlip f).IsIncreasing := by
  induction t with
  | @node b' lbl mask child ih =>
    cases b' with
    | false =>
      rw [mapFlip, isIncreasing_mkSlots]
      intro i c hc
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceDIte, Option.some.injEq] at hc
        subst hc
        have hci := ht i hm
        exact ⟨by simpa using hf hci.1, ih i hm hci.2⟩
      · simp [hm] at hc
    | true =>
      rw [mapFlip, isIncreasing_mkSlots]
      intro i c hc
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceDIte, Option.some.injEq] at hc
        subst hc
        have hci := ht i hm
        exact ⟨by simpa using hf hci.1, ih i hm hci.2⟩
      · simp [hm] at hc

private lemma mapFlip_mapFlip_false {k l : ℕ} {f g : ℕ → ℕ}
    (hfg : ∀ x, g (f x) = x) (t : ParitySlotTree k l false) :
    (t.mapFlip f).mapFlip g = t := by
  match t with
  | .node lbl mask child =>
    refine ext (by simp [hfg]) fun i ↦ ?_
    rw [slot_mapFlip_true, slot_mapFlip_false, slot_node]
    by_cases hm : mask i = true
    · simp only [hm, ↓reduceDIte, Option.map_some]
      refine congrArg some ?_
      match hchild : child i hm with
      | .node clbl cmask cchild =>
        refine ext (by simp [hfg]) fun j ↦ ?_
        rw [slot_mapFlip_false, slot_mapFlip_true, slot_node]
        by_cases hmj : cmask j = true
        · simp only [hmj, ↓reduceDIte, Option.map_some]
          have hsz : (cchild j hmj).size <
              (ParitySlotTree.node lbl mask child).size := by
            have h1 := (ParitySlotTree.node lbl mask child).child_size_lt
              (i := i) (c := child i hm) (by simp [hm])
            have h2 := (child i hm).child_size_lt
              (i := j) (c := cchild j hmj) (by simp [hchild, hmj])
            omega
          exact congrArg some (mapFlip_mapFlip_false hfg (cchild j hmj))
        · simp [hmj]
    · simp [hm]
termination_by t.size

private lemma mapFlip_mapFlip_true {k l : ℕ} {f g : ℕ → ℕ}
    (hfg : ∀ x, g (f x) = x) (t : ParitySlotTree k l true) :
    (t.mapFlip f).mapFlip g = t := by
  match t with
  | .node lbl mask child =>
    refine ext (by simp [hfg]) fun i ↦ ?_
    rw [slot_mapFlip_false, slot_mapFlip_true, slot_node]
    by_cases hm : mask i = true
    · simp only [hm, ↓reduceDIte, Option.map_some]
      refine congrArg some ?_
      match hchild : child i hm with
      | .node clbl cmask cchild =>
        refine ext (by simp [hfg]) fun j ↦ ?_
        rw [slot_mapFlip_true, slot_mapFlip_false, slot_node]
        by_cases hmj : cmask j = true
        · simp only [hmj, ↓reduceDIte, Option.map_some]
          have hsz : (cchild j hmj).size <
              (ParitySlotTree.node lbl mask child).size := by
            have h1 := (ParitySlotTree.node lbl mask child).child_size_lt
              (i := i) (c := child i hm) (by simp [hm])
            have h2 := (child i hm).child_size_lt
              (i := j) (c := cchild j hmj) (by simp [hchild, hmj])
            omega
          exact congrArg some (mapFlip_mapFlip_true hfg (cchild j hmj))
        · simp [hmj]
    · simp [hm]
termination_by t.size

private lemma emptyOddSlots_mapFlip {k l : ℕ} (f : ℕ → ℕ) {b : Bool} (t : ParitySlotTree k l b) :
    (t.mapFlip f).emptyOddSlots = t.emptyEvenSlots := by
  induction t with
  | @node b' lbl mask child ih =>
    cases b' with
    | false =>
      simp only [mapFlip, emptyOddSlots_mkSlots, Bool.not_false, ↓reduceIte, emptyEvenSlots_node,
        Bool.false_eq_true]
      congr 1
      · congr 1; ext i
        by_cases hm : mask i = true <;> simp [hm]
      · congr 1; ext i
        by_cases hm : mask i = true <;> simp [hm, ih]
    | true =>
      simp only [mapFlip, emptyOddSlots_mkSlots, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        zero_add, emptyEvenSlots_node]
      congr 1; ext i
      by_cases hm : mask i = true <;> simp [hm, ih]

private lemma emptyEvenSlots_mapFlip {k l : ℕ} (f : ℕ → ℕ) {b : Bool} (t : ParitySlotTree k l b) :
    (t.mapFlip f).emptyEvenSlots = t.emptyOddSlots := by
  induction t with
  | @node b' lbl mask child ih =>
    cases b' with
    | false =>
      simp only [mapFlip, emptyEvenSlots_mkSlots, Bool.not_false, ↓reduceIte,
        emptyOddSlots_node, Bool.false_eq_true, Nat.zero_add]
      congr 1; ext i
      by_cases hm : mask i = true <;> simp [hm, ih]
    | true =>
      simp only [mapFlip, emptyEvenSlots_mkSlots, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        emptyOddSlots_node]
      congr 1
      · congr 1; ext i
        by_cases hm : mask i = true <;> simp [hm]
      · congr 1; ext i
        by_cases hm : mask i = true <;> simp [hm, ih]

mutual
private lemma mapFlip_sub_one_add_one_false {k l : ℕ} (t : ParitySlotTree k l false)
    (hge : ∀ v ∈ t.labelsList, 2 ≤ v) :
    (t.mapFlip (· - 1)).mapFlip (· + 1) = t := by
  match t with
  | .node lbl mask child =>
    have hlbl : 2 ≤ lbl := hge lbl (label_mem_labelsList _)
    refine ext (Nat.sub_add_cancel (by omega : 1 ≤ lbl)) fun i ↦ ?_
    rw [slot_mapFlip_true, slot_mapFlip_false, slot_node]
    by_cases hm : mask i = true
    · simp only [hm, ↓reduceDIte, Option.map_some]
      have hcw : ∀ v ∈ (child i hm).labelsList, 2 ≤ v := fun v hv ↦
        hge v (mem_labelsList_iff.mpr (Or.inr ⟨i, child i hm, by simp [hm], hv⟩))
      have hsz := (ParitySlotTree.node lbl mask child).child_size_lt
        (i := i) (c := child i hm) (by simp [hm])
      exact congrArg some (mapFlip_sub_one_add_one_true (child i hm) hcw)
    · simp [hm]
termination_by t.size

private lemma mapFlip_sub_one_add_one_true {k l : ℕ} (t : ParitySlotTree k l true)
    (hge : ∀ v ∈ t.labelsList, 2 ≤ v) :
    (t.mapFlip (· - 1)).mapFlip (· + 1) = t := by
  match t with
  | .node lbl mask child =>
    have hlbl : 2 ≤ lbl := hge lbl (label_mem_labelsList _)
    refine ext (Nat.sub_add_cancel (by omega : 1 ≤ lbl)) fun i ↦ ?_
    rw [slot_mapFlip_false, slot_mapFlip_true, slot_node]
    by_cases hm : mask i = true
    · simp only [hm, ↓reduceDIte, Option.map_some]
      have hcw : ∀ v ∈ (child i hm).labelsList, 2 ≤ v := fun v hv ↦
        hge v (mem_labelsList_iff.mpr (Or.inr ⟨i, child i hm, by simp [hm], hv⟩))
      have hsz := (ParitySlotTree.node lbl mask child).child_size_lt
        (i := i) (c := child i hm) (by simp [hm])
      exact congrArg some (mapFlip_sub_one_add_one_false (child i hm) hcw)
    · simp [hm]
termination_by t.size
end

end ParitySlotTree

/-! ### Root-removal and label-shift bijection for `q = 2` vs `p = 2` -/

private lemma list_range_map_sub (s n : ℕ) (hs : 1 ≤ s) :
    (List.range' s n).map (· - 1) = List.range' (s - 1) n := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range']
  omega

private lemma list_range_map_add (s n : ℕ) :
    (List.range' s n).map (· + 1) = List.range' (s + 1) n := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range']
  omega

private lemma isIncreasing_pred_of_mem_ge_two {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b)
    (ht : t.IsIncreasing) (hge : ∀ v ∈ t.labelsList, 2 ≤ v) :
    (t.mapFlip (· - 1)).IsIncreasing := by
  induction t with
  | @node b' lbl mask child ih =>
    have hlbl : 2 ≤ lbl := hge lbl (ParitySlotTree.label_mem_labelsList _)
    cases b' with
    | false =>
      rw [ParitySlotTree.mapFlip, ParitySlotTree.isIncreasing_mkSlots]
      intro i c hc
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceDIte, Option.some.injEq] at hc
        subst hc
        have hci := ht i hm
        have hcge : ∀ v ∈ (child i hm).labelsList, 2 ≤ v := fun v hv ↦
          hge v (ParitySlotTree.mem_labelsList_iff.mpr
            (Or.inr ⟨i, child i hm, by simp [hm], hv⟩))
        have hclbl : 2 ≤ (child i hm).label := hcge _ (ParitySlotTree.label_mem_labelsList _)
        have hlt : lbl - 1 < (child i hm).label - 1 := by have := hci.1; omega
        exact ⟨by simpa using hlt, ih i hm hci.2 hcge⟩
      · simp [hm] at hc
    | true =>
      rw [ParitySlotTree.mapFlip, ParitySlotTree.isIncreasing_mkSlots]
      intro i c hc
      by_cases hm : mask i = true
      · simp only [hm, ↓reduceDIte, Option.some.injEq] at hc
        subst hc
        have hci := ht i hm
        have hcge : ∀ v ∈ (child i hm).labelsList, 2 ≤ v := fun v hv ↦
          hge v (ParitySlotTree.mem_labelsList_iff.mpr
            (Or.inr ⟨i, child i hm, by simp [hm], hv⟩))
        have hclbl : 2 ≤ (child i hm).label := hcge _ (ParitySlotTree.label_mem_labelsList _)
        have hlt : lbl - 1 < (child i hm).label - 1 := by have := hci.1; omega
        exact ⟨by simpa using hlt, ih i hm hci.2 hcge⟩
      · simp [hm] at hc

private def twoShiftRootChild {p n : ℕ} (hn : 1 ≤ n)
    (T : ArityParityTree (p - 1) 1 (n + 1)) :
    { c : ParitySlotTree (p - 1) 1 true // T.1.slot finOneZero = some c } :=
  match hs : T.1.slot finOneZero with
  | some c => ⟨c, rfl⟩
  | none =>
    False.elim (by
      have hlen : T.1.size = n + 1 := T.size_eq
      rcases T with ⟨⟨lbl, mask, child⟩, _, _⟩
      have hm0 : mask finOneZero = false := by
        cases h0 : mask finOneZero
        · rfl
        · simp [ParitySlotTree.slot_node, h0] at hs
      have hsz1 : (ParitySlotTree.node lbl mask child).size = 1 := by
        rw [ParitySlotTree.size_node]
        have hsum0 : (∑ i : Fin (if false then p - 1 else 1),
            if h : mask i = true then (child i h).size else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [fin_one_eq_finOneZero i]
          simp [hm0]
        omega
      dsimp only at hlen
      omega)

private lemma twoShift_labelsList {p n : ℕ} (hn : 1 ≤ n)
    (T : ArityParityTree (p - 1) 1 (n + 1)) :
    T.1.labelsList = 1 :: (twoShiftRootChild hn T).1.labelsList := by
  have hc := (twoShiftRootChild hn T).2
  have h1 : T.1.labelsList = T.1.label ::
      (List.finRange (if false then p - 1 else 1)).flatMap fun i ↦
        (T.1.slot i).elim [] ParitySlotTree.labelsList := by
    conv_lhs => rw [← T.1.mkSlots_label_slot, ParitySlotTree.labelsList_mkSlots]
  rw [h1, T.label_eq_one, finRange_if_false]
  simp [hc]

private def twoShiftTo {p n : ℕ} (hn : 1 ≤ n)
    (T : ArityParityTree (p - 1) 1 (n + 1)) : ArityParityTree 1 (p - 1) n :=
  let c := (twoShiftRootChild hn T).1
  have hc : T.1.slot finOneZero = some c := (twoShiftRootChild hn T).2
  have hlabels_root : T.1.labelsList = 1 :: c.labelsList := twoShift_labelsList hn T
  have hc_perm : c.labelsList.Perm (List.range' 2 n) := by
    have hp := T.2.2
    rw [hlabels_root, show List.range' 1 (n + 1) = 1 :: List.range' 2 n by rfl] at hp
    exact hp.cons_inv
  have hc_ge : ∀ v ∈ c.labelsList, 2 ≤ v := fun v hv ↦ by
    rcases List.mem_range'.mp (hc_perm.mem_iff.mp hv) with ⟨j, _, rfl⟩; omega
  have hc_inc : c.IsIncreasing := by
    have ht := T.2.1
    rw [← T.1.mkSlots_label_slot, ParitySlotTree.isIncreasing_mkSlots] at ht
    exact (ht finOneZero c hc).2
  let t' : ParitySlotTree 1 (p - 1) false := c.mapFlip (· - 1)
  have ht'_inc : t'.IsIncreasing := isIncreasing_pred_of_mem_ge_two c hc_inc hc_ge
  have ht'_perm : t'.labelsList.Perm (List.range' 1 n) := by
    rw [ParitySlotTree.labelsList_mapFlip]
    calc
      (c.labelsList.map (· - 1)).Perm ((List.range' 2 n).map (· - 1)) := hc_perm.map _
      _ = List.range' 1 n := list_range_map_sub 2 n (by decide)
  ⟨t', ht'_inc, ht'_perm⟩

private def twoShiftInv {p n : ℕ} (T' : ArityParityTree 1 (p - 1) n) :
    ArityParityTree (p - 1) 1 (n + 1) :=
  let c' : ParitySlotTree (p - 1) 1 true := T'.1.mapFlip (· + 1)
  have hc'_inc : c'.IsIncreasing :=
    ParitySlotTree.isIncreasing_mapFlip (fun _ _ h ↦ by omega) T'.2.1
  have hc'_perm : c'.labelsList.Perm (List.range' 2 n) := by
    rw [ParitySlotTree.labelsList_mapFlip]
    calc
      (T'.1.labelsList.map (· + 1)).Perm ((List.range' 1 n).map (· + 1)) := T'.2.2.map _
      _ = List.range' 2 n := list_range_map_add 1 n
  have hc'_lbl : c'.label = 2 := by simp [c', T'.label_eq_one]
  let t : ParitySlotTree (p - 1) 1 false := ParitySlotTree.mkSlots 1 fun _ ↦ some c'
  have ht_inc : t.IsIncreasing := by
    rw [ParitySlotTree.isIncreasing_mkSlots]
    intro _ c hc
    simp only [Option.some.injEq] at hc
    subst hc
    exact ⟨by omega, hc'_inc⟩
  have ht_perm : t.labelsList.Perm (List.range' 1 (n + 1)) := by
    rw [ParitySlotTree.labelsList_mkSlots, finRange_if_false]
    simp only [List.flatMap_cons, List.flatMap_nil, Option.elim_some, List.append_nil]
    change (1 :: c'.labelsList).Perm (1 :: List.range' 2 n)
    exact hc'_perm.cons 1
  ⟨t, ht_inc, ht_perm⟩

private lemma twoShiftTo_val {p n : ℕ} (hn : 1 ≤ n)
    (T : ArityParityTree (p - 1) 1 (n + 1)) :
    (twoShiftTo hn T).1 = (twoShiftRootChild hn T).1.mapFlip (· - 1) := rfl

private lemma twoShiftInv_labels_slots {p n : ℕ} (T' : ArityParityTree 1 (p - 1) n) :
    (twoShiftInv T').1.label = 1 ∧
      (twoShiftInv T').1.slot finOneZero = some (T'.1.mapFlip (· + 1)) := by
  simp [twoShiftInv]

/-- Root-removal and label-shift bijection
$\mathcal{T}_{n + 1}^{\langle p - 1, 1 \rangle} \simeq \mathcal{T}_n^{\langle 1, p - 1 \rangle}$
for `1 ≤ n`. -/
def arityParityTreeTwoShiftEquiv (p n : ℕ) (hn : 1 ≤ n) :
    ArityParityTree (p - 1) 1 (n + 1) ≃ ArityParityTree 1 (p - 1) n where
  toFun T := twoShiftTo hn T
  invFun T' := twoShiftInv T'
  left_inv T := by
    ext1
    let c := (twoShiftRootChild hn T).1
    have hc : T.1.slot finOneZero = some c := (twoShiftRootChild hn T).2
    have hlabels_root : T.1.labelsList = 1 :: c.labelsList := twoShift_labelsList hn T
    have hc_perm : c.labelsList.Perm (List.range' 2 n) := by
      have hp := T.2.2
      rw [hlabels_root, show List.range' 1 (n + 1) = 1 :: List.range' 2 n by rfl] at hp
      exact hp.cons_inv
    have hc_ge : ∀ v ∈ c.labelsList, 2 ≤ v := fun v hv ↦ by
      rcases List.mem_range'.mp (hc_perm.mem_iff.mp hv) with ⟨j, _, rfl⟩; omega
    refine ParitySlotTree.ext ?_ fun i ↦ ?_
    · rw [(twoShiftInv_labels_slots (twoShiftTo hn T)).1, T.label_eq_one]
    · rw [fin_one_eq_finOneZero i, hc, (twoShiftInv_labels_slots (twoShiftTo hn T)).2,
        twoShiftTo_val, Option.some.injEq]
      exact ParitySlotTree.mapFlip_sub_one_add_one_true c hc_ge
  right_inv T' := by
    ext1
    change (twoShiftTo hn (twoShiftInv T')).1 = T'.1
    rw [twoShiftTo_val]
    have hslot0 := (twoShiftInv_labels_slots T').2
    have h2 := (twoShiftRootChild hn (twoShiftInv T')).2
    have hce : (twoShiftRootChild hn (twoShiftInv T')).1 = T'.1.mapFlip (· + 1) :=
      Option.some.inj (h2.symm.trans hslot0)
    rw [hce]
    exact ParitySlotTree.mapFlip_mapFlip_false (fun x ↦ by omega) T'.1

private lemma arityParityTreeTwoShiftEquiv_apply {p n : ℕ} (hn : 1 ≤ n)
    (T : ArityParityTree (p - 1) 1 (n + 1)) :
    (arityParityTreeTwoShiftEquiv p n hn T).1 =
      (twoShiftRootChild hn T).1.mapFlip (· - 1) := rfl

private lemma emptyOddSlots_of_slot_one {p : ℕ} (t : ParitySlotTree (p - 1) 1 false)
    {c : ParitySlotTree (p - 1) 1 true} (hc : t.slot finOneZero = some c) :
    t.emptyOddSlots = c.emptyOddSlots := by
  have h1 : t.emptyOddSlots = (ParitySlotTree.mkSlots t.label t.slot).emptyOddSlots := by
    rw [t.mkSlots_label_slot]
  rw [h1, ParitySlotTree.emptyOddSlots_mkSlots]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  refine (Finset.sum_eq_single finOneZero (fun i _ hi ↦ False.elim (hi (fin_one_eq_finOneZero i)))
    fun hmem ↦ False.elim (hmem (Finset.mem_univ finOneZero))).trans ?_
  rw [hc]; rfl

private lemma emptyEvenSlots_of_slot_one {p : ℕ} (t : ParitySlotTree (p - 1) 1 false)
    {c : ParitySlotTree (p - 1) 1 true} (hc : t.slot finOneZero = some c) :
    t.emptyEvenSlots = c.emptyEvenSlots := by
  have h1 : t.emptyEvenSlots = (ParitySlotTree.mkSlots t.label t.slot).emptyEvenSlots := by
    rw [t.mkSlots_label_slot]
  rw [h1, ParitySlotTree.emptyEvenSlots_mkSlots]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsum1 : (∑ i : Fin (if false = true then p - 1 else 1),
      if (t.slot i).isSome = true then 0 else 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [fin_one_eq_finOneZero i, hc]; rfl
  have hsum2 : (∑ i : Fin (if false = true then p - 1 else 1),
      (t.slot i).elim 0 ParitySlotTree.emptyEvenSlots) = c.emptyEvenSlots := by
    refine (Finset.sum_eq_single finOneZero
      (fun i _ hi ↦ False.elim (hi (fin_one_eq_finOneZero i)))
      fun hmem ↦ False.elim (hmem (Finset.mem_univ finOneZero))).trans ?_
    rw [hc]; rfl
  rw [hsum1, hsum2, zero_add]

/-- The bijection `arityParityTreeTwoShiftEquiv` intertwines tree weights via the variable swap
`Equiv.swap 0 1`. -/
theorem weight_arityParityTreeTwoShiftEquiv {p n : ℕ} (hn : 1 ≤ n) (R : Type*) [CommSemiring R]
    (T : ArityParityTree (p - 1) 1 (n + 1)) :
    T.weight R =
      MvPolynomial.rename (Equiv.swap 0 1) ((arityParityTreeTwoShiftEquiv p n hn T).weight R) := by
  let c := (twoShiftRootChild hn T).1
  have hc : T.1.slot finOneZero = some c := (twoShiftRootChild hn T).2
  have hodd := emptyOddSlots_of_slot_one T.1 hc
  have heven := emptyEvenSlots_of_slot_one T.1 hc
  have hodd' : (arityParityTreeTwoShiftEquiv p n hn T).1.emptyOddSlots = c.emptyEvenSlots := by
    rw [arityParityTreeTwoShiftEquiv_apply]
    exact ParitySlotTree.emptyOddSlots_mapFlip (· - 1) c
  have heven' : (arityParityTreeTwoShiftEquiv p n hn T).1.emptyEvenSlots = c.emptyOddSlots := by
    rw [arityParityTreeTwoShiftEquiv_apply]
    exact ParitySlotTree.emptyEvenSlots_mapFlip (· - 1) c
  rw [ArityParityTree.weight_apply, ArityParityTree.weight_apply, hodd, heven, hodd', heven',
    map_mul, map_pow, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

/-! ### Edge-contraction bijection $\mathcal{C}_{2n}^{\langle k, 1 \rangle} \simeq
\mathcal{I}_n^{(k)}$ -/

private def contractEvenFull {k : ℕ} :
    (t : ParitySlotTree k 1 false) → t.IsEvenFull → BilabelledSlotTree k
  | .node lbl mask child, ht =>
    let hm0 : mask finOneZero = true :=
      (ParitySlotTree.isEvenFull_node lbl mask child).mp ht |>.1 rfl finOneZero
    match hchild : child finOneZero hm0 with
    | .node clbl cmask cchild =>
      BilabelledSlotTree.mkSlots {lbl, clbl} fun i ↦
        if hmi : cmask i = true then
          have hsub_full : (cchild i hmi).IsEvenFull := by
            have hrec := ((ParitySlotTree.isEvenFull_node lbl mask child).mp ht).2 finOneZero hm0
            rw [hchild, ParitySlotTree.isEvenFull_node] at hrec
            exact hrec.2 i hmi
          have hsz : (cchild i hmi).size < (ParitySlotTree.node lbl mask child).size := by
            have h1 := (ParitySlotTree.node lbl mask child).child_size_lt
              (i := finOneZero) (c := child finOneZero hm0) (by simp [hm0])
            have h2 := (child finOneZero hm0).child_size_lt
              (i := i) (c := cchild i hmi) (by simp [hchild, hmi])
            omega
          some (contractEvenFull (cchild i hmi) hsub_full)
        else none
termination_by t => t.size

private def expandBilabelled {k : ℕ} : BilabelledSlotTree k → ParitySlotTree k 1 false
  | .node lbls mask child =>
    let sorted := lbls.sort (· ≤ ·)
    let rootLbl := sorted.headD 0
    let childLbl := sorted.tail.headD 0
    let oddNode : ParitySlotTree k 1 true :=
      ParitySlotTree.mkSlots childLbl fun i ↦
        if hmi : mask i = true then some (expandBilabelled (child i hmi)) else none
    ParitySlotTree.mkSlots rootLbl fun _ ↦ some oddNode

private lemma expandBilabelled_node {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    expandBilabelled (.node lbls mask child) =
      ParitySlotTree.mkSlots (b := false) ((lbls.sort (· ≤ ·)).headD 0) fun _ ↦
        some (ParitySlotTree.mkSlots (b := true) ((lbls.sort (· ≤ ·)).tail.headD 0) fun i ↦
          if hmi : mask i = true then some (expandBilabelled (child i hmi)) else none) := rfl

private lemma expandBilabelled_isEvenFull {k : ℕ} (t : BilabelledSlotTree k) :
    (expandBilabelled t).IsEvenFull := by
  induction t with
  | node lbls mask child ih =>
    rw [expandBilabelled_node, ParitySlotTree.isEvenFull_mkSlots]
    refine ⟨fun _ _ ↦ rfl, fun i c hc ↦ ?_⟩
    simp only [Option.some.injEq] at hc
    subst hc
    rw [ParitySlotTree.isEvenFull_mkSlots]
    refine ⟨fun h ↦ Bool.noConfusion h, fun j cj hcj ↦ ?_⟩
    change (if hmi : mask j = true then some (expandBilabelled (child j hmi)) else none) =
      some cj at hcj
    by_cases hmj : mask j = true
    · simp only [hmj, ↓reduceDIte, Option.some.injEq] at hcj
      subst hcj
      exact ih j hmj
    · simp [hmj] at hcj

private lemma pair_sort_of_lt {a b : ℕ} (hab : a < b) :
    ({a, b} : Finset ℕ).sort (· ≤ ·) = [a, b] := by
  have hnd : ([a, b] : List ℕ).Nodup := by simp [Nat.ne_of_lt hab]
  have hp : (({a, b} : Finset ℕ).sort (· ≤ ·)).Perm [a, b] :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr (by simp)
  have hlen : (({a, b} : Finset ℕ).sort (· ≤ ·)).length = 2 := by
    rw [hp.length_eq]; rfl
  have hs : (({a, b} : Finset ℕ).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  rcases h : ({a, b} : Finset ℕ).sort (· ≤ ·) with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;>
    simp [h] at hlen
  rw [h] at hp hs
  have hx : x = a ∨ x = b := by
    have hmem := hp.mem_iff.mp (List.mem_cons_self)
    simpa using hmem
  have hy : y = a ∨ y = b := by
    have hmem := hp.mem_iff.mp (List.mem_cons_of_mem x (List.mem_singleton_self y))
    simpa using hmem
  have hxy : x ≤ y := (List.pairwise_cons.mp hs).1 y (List.mem_singleton_self y)
  have hne : x ≠ y := by
    have hnd' := hp.nodup_iff.mpr hnd
    intro heq; subst heq
    exact (List.nodup_cons.mp hnd').1 (List.mem_singleton_self x)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · omega
  · exact absurd rfl hne

private lemma bilabelled_pair_of_card_two {lbls : Finset ℕ} (hcard : lbls.card = 2) :
    ∃ a b : ℕ, a < b ∧ lbls.sort (· ≤ ·) = [a, b] := by
  have hlen : (lbls.sort (· ≤ ·)).length = 2 := by rw [Finset.length_sort, hcard]
  rcases hs : lbls.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;>
    simp [hs] at hlen
  have hnd : ([a, b] : List ℕ).Nodup := hs ▸ Finset.sort_nodup _ _
  have hsorted : ([a, b] : List ℕ).Pairwise (· ≤ ·) := hs ▸ Finset.pairwise_sort _ _
  have hne : a ≠ b := fun heq ↦ by
    subst heq; exact (List.nodup_cons.mp hnd).1 (List.mem_singleton_self a)
  have hle : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (List.mem_singleton_self b)
  exact ⟨a, b, lt_of_le_of_ne hle hne, rfl⟩

private lemma expandBilabelled_labelsList_perm {k : ℕ} {t : BilabelledSlotTree k}
    (ht : t.IsBilabelledIncreasing) :
    (expandBilabelled t).labelsList.Perm t.labelsList := by
  induction t with
  | node lbls mask child ih =>
    rcases ht with ⟨hcard, hrec⟩
    obtain ⟨a, b, _, hsort⟩ := bilabelled_pair_of_card_two hcard
    rw [expandBilabelled_node, ParitySlotTree.labelsList_mkSlots,
      BilabelledSlotTree.labelsList_node]
    simp only [hsort, List.headD_cons, List.tail_cons, finRange_if_false, List.flatMap_cons,
      List.flatMap_nil, Option.elim_some, List.append_nil, ParitySlotTree.labelsList_mkSlots,
      List.cons_append, List.nil_append]
    refine List.Perm.cons a (List.Perm.cons b ?_)
    have hfl : ((List.finRange k).flatMap fun i ↦
        (if hmi : mask i = true then some (expandBilabelled (child i hmi)) else none).elim
          [] ParitySlotTree.labelsList).Perm
        ((List.finRange k).flatMap fun i ↦
          if hmi : mask i = true then (child i hmi).labelsList else []) := by
      induction List.finRange k with
      | nil => simp
      | cons i is ih_l =>
        simp only [List.flatMap_cons]
        refine List.Perm.append ?_ ih_l
        by_cases hmi : mask i = true
        · simp only [hmi, ↓reduceDIte, Option.elim_some]
          exact ih i hmi (hrec i hmi).2
        · simp [hmi]
    exact hfl

private lemma mem_labelsList_of_expandBilabelled_mem {k : ℕ} {t : BilabelledSlotTree k}
    (ht : t.IsBilabelledIncreasing) :
    (expandBilabelled t).IsIncreasing := by
  induction t with
  | node lbls mask child ih =>
    rcases ht with ⟨hcard, hrec⟩
    obtain ⟨a, b, hab, hsort⟩ := bilabelled_pair_of_card_two hcard
    rw [expandBilabelled_node, ParitySlotTree.isIncreasing_mkSlots]
    intro _ c hc
    simp only [hsort, List.headD_cons, List.tail_cons, Option.some.injEq] at hc
    subst hc
    refine ⟨?_, ?_⟩
    · simp only [ParitySlotTree.label_mkSlots, hsort, List.headD_cons]; exact hab
    · rw [ParitySlotTree.isIncreasing_mkSlots]
      intro j cj hcj
      change (if hmi : mask j = true then some (expandBilabelled (child j hmi)) else none) =
        some cj at hcj
      by_cases hmj : mask j = true
      · simp only [hmj, ↓reduceDIte, Option.some.injEq] at hcj
        subst hcj
        have hj := hrec j hmj
        have hccard : (child j hmj).labels.card = 2 := by
          have hj2 := hj.2
          cases hch : child j hmj with
          | node cl cm cc =>
            rw [hch, BilabelledSlotTree.isBilabelledIncreasing_node] at hj2
            exact hj2.1
        obtain ⟨c₁, c₂, _, hcsort⟩ := bilabelled_pair_of_card_two hccard
        have hbmem : b ∈ lbls := by
          rw [← Finset.mem_sort (· ≤ ·), hsort]; simp
        have hc₁mem : c₁ ∈ (child j hmj).labels := by
          rw [← Finset.mem_sort (· ≤ ·), hcsort]; simp
        have hblt : b < c₁ := hj.1 b hbmem c₁ hc₁mem
        have hclbl : (expandBilabelled (child j hmj)).label = c₁ := by
          rcases hch : child j hmj with ⟨cl, _, _⟩
          rw [hch] at hcsort
          rw [expandBilabelled_node, ParitySlotTree.label_mkSlots]
          exact congrArg (fun xs ↦ xs.headD 0) hcsort
        exact ⟨by simpa [hclbl] using hblt, ih j hmj hj.2⟩
      · simp [hmj] at hcj

private lemma contractEvenFull_eq {k : ℕ} (lbl : ℕ) (mask : Fin (if false then k else 1) → Bool)
    (child : (i : Fin (if false then k else 1)) → mask i = true → ParitySlotTree k 1 (!false))
    (hfull : (ParitySlotTree.node lbl mask child).IsEvenFull)
    {hm0 : mask finOneZero = true} {clbl : ℕ}
    {cmask : Fin (if (!false) then k else 1) → Bool}
    {cchild : (i : Fin (if (!false) then k else 1)) → cmask i = true →
      ParitySlotTree k 1 (!(!false))}
    (hchild : child finOneZero hm0 = ParitySlotTree.node clbl cmask cchild) :
    contractEvenFull (ParitySlotTree.node lbl mask child) hfull =
      BilabelledSlotTree.mkSlots {lbl, clbl} fun i ↦
        if hmi : cmask i = true then
          some (contractEvenFull (cchild i hmi)
            (((ParitySlotTree.isEvenFull_node clbl cmask cchild).mp
              (hchild ▸ ((ParitySlotTree.isEvenFull_node lbl mask child).mp hfull).2
                finOneZero hm0)).2 i hmi))
        else none := by
  rw [contractEvenFull]
  split
  rename_i clbl' cmask' cchild' hc'
  have heq_node : ParitySlotTree.node clbl' cmask' cchild' =
      ParitySlotTree.node clbl cmask cchild := by
    rw [← hc', ← hchild]
  cases heq_node
  rfl

private lemma contractEvenFull_spec {k : ℕ} (t : ParitySlotTree k 1 false)
    (hfull : t.IsEvenFull) (hinc : t.IsIncreasing) (hnd : t.labelsList.Nodup) :
    (contractEvenFull t hfull).IsBilabelledIncreasing ∧
      (contractEvenFull t hfull).labelsList.Perm t.labelsList := by
  match t with
  | .node lbl mask child =>
    have hm0 : mask finOneZero = true :=
      (ParitySlotTree.isEvenFull_node lbl mask child).mp hfull |>.1 rfl finOneZero
    have hrec_root : (child finOneZero hm0).IsEvenFull :=
      ((ParitySlotTree.isEvenFull_node lbl mask child).mp hfull).2 finOneZero hm0
    have hinc_root := hinc finOneZero hm0
    match hchild : child finOneZero hm0 with
    | .node clbl cmask cchild =>
      rw [hchild] at hrec_root hinc_root
      have hlt_root : lbl < clbl := by simpa using hinc_root.1
      have hcard : ({lbl, clbl} : Finset ℕ).card = 2 :=
        Finset.card_pair (Nat.ne_of_lt hlt_root)
      have hcnd : (ParitySlotTree.node clbl cmask cchild).labelsList.Nodup := by
        have hlist : (ParitySlotTree.node lbl mask child).labelsList =
            lbl :: (ParitySlotTree.node clbl cmask cchild).labelsList := by
          rw [ParitySlotTree.labelsList_node, finRange_if_false]
          simp [hm0, hchild]
        rw [hlist, List.nodup_cons] at hnd
        exact hnd.2
      have hih : ∀ (i : Fin k) (hmi : cmask i = true),
          let hsf : (cchild i hmi).IsEvenFull :=
            ((ParitySlotTree.isEvenFull_node clbl cmask cchild).mp hrec_root).2 i hmi
          (contractEvenFull (cchild i hmi) hsf).IsBilabelledIncreasing ∧
            (contractEvenFull (cchild i hmi) hsf).labelsList.Perm (cchild i hmi).labelsList := by
        intro i hmi
        have hsz : (cchild i hmi).size < (ParitySlotTree.node lbl mask child).size := by
          have h1 := (ParitySlotTree.node lbl mask child).child_size_lt
            (i := finOneZero) (c := child finOneZero hm0) (by simp [hm0])
          have h2 := (child finOneZero hm0).child_size_lt
            (i := i) (c := cchild i hmi) (by simp [hchild, hmi])
          omega
        have hcnd_i : (cchild i hmi).labelsList.Nodup := by
          rw [ParitySlotTree.labelsList_node, List.nodup_cons] at hcnd
          simpa [hmi] using (List.nodup_flatMap.mp hcnd.2).1 i (List.mem_finRange i)
        exact contractEvenFull_spec (cchild i hmi) _ (hinc_root.2 i hmi).2 hcnd_i
      have hcon := contractEvenFull_eq lbl mask child hfull hchild
      constructor
      · rw [hcon, BilabelledSlotTree.isBilabelledIncreasing_mkSlots]
        refine ⟨hcard, fun i ci hci ↦ ?_⟩
        by_cases hmi : cmask i = true
        · simp only [hmi, ↓reduceDIte, Option.some.injEq] at hci
          subst hci
          have hsub_perm := (hih i hmi).2
          have hsub_inc := (hih i hmi).1
          refine ⟨fun y hy x hx ↦ ?_, hsub_inc⟩
          have hx_list : x ∈ (cchild i hmi).labelsList :=
            hsub_perm.mem_iff.mp (BilabelledSlotTree.mem_labelsList_iff.mpr (Or.inl hx))
          have hclbl_lt_x : clbl < x :=
            ParitySlotTree.label_lt_of_isIncreasing_of_mem_child (k := k) (l := 1)
              (b := true) (t := ParitySlotTree.node clbl cmask cchild) hinc_root.2
              (i := i) (c := cchild i hmi) (by simp [hmi]) hx_list
          rcases Finset.mem_insert.mp hy with rfl | hy2
          · exact lt_trans hlt_root hclbl_lt_x
          · rw [Finset.mem_singleton.mp hy2]
            exact hclbl_lt_x
        · simp [hmi] at hci
      · rw [hcon, BilabelledSlotTree.labelsList_mkSlots]
        have hsort : ({lbl, clbl} : Finset ℕ).sort (· ≤ ·) = [lbl, clbl] :=
          pair_sort_of_lt hlt_root
        have hlist : (ParitySlotTree.node lbl mask child).labelsList =
            lbl :: clbl :: (List.finRange k).flatMap fun i ↦
              if hmi : cmask i = true then (cchild i hmi).labelsList else [] := by
          rw [ParitySlotTree.labelsList_node, finRange_if_false]
          simp [hm0, hchild, ParitySlotTree.labelsList_node]
        rw [hsort, hlist]
        simp only [List.cons_append, List.nil_append]
        refine List.Perm.cons lbl (List.Perm.cons clbl ?_)
        have hfl : ((List.finRange k).flatMap fun i ↦
            (if hmi : cmask i = true then
              some (contractEvenFull (cchild i hmi)
                (((ParitySlotTree.isEvenFull_node clbl cmask cchild).mp
                  (hchild ▸ ((ParitySlotTree.isEvenFull_node lbl mask child).mp hfull).2
                    finOneZero hm0)).2 i hmi))
            else none).elim [] BilabelledSlotTree.labelsList).Perm
            ((List.finRange k).flatMap fun i ↦
              if hmi : cmask i = true then (cchild i hmi).labelsList else []) := by
          induction List.finRange k with
          | nil => simp
          | cons j js ih_l =>
            simp only [List.flatMap_cons]
            refine List.Perm.append ?_ ih_l
            by_cases hmj : cmask j = true
            · simp only [hmj, ↓reduceDIte, Option.elim_some]
              exact (hih j hmj).2
            · simp [hmj]
        exact hfl
termination_by t.size

private lemma expand_contractEvenFull {k : ℕ} (t : ParitySlotTree k 1 false)
    (hfull : t.IsEvenFull) (hinc : t.IsIncreasing) :
    expandBilabelled (contractEvenFull t hfull) = t := by
  match t with
  | .node lbl mask child =>
    have hm0 : mask finOneZero = true :=
      (ParitySlotTree.isEvenFull_node lbl mask child).mp hfull |>.1 rfl finOneZero
    have hrec_root : (child finOneZero hm0).IsEvenFull :=
      ((ParitySlotTree.isEvenFull_node lbl mask child).mp hfull).2 finOneZero hm0
    have hinc_root := hinc finOneZero hm0
    match hchild : child finOneZero hm0 with
    | .node clbl cmask cchild =>
      rw [hchild] at hrec_root hinc_root
      have hlt_root : lbl < clbl := by simpa using hinc_root.1
      have hsort : ({lbl, clbl} : Finset ℕ).sort (· ≤ ·) = [lbl, clbl] :=
        pair_sort_of_lt hlt_root
      have hcon := contractEvenFull_eq lbl mask child hfull hchild
      rw [hcon]
      change expandBilabelled (BilabelledSlotTree.node {lbl, clbl} _ _) = _
      rw [expandBilabelled_node]
      simp only [hsort, List.headD_cons, List.tail_cons]
      refine ParitySlotTree.ext rfl fun j ↦ ?_
      rw [fin_one_eq_finOneZero j]
      simp only [ParitySlotTree.slot_mkSlots, ParitySlotTree.slot_node, hm0, ↓reduceDIte, hchild,
        Option.some.injEq]
      refine ParitySlotTree.ext rfl fun i : Fin k ↦ ?_
      simp only [ParitySlotTree.slot_mkSlots, ParitySlotTree.slot_node]
      by_cases hmi : cmask i = true
      · simp only [hmi, ↓reduceDIte]
        have hsz : (cchild i hmi).size < (ParitySlotTree.node lbl mask child).size := by
          have h1 := (ParitySlotTree.node lbl mask child).child_size_lt
            (i := finOneZero) (c := child finOneZero hm0) (by simp [hm0])
          have h2 := (child finOneZero hm0).child_size_lt
            (i := i) (c := cchild i hmi) (by simp [hchild, hmi])
          omega
        exact congrArg some (expand_contractEvenFull (cchild i hmi) _ (hinc_root.2 i hmi).2)
      · simp only [hmi, Bool.false_eq_true, ↓reduceDIte, Option.isSome_none]
termination_by t.size

private lemma contractEvenFull_expand {k : ℕ} (t : BilabelledSlotTree k)
    (ht : t.IsBilabelledIncreasing) :
    contractEvenFull (expandBilabelled t) (expandBilabelled_isEvenFull t) = t := by
  induction t with
  | node lbls mask child ih =>
    rcases ht with ⟨hcard, hrec⟩
    obtain ⟨a, b, _, hsort⟩ := bilabelled_pair_of_card_two hcard
    have hpair : ({a, b} : Finset ℕ) = lbls := by
      ext v
      rw [← Finset.mem_sort (· ≤ ·) (s := lbls), hsort]
      simp
    have hnode : expandBilabelled (BilabelledSlotTree.node lbls mask child) =
        ParitySlotTree.node (isOdd := false) ((lbls.sort (· ≤ ·)).headD 0)
          (fun _ : Fin (if false then k else 1) ↦ true)
          (fun _ _ ↦ ParitySlotTree.mkSlots (b := true) ((lbls.sort (· ≤ ·)).tail.headD 0)
            fun i : Fin k ↦
              if hmi : mask i = true then some (expandBilabelled (child i hmi)) else none) := by
      rw [expandBilabelled_node]
      rfl
    have hchild : ParitySlotTree.mkSlots (b := true) ((lbls.sort (· ≤ ·)).tail.headD 0)
        (fun i : Fin k ↦
          if hmi : mask i = true then some (expandBilabelled (child i hmi)) else none) =
        ParitySlotTree.node (isOdd := true) b (fun i : Fin k ↦ mask i)
          (fun (i : Fin k) hmi ↦ expandBilabelled (child i hmi)) := by
      refine ParitySlotTree.ext (by simp [hsort]) fun i : Fin k ↦ ?_
      simp only [ParitySlotTree.slot_mkSlots, ParitySlotTree.slot_node]
    have hfull' : (ParitySlotTree.node (isOdd := false) ((lbls.sort (· ≤ ·)).headD 0)
        (fun _ : Fin (if false then k else 1) ↦ true)
        (fun _ _ ↦ ParitySlotTree.mkSlots (b := true) ((lbls.sort (· ≤ ·)).tail.headD 0)
          fun i : Fin k ↦
            if hmi : mask i = true then
              some (expandBilabelled (child i hmi)) else none)).IsEvenFull :=
      hnode ▸ expandBilabelled_isEvenFull (.node lbls mask child)
    have hlhs : contractEvenFull (expandBilabelled (BilabelledSlotTree.node lbls mask child))
        (expandBilabelled_isEvenFull (.node lbls mask child)) =
        contractEvenFull (ParitySlotTree.node (isOdd := false) ((lbls.sort (· ≤ ·)).headD 0)
          (fun _ : Fin (if false then k else 1) ↦ true)
          (fun _ _ ↦ ParitySlotTree.mkSlots (b := true) ((lbls.sort (· ≤ ·)).tail.headD 0)
            fun i : Fin k ↦
              if hmi : mask i = true then some (expandBilabelled (child i hmi)) else none))
          hfull' := by
      cases hnode; rfl
    have hcon := contractEvenFull_eq ((lbls.sort (· ≤ ·)).headD 0)
      (fun _ : Fin (if false then k else 1) ↦ true)
      (fun _ _ ↦ ParitySlotTree.mkSlots (b := true) ((lbls.sort (· ≤ ·)).tail.headD 0)
        fun i : Fin k ↦
          if hmi : mask i = true then some (expandBilabelled (child i hmi)) else none)
      hfull' (hm0 := rfl) hchild
    rw [hlhs, hcon]
    have ha : (lbls.sort (· ≤ ·)).headD 0 = a := by simp [hsort]
    refine BilabelledSlotTree.ext ?_ fun i ↦ ?_
    · simp only [BilabelledSlotTree.labels_mkSlots]
      change {(lbls.sort (· ≤ ·)).headD 0, b} = lbls
      rw [ha]; exact hpair
    · simp only [BilabelledSlotTree.slot_mkSlots, BilabelledSlotTree.slot_node]
      by_cases hmi : mask i = true
      · simp only [hmi, ↓reduceDIte, Option.some.injEq]
        exact ih i hmi (hrec i hmi).2
      · simp [hmi]

/-- Edge-contraction bijection $\mathcal{C}_{2n}^{\langle k, 1 \rangle} \simeq
\mathcal{I}_n^{(k)}$ between even-full $(k, 1)$-arity-parity trees of size `2 * n` and increasing
bilabelled `k`-ary trees on `n` vertices. -/
def evenFullTreeOneEquivBilabelledTree (k n : ℕ) :
    EvenFullTree k 1 (2 * n) ≃ BilabelledTree k n where
  toFun T :=
    let hnd : T.1.1.labelsList.Nodup :=
      T.1.2.2.nodup_iff.mpr (List.nodup_range' (s := 1) (n := 2 * n))
    have hspec := contractEvenFull_spec T.1.1 T.2 T.1.2.1 hnd
    ⟨contractEvenFull T.1.1 T.2, hspec.1, hspec.2.trans T.1.2.2⟩
  invFun T :=
    have hinc := mem_labelsList_of_expandBilabelled_mem T.2.1
    have hperm := (expandBilabelled_labelsList_perm T.2.1).trans T.2.2
    ⟨⟨expandBilabelled T.1, hinc, hperm⟩, expandBilabelled_isEvenFull T.1⟩
  left_inv T := by
    ext1; ext1
    exact expand_contractEvenFull T.1.1 T.2 T.1.2.1
  right_inv T := by
    ext1
    exact contractEvenFull_expand T.1 T.2.1

/-- Cardinality equality between $\mathcal{C}_{2n}^{\langle k, 1 \rangle}$ and
$\mathcal{I}_n^{(k)}$. -/
theorem card_evenFullTree_one_eq_bilabelledTree (k n : ℕ) :
    Fintype.card (EvenFullTree k 1 (2 * n)) = Fintype.card (BilabelledTree k n) :=
  Fintype.card_congr (evenFullTreeOneEquivBilabelledTree k n)

/-- Specialization of $X_{2n}^{\langle k + 1, 2 \rangle}$ at $(1, 0)$ equals the number
$|\mathcal{I}_n^{(k)}|$ of increasing bilabelled `k`-ary trees on `n` vertices for `1 ≤ n`. -/
theorem eval_one_zero_genHypPoly_two_eq_card_bilabelledTree {R : Type*} [CommSemiring R]
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.aeval ![(1 : R), 0] (genHypPoly R (k + 1) 2 (2 * n)) =
      (Fintype.card (BilabelledTree k n) : R) := by
  rw [eval_one_zero_genHypPoly k 1 (by omega), card_evenFullTree_one_eq_bilabelledTree]

/-! ### Combinatorial interpretation of the reduced hyperbolic polynomials -/

private lemma ceilDiv_sub_one_le_oddCount {p q n : ℕ} (hp : 2 ≤ p)
    (T : ArityParityTree (p - 1) (q - 1) n) :
    ceilDiv (n - 1) p ≤ T.1.oddCount := by
  have hle := T.sub_one_le_mul_oddCount
  have hk : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  rw [hk, Nat.mul_comm] at hle
  rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
  omega

private lemma ceilDiv_le_evenCount {p q n : ℕ} (hq : 2 ≤ q)
    (T : ArityParityTree (p - 1) (q - 1) n) :
    ceilDiv n q ≤ T.1.evenCount := by
  have hle := T.le_mul_evenCount
  have hl : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
  rw [hl, Nat.mul_comm] at hle
  rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
  omega

/-- Combinatorial formula for the reduced hyperbolic polynomials:
for $2 \le p$, $2 \le q$, and $1 \le n$,
$\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y}) =
\sum_{T \in \mathcal{T}_n^{\langle p - 1, q - 1 \rangle}}
\mathsf{X}^{\mathrm{odd}(T) - \lceil (n - 1) / p \rceil}
\mathsf{Y}^{\mathrm{even}(T) - \lceil n / q \rceil}$. -/
theorem reducedHypPoly_eq_sum_weight {R : Type*} [CommSemiring R] {p q n : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    reducedHypPoly R p q n =
      ∑ T : ArityParityTree (p - 1) (q - 1) n,
        MvPolynomial.X 0 ^ (T.1.oddCount - ceilDiv (n - 1) p) *
          MvPolynomial.X 1 ^ (T.1.evenCount - ceilDiv n q) := by
  refine eq_of_mul_X_pow_powSubst_eq (R := R) (p := p) (q := q) (by omega) (by omega)
    (remR p n) (remS q n) ?_
  rw [← genHypPoly_eq_mul_powSubst_reducedHypPoly hp hq n, genHypPoly_eq_sum_weight p q hn]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [ArityParityTree.weight_eq_alternate_two R T, map_mul, map_pow, map_pow, powSubst_X_zero,
    powSubst_X_one, ← pow_mul, ← pow_mul, Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega)]
  have hodd_le := ceilDiv_sub_one_le_oddCount hp T
  have heven_le := ceilDiv_le_evenCount hq T
  have hodd_id := add_remR_eq_mul_ceilDiv hp hn
  have heven_id := add_remS_eq_mul_ceilDiv hq n
  have hmul0 : p * ceilDiv (n - 1) p ≤ p * T.1.oddCount := Nat.mul_le_mul_left p hodd_le
  have hmul1 : q * ceilDiv n q ≤ q * T.1.evenCount := Nat.mul_le_mul_left q heven_le
  have hle_n1 : n - 1 ≤ p * T.1.oddCount := by omega
  have hle_n : n ≤ q * T.1.evenCount := by omega
  have hexp0 : remR p n + p * (T.1.oddCount - ceilDiv (n - 1) p) =
      p * T.1.oddCount - (n - 1) := by
    rw [Nat.mul_sub]
    omega
  have hexp1 : remS q n + q * (T.1.evenCount - ceilDiv n q) =
      q * T.1.evenCount - n := by
    rw [Nat.mul_sub]
    omega
  calc
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (p * T.1.oddCount - (n - 1)) *
        MvPolynomial.X 1 ^ (q * T.1.evenCount - n) =
      MvPolynomial.X 0 ^ (remR p n + p * (T.1.oddCount - ceilDiv (n - 1) p)) *
        MvPolynomial.X 1 ^ (remS q n + q * (T.1.evenCount - ceilDiv n q)) := by
      rw [hexp0, hexp1]
    _ = MvPolynomial.X 0 ^ remR p n * MvPolynomial.X 1 ^ remS q n *
        (MvPolynomial.X 0 ^ (p * (T.1.oddCount - ceilDiv (n - 1) p)) *
          MvPolynomial.X 1 ^ (q * (T.1.evenCount - ceilDiv n q))) := by
      rw [pow_add, pow_add]; ring

/-- Total degree of the reduced hyperbolic polynomial for $2 \le p$, $2 \le q$, and $1 \le n$,
restated as $n - \lceil (n - 1) / p \rceil - \lceil n / q \rceil$. -/
theorem totalDegree_reducedHypPoly_eq_sub_ceilDiv {R : Type*} [CommSemiring R] [CharZero R]
    {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (reducedHypPoly R p q n).totalDegree = n - ceilDiv (n - 1) p - ceilDiv n q := by
  rw [← Nat.sub_add_cancel hn, Nat.add_sub_cancel]
  simpa [reducedDeg_def] using totalDegree_reducedHypPoly (R := R) hp hq (n - 1 + 1)

end GenHyperbolic

end Papers.arxiv_2610_37931
