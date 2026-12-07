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

public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2610_37931.ArityParityTree
public import Papers.arxiv_2610_37931.BilabelledTree
public import Papers.arxiv_2610_37931.GenHyperbolicPoly

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Interpretation of Generalised Hyperbolic Polynomials

This module establishes the combinatorial interpretation of the generalised hyperbolic polynomials
$X_n^{\langle p, q \rangle}(x, y)$ in terms of weighted $(p - 1, q - 1)$-arity-parity trees, along
with tree-enumeration specialisations and structural bijections from Section 2 and Section 2.1 of
Bishal Deb, *Generalised hyperbolic polynomials: combinatorial interpretation and real-rootedness*
(`arXiv:2610.37931v1`).

## Main declarations

* `Papers.arxiv_2610_37931.GenHyperbolic.ParitySlotTree.EmptySlot`,
  `GenHyperbolic.ParitySlotTree.card_emptySlot_true`,
  `GenHyperbolic.ParitySlotTree.card_emptySlot_false`: inductive paths to empty odd-parent and
  even-parent child slots of a parity-slot tree and their cardinalities.
* `Papers.arxiv_2610_37931.GenHyperbolic.ParitySlotTree.insertAtEmptySlot`,
  `GenHyperbolic.insertArityParityTree`, `GenHyperbolic.emptySlotInsertEquiv`,
  `GenHyperbolic.sum_weight_insertArityParityTree`: leaf insertion at an empty slot, the
  Chen-grammar slot-count rules, the two-sided leaf-insertion and maximum-label leaf-extraction
  equivalence, and the $\Delta^{\langle k + 1, l + 1 \rangle}$ derivative sum identity.
* `Papers.arxiv_2610_37931.GenHyperbolic.genHypPoly_eq_sum_weight`,
  `GenHyperbolic.genHypPoly_succ_succ_eq_sum_weight`: combinatorial formula
  $X_n^{\langle p, q \rangle}(x, y) =
  \sum_{T \in \mathcal{T}_n^{\langle p - 1, q - 1 \rangle}} \mathrm{wt}(T)$ for $n \ge 1$.
* `Papers.arxiv_2610_37931.GenHyperbolic.genHypPoly_three_four_three`,
  `GenHyperbolic.card_arityParityTree_two_three_three`: explicit weight sum
  $X_3^{\langle 3, 4 \rangle}(x, y) = 6 x^4 y + 6 x y^5$ and cardinality
  $|\mathcal{T}_3^{\langle 2, 3 \rangle}| = 12$.
* `Papers.arxiv_2610_37931.GenHyperbolic.eval_one_zero_genHypPoly`,
  `GenHyperbolic.eval_zero_one_genHypPoly`, `GenHyperbolic.eval_one_zero_genHypPoly_of_not_dvd`,
  `GenHyperbolic.eval_zero_one_genHypPoly_of_not_mod`: evaluations of
  $X_n^{\langle p, q \rangle}$ at $(1, 0)$ and $(0, 1)$ counting even-full and odd-full
  arity-parity trees and vanishing outside the divisibility and congruence progressions.
* `Papers.arxiv_2610_37931.GenHyperbolic.nonempty_arityParityTree_one_one`,
  `GenHyperbolic.instUniqueArityParityTreeOneOne`, `GenHyperbolic.card_arityParityTree_one_one`,
  `GenHyperbolic.arityParityTree_one_one_weight`: inhabitation, uniqueness, and alternating weights
  in the unary regime $p = q = 2$.
* `Papers.arxiv_2610_37931.GenHyperbolic.total_emptySlots_diag`,
  `GenHyperbolic.card_arityParityTree_diag`, `GenHyperbolic.eval_one_one_genHypPoly_diag`:
  multifactorial enumeration of increasing $(p - 1)$-ary trees in the diagonal regime $p = q \ge 2$.
* `Papers.arxiv_2610_37931.GenHyperbolic.arityParityTreeTwoTwoEquivPerm`,
  `GenHyperbolic.card_arityParityTree_two_two`,
  `GenHyperbolic.card_arityParityTree_three_three_three`,
  `GenHyperbolic.eval_one_one_genHypPoly_three_three`: bijection between increasing binary trees
  $\mathcal{T}_n^{\langle 2, 2 \rangle}$ and permutations of `Fin n`, and the $n!$ evaluation of
  the Dixon–Schett polynomials $X_n^{\langle 3, 3 \rangle}(1, 1)$.

## Source correspondence

From `Gentrig_realrooted_v2.tex` (`arXiv:2610.37931v1`):
* Section 2, `\label{thm.combinter}` and `\label{eq.combinter}`:
  `GenHyperbolic.emptySlotInsertEquiv`, `GenHyperbolic.sum_weight_insertArityParityTree`,
  `GenHyperbolic.genHypPoly_eq_sum_weight`, `GenHyperbolic.genHypPoly_succ_succ_eq_sum_weight`.
* Section 2, `\label{fig.eg}` and accompanying examples:
  `GenHyperbolic.genHypPoly_three_four_three`,
  `GenHyperbolic.card_arityParityTree_two_three_three`.
* Section 2, `\label{thm.cosh.sinh.combinter}` tree-count equations:
  `GenHyperbolic.eval_one_zero_genHypPoly`, `GenHyperbolic.eval_zero_one_genHypPoly`,
  `GenHyperbolic.eval_one_zero_genHypPoly_of_not_dvd`,
  `GenHyperbolic.eval_zero_one_genHypPoly_of_not_mod`.
* Section 2.1, special cases $p = q = 2$, $p = q = 3$, and $p = q$:
  `GenHyperbolic.nonempty_arityParityTree_one_one`,
  `GenHyperbolic.instUniqueArityParityTreeOneOne`, `GenHyperbolic.card_arityParityTree_one_one`,
  `GenHyperbolic.arityParityTree_one_one_weight`, `GenHyperbolic.arityParityTreeTwoTwoEquivPerm`,
  `GenHyperbolic.card_arityParityTree_two_two`, `GenHyperbolic.eval_one_one_genHypPoly_three_three`,
  `GenHyperbolic.card_arityParityTree_diag`, `GenHyperbolic.eval_one_one_genHypPoly_diag`.

## Formalization Notes

* In Section 2.1 (`arXiv:2610.37931v1`, display following the Dixon–Schett polynomial table), the
  displayed equation writes $X_n^{\langle 3, 3 \rangle}(1, 1) =
  |\mathcal{T}_n^{\langle 3, 3 \rangle}| = n!$, whereas the immediately preceding sentence
  identifies the trees corresponding to $p = q = 3$ as $(2, 2)$-arity-parity (increasing binary)
  trees. For $n = 3$, $|\mathcal{T}_3^{\langle 3, 3 \rangle}| = 15 \neq 6 = 3!$
  (`GenHyperbolic.card_arityParityTree_three_three_three`), whereas
  $|\mathcal{T}_n^{\langle 2, 2 \rangle}| = n!$ (`GenHyperbolic.card_arityParityTree_two_two`).
-/

public section

namespace Papers.arxiv_2610_37931

namespace GenHyperbolic

namespace ParitySlotTree

/-! ### Empty-slot paths and leaf insertion -/

/-- Inductive path to an empty child slot in a parity-slot tree `t` whose parent vertex has height
parity `targetOdd`. -/
inductive EmptySlot {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → Bool → Type
  | /-- Empty child slot `i` located directly at the root vertex when `b = targetOdd`. -/
    here {b targetOdd : Bool} {lbl : ℕ} {mask : Fin (if b then k else l) → Bool}
      {child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)}
      (hb : b = targetOdd) (i : Fin (if b then k else l)) (hm : mask i = false) :
      EmptySlot (.node lbl mask child) targetOdd
  | /-- Empty child slot located inside the occupied child subtree at slot `i`. -/
    there {b targetOdd : Bool} {lbl : ℕ} {mask : Fin (if b then k else l) → Bool}
      {child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)}
      (i : Fin (if b then k else l)) (hm : mask i = true)
      (s : EmptySlot (child i hm) targetOdd) :
      EmptySlot (.node lbl mask child) targetOdd

/-- Structural decomposition equivalence for `EmptySlot (.node lbl mask child) targetOdd`. -/
def emptySlotNodeEquiv {k l : ℕ} {b : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b))
    (targetOdd : Bool) :
    (node lbl mask child).EmptySlot targetOdd ≃
      (if b = targetOdd then { i : Fin (if b then k else l) // mask i = false } else PEmpty) ⊕
        Σ i : { i : Fin (if b then k else l) // mask i = true },
          (child i.1 i.2).EmptySlot targetOdd where
  toFun
    | .here hb i hm => Sum.inl (by rw [ite_eq_left hb]; exact ⟨i, hm⟩)
    | .there i hm s => Sum.inr ⟨⟨i, hm⟩, s⟩
  invFun
    | Sum.inl x =>
      if hb : b = targetOdd then
        let sub : { i : Fin (if b then k else l) // mask i = false } := by
          rwa [ite_eq_left hb] at x
        .here hb sub.1 sub.2
      else (by rw [ite_eq_right hb] at x; exact x.elim)
    | Sum.inr ⟨⟨i, hm⟩, s⟩ => .there i hm s
  left_inv
    | .here hb i hm => by simp [hb]
    | .there i hm s => rfl
  right_inv
    | Sum.inl x => by
      by_cases hb : b = targetOdd
      · subst hb; simp
      · rw [ite_eq_right hb] at x; exact x.elim
    | Sum.inr ⟨⟨i, hm⟩, s⟩ => rfl

/-- Definitional unfolding of `emptySlotNodeEquiv` on `EmptySlot.here`. -/
theorem emptySlotNodeEquiv_here_def {k l : ℕ} {b targetOdd : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b))
    (hb : b = targetOdd) (i : Fin (if b then k else l)) (hm : mask i = false) :
    emptySlotNodeEquiv lbl mask child targetOdd (.here hb i hm) =
      Sum.inl (by rw [ite_eq_left hb]; exact ⟨i, hm⟩) := by
  rfl

@[simp, grind =]
theorem emptySlotNodeEquiv_there {k l : ℕ} {b targetOdd : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b))
    (i : Fin (if b then k else l)) (hm : mask i = true)
    (s : (child i hm).EmptySlot targetOdd) :
    emptySlotNodeEquiv lbl mask child targetOdd (.there i hm s) = Sum.inr ⟨⟨i, hm⟩, s⟩ := by
  rfl

/-- Decidable equality on `t.EmptySlot targetOdd` by structural recursion. -/
instance instDecidableEqEmptySlot {k l : ℕ} :
    {b : Bool} → (t : ParitySlotTree k l b) → (targetOdd : Bool) →
      DecidableEq (t.EmptySlot targetOdd)
  | b', .node lbl mask child, targetOdd =>
    let _ : ∀ i : { i : Fin (if b' then k else l) // mask i = true },
        DecidableEq ((child i.1 i.2).EmptySlot targetOdd) :=
      fun i ↦ instDecidableEqEmptySlot (child i.1 i.2) targetOdd
    let _ : DecidableEq (if b' = targetOdd then
        { i : Fin (if b' then k else l) // mask i = false } else PEmpty) := by
      by_cases hb : b' = targetOdd <;> simp only [hb, ↓reduceIte] <;> infer_instance
    Equiv.decidableEq (emptySlotNodeEquiv lbl mask child targetOdd)

/-- Finite enumeration instance on `t.EmptySlot targetOdd` by structural recursion. -/
instance instFintypeEmptySlot {k l : ℕ} :
    {b : Bool} → (t : ParitySlotTree k l b) → (targetOdd : Bool) →
      Fintype (t.EmptySlot targetOdd)
  | b', .node lbl mask child, targetOdd =>
    let _ : ∀ i : { i : Fin (if b' then k else l) // mask i = true },
        Fintype ((child i.1 i.2).EmptySlot targetOdd) :=
      fun i ↦ instFintypeEmptySlot (child i.1 i.2) targetOdd
    let _ : Fintype (if b' = targetOdd then
        { i : Fin (if b' then k else l) // mask i = false } else PEmpty) := by
      by_cases hb : b' = targetOdd <;> simp only [hb, ↓reduceIte] <;> infer_instance
    Fintype.ofEquiv _ (emptySlotNodeEquiv lbl mask child targetOdd).symm

private lemma card_mask_false {m : ℕ} (mask : Fin m → Bool) :
    Fintype.card { i : Fin m // mask i = false } = ∑ i : Fin m, if mask i then 0 else 1 := by
  rw [Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases mask i <;> rfl

private lemma sum_subtype_mask_true {m : ℕ} (mask : Fin m → Bool)
    (f : (i : Fin m) → mask i = true → ℕ) :
    (∑ i : { i : Fin m // mask i = true }, f i.1 i.2) =
      ∑ i : Fin m, if h : mask i = true then f i h else 0 := by
  let g : Fin m → ℕ := fun i ↦ if h : mask i = true then f i h else 0
  have hbij : (∑ x ∈ (Finset.univ : Finset { i : Fin m // mask i = true }), f x.1 x.2) =
      ∑ j ∈ Finset.univ.filter (fun i : Fin m ↦ mask i = true), g j :=
    Finset.sum_bij (fun x _ ↦ x.1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ ↦ by simp [g, x.2])
  rw [hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hm : mask i = true <;> simp [g, hm]

/-- The number of odd-parent empty child slots in `t` equals `t.emptyOddSlots`. -/
@[simp, grind =]
theorem card_emptySlot_true {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    Fintype.card (t.EmptySlot true) = t.emptyOddSlots := by
  induction t with
  | @node b' lbl mask child ih =>
    let ftLeft : Fintype (if b' = true then
        { i : Fin (if b' then k else l) // mask i = false } else PEmpty) := by
      cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
    rw [Fintype.card_congr (emptySlotNodeEquiv lbl mask child true), @Fintype.card_sum _ _ ftLeft _,
      Fintype.card_sigma, emptyOddSlots_node]
    have hrec : (∑ i : { i : Fin (if b' then k else l) // mask i = true },
          Fintype.card ((child i.1 i.2).EmptySlot true)) =
        ∑ i : Fin (if b' then k else l),
          if h : mask i = true then (child i h).emptyOddSlots else 0 := by
      rw [← sum_subtype_mask_true mask fun i h ↦ (child i h).emptyOddSlots]
      exact Finset.sum_congr rfl fun i _ ↦ ih i.1 i.2
    rw [hrec]
    cases b' with
    | false => simp
    | true =>
      simpa using congrArg
        (· + ∑ i : Fin (if true then k else l),
          if h : mask i = true then (child i h).emptyOddSlots else 0)
        (card_mask_false mask)

/-- The number of even-parent empty child slots in `t` equals `t.emptyEvenSlots`. -/
@[simp, grind =]
theorem card_emptySlot_false {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    Fintype.card (t.EmptySlot false) = t.emptyEvenSlots := by
  induction t with
  | @node b' lbl mask child ih =>
    let ftLeft : Fintype (if b' = false then
        { i : Fin (if b' then k else l) // mask i = false } else PEmpty) := by
      cases b' <;> simp only [Bool.true_eq_false, ↓reduceIte] <;> infer_instance
    rw [Fintype.card_congr (emptySlotNodeEquiv lbl mask child false),
      @Fintype.card_sum _ _ ftLeft _, Fintype.card_sigma, emptyEvenSlots_node]
    have hrec : (∑ i : { i : Fin (if b' then k else l) // mask i = true },
          Fintype.card ((child i.1 i.2).EmptySlot false)) =
        ∑ i : Fin (if b' then k else l),
          if h : mask i = true then (child i h).emptyEvenSlots else 0 := by
      rw [← sum_subtype_mask_true mask fun i h ↦ (child i h).emptyEvenSlots]
      exact Finset.sum_congr rfl fun i _ ↦ ih i.1 i.2
    rw [hrec]
    cases b' with
    | false =>
      simpa using congrArg
        (· + ∑ i : Fin (if false then k else l),
          if h : mask i = true then (child i h).emptyEvenSlots else 0)
        (card_mask_false mask)
    | true => simp

/-- Any odd-parent empty slot witnesses `0 < t.emptyOddSlots`. -/
theorem emptyOddSlots_pos_of_emptySlot {k l : ℕ} {b : Bool} {t : ParitySlotTree k l b}
    (s : t.EmptySlot true) : 0 < t.emptyOddSlots := by
  rw [← card_emptySlot_true]
  exact @Fintype.card_pos _ _ ⟨s⟩

/-- Any even-parent empty slot witnesses `0 < t.emptyEvenSlots`. -/
theorem emptyEvenSlots_pos_of_emptySlot {k l : ℕ} {b : Bool} {t : ParitySlotTree k l b}
    (s : t.EmptySlot false) : 0 < t.emptyEvenSlots := by
  rw [← card_emptySlot_false]
  exact @Fintype.card_pos _ _ ⟨s⟩

/-- Insert a new leaf labelled `newLbl` (with all child slots empty) at the empty slot `s` of
`t`. -/
def insertAtEmptySlot {k l : ℕ} {b targetOdd : Bool} (t : ParitySlotTree k l b) (newLbl : ℕ) :
    t.EmptySlot targetOdd → ParitySlotTree k l b
  | .here (lbl := lbl) (mask := mask) (child := child) _ i _ =>
    mkSlots lbl (Function.update (node lbl mask child).slot i (some (mkSlots newLbl fun _ ↦ none)))
  | .there (lbl := lbl) (mask := mask) (child := child) i hm s' =>
    mkSlots lbl (Function.update (node lbl mask child).slot i
      (some ((child i hm).insertAtEmptySlot newLbl s')))

/-- Definitional unfolding of `insertAtEmptySlot` at `EmptySlot.here`. -/
theorem insertAtEmptySlot_here_def {k l : ℕ} {b targetOdd : Bool} {lbl : ℕ}
    {mask : Fin (if b then k else l) → Bool}
    {child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)}
    (newLbl : ℕ) (hb : b = targetOdd) (i : Fin (if b then k else l)) (hm : mask i = false) :
    (node lbl mask child).insertAtEmptySlot newLbl (.here hb i hm) =
      mkSlots lbl (Function.update (node lbl mask child).slot i
        (some (mkSlots newLbl fun _ ↦ none))) := by
  rfl

/-- Definitional unfolding of `insertAtEmptySlot` at `EmptySlot.there`. -/
theorem insertAtEmptySlot_there_def {k l : ℕ} {b targetOdd : Bool} {lbl : ℕ}
    {mask : Fin (if b then k else l) → Bool}
    {child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)}
    (newLbl : ℕ) (i : Fin (if b then k else l)) (hm : mask i = true)
    (s' : (child i hm).EmptySlot targetOdd) :
    (node lbl mask child).insertAtEmptySlot newLbl (.there i hm s') =
      mkSlots lbl (Function.update (node lbl mask child).slot i
        (some ((child i hm).insertAtEmptySlot newLbl s'))) := by
  rfl

@[simp, grind =]
theorem label_insertAtEmptySlot {k l : ℕ} {b targetOdd : Bool} (t : ParitySlotTree k l b)
    (newLbl : ℕ) (s : t.EmptySlot targetOdd) :
    (t.insertAtEmptySlot newLbl s).label = t.label := by
  cases s <;> simp [insertAtEmptySlot_here_def, insertAtEmptySlot_there_def]

private lemma sum_option_update {m : ℕ} {α : Type*} (slots : Fin m → Option α) (i : Fin m)
    (val : Option α) (w : Option α → ℕ) :
    (∑ j : Fin m, w (Function.update slots i val j)) + w (slots i) =
      (∑ j : Fin m, w (slots j)) + w val := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ w (Function.update slots i val j))
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ w (slots j)) (Finset.mem_univ i)
  have heq : ∑ j ∈ Finset.univ.erase i, w (Function.update slots i val j) =
      ∑ j ∈ Finset.univ.erase i, w (slots j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, heq] at h1
  omega

private lemma single_le_sum_fin {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    f i ≤ ∑ j : Fin m, f j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Inserting a leaf at an empty slot increases the vertex count by `1`. -/
@[simp, grind =]
theorem size_insertAtEmptySlot {k l : ℕ} {b targetOdd : Bool} (t : ParitySlotTree k l b)
    (newLbl : ℕ) (s : t.EmptySlot targetOdd) :
    (t.insertAtEmptySlot newLbl s).size = t.size + 1 := by
  induction s with
  | @here b' _ lbl mask child _ i hm =>
    rw [insertAtEmptySlot_here_def, size_mkSlots, ← mkSlots_label_slot (node lbl mask child),
      size_mkSlots, mkSlots_label_slot]
    have hsum := sum_option_update (node lbl mask child).slot i
      (some (mkSlots newLbl fun _ ↦ none)) (fun o ↦ o.elim 0 size)
    have hi : ((node lbl mask child).slot i).elim 0 size = 0 := by simp [hm]
    have hv : (some (mkSlots (k := k) (l := l) (b := !b') newLbl fun _ ↦ none)).elim 0 size =
        1 := by simp
    omega
  | @there b' _ lbl mask child i hm s' ih =>
    rw [insertAtEmptySlot_there_def, size_mkSlots, ← mkSlots_label_slot (node lbl mask child),
      size_mkSlots, mkSlots_label_slot]
    have hsum := sum_option_update (node lbl mask child).slot i
      (some ((child i hm).insertAtEmptySlot newLbl s')) (fun o ↦ o.elim 0 size)
    have hi : ((node lbl mask child).slot i).elim 0 size = (child i hm).size := by simp [hm]
    have hv : (some ((child i hm).insertAtEmptySlot newLbl s')).elim 0 size =
        (child i hm).size + 1 := by simp [ih]
    omega

private lemma flatMap_update_perm {m : ℕ} {xs : List (Fin m)} (hnd : xs.Nodup)
    {i : Fin m} (hi : i ∈ xs) (g : Fin m → List ℕ) {l' : List ℕ} {v : ℕ}
    (hl : l'.Perm (v :: g i)) :
    (xs.flatMap (Function.update g i l')).Perm (v :: xs.flatMap g) := by
  induction xs with
  | nil => cases hi
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi with rfl | hmem
    · simp only [List.flatMap_cons, Function.update_self]
      have hrest : xs.flatMap (Function.update g i l') = xs.flatMap g :=
        List.flatMap_congr fun x hx ↦
          Function.update_of_ne (fun hxi : x = i ↦ hnd.1 (hxi ▸ hx)) l' g
      rw [hrest]
      exact hl.append_right (xs.flatMap g)
    · have hne : a ≠ i := fun hai ↦ hnd.1 (hai ▸ hmem)
      simp only [List.flatMap_cons, Function.update_of_ne hne]
      exact ((ih hnd.2 hmem).append_left (g a)).trans List.perm_middle

private lemma labelsList_leaf {k l : ℕ} {b : Bool} (lbl : ℕ) :
    (mkSlots (k := k) (l := l) (b := b) lbl fun _ ↦ none).labelsList = [lbl] := by
  rw [labelsList_mkSlots]
  simp only [Option.elim_none]
  exact congrArg (lbl :: ·) (List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl)

/-- Inserting a leaf labelled `newLbl` permutes the preorder label list by prepending `newLbl`. -/
theorem labelsList_insertAtEmptySlot_perm {k l : ℕ} {b targetOdd : Bool} (t : ParitySlotTree k l b)
    (newLbl : ℕ) (s : t.EmptySlot targetOdd) :
    (t.insertAtEmptySlot newLbl s).labelsList.Perm (newLbl :: t.labelsList) := by
  induction s with
  | @here b' _ lbl mask child _ i hm =>
    rw [insertAtEmptySlot_here_def, labelsList_mkSlots,
      ← mkSlots_label_slot (node lbl mask child), labelsList_mkSlots, mkSlots_label_slot]
    let g : Fin (if b' then k else l) → List ℕ :=
      fun j ↦ ((node lbl mask child).slot j).elim [] labelsList
    have hupd : (fun j ↦ (Function.update (node lbl mask child).slot i
          (some (mkSlots newLbl fun _ ↦ none)) j).elim [] labelsList) =
        Function.update g i [newLbl] := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self]; exact labelsList_leaf newLbl
      · simp [g, hj]
    have hgi : g i = [] := by simp [g, hm]
    rw [hupd]
    have hfm := flatMap_update_perm (List.nodup_finRange _) (List.mem_finRange i) g
      (l' := [newLbl]) (v := newLbl) (by rw [hgi])
    exact (hfm.cons lbl).trans (List.Perm.swap newLbl lbl _)
  | @there b' _ lbl mask child i hm s' ih =>
    rw [insertAtEmptySlot_there_def, labelsList_mkSlots,
      ← mkSlots_label_slot (node lbl mask child), labelsList_mkSlots, mkSlots_label_slot]
    let g : Fin (if b' then k else l) → List ℕ :=
      fun j ↦ ((node lbl mask child).slot j).elim [] labelsList
    have hupd : (fun j ↦ (Function.update (node lbl mask child).slot i
          (some ((child i hm).insertAtEmptySlot newLbl s')) j).elim [] labelsList) =
        Function.update g i (((child i hm).insertAtEmptySlot newLbl s').labelsList) := by
      ext j; by_cases hj : j = i <;> simp [g, hj]
    have hgi : g i = (child i hm).labelsList := by simp [g, hm]
    rw [hupd]
    have hfm := flatMap_update_perm (List.nodup_finRange _) (List.mem_finRange i) g
      (l' := ((child i hm).insertAtEmptySlot newLbl s').labelsList)
      (v := newLbl) (by rwa [hgi])
    exact (hfm.cons lbl).trans (List.Perm.swap newLbl lbl _)

/-- Inserting `newLbl` into an increasing tree preserves `IsIncreasing` whenever all existing
labels strictly precede `newLbl`. -/
theorem isIncreasing_insertAtEmptySlot {k l : ℕ} {b targetOdd : Bool} {t : ParitySlotTree k l b}
    {newLbl : ℕ} (ht : t.IsIncreasing) (hlt : ∀ v ∈ t.labelsList, v < newLbl)
    (s : t.EmptySlot targetOdd) :
    (t.insertAtEmptySlot newLbl s).IsIncreasing := by
  induction s with
  | @here b' _ lbl mask child _ i hm =>
    rw [insertAtEmptySlot_here_def, isIncreasing_mkSlots]
    intro j c hc
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Option.some.injEq] at hc
      subst hc
      exact ⟨hlt lbl (label_mem_labelsList (node lbl mask child)), by simp⟩
    · simp only [Function.update_of_ne hji, slot_node] at hc
      split at hc
      · rename_i hmj
        simp only [Option.some.injEq] at hc; subst hc
        exact ht j hmj
      · simp at hc
  | @there b' _ lbl mask child i hm s' ih =>
    rw [insertAtEmptySlot_there_def, isIncreasing_mkSlots]
    intro j c hc
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Option.some.injEq] at hc
      subst hc
      have hi := ht j hm
      refine ⟨by simpa using hi.1, ih hi.2 fun v hv ↦ hlt v ?_⟩
      exact mem_labelsList_iff.mpr (Or.inr ⟨j, child j hm, by simp [hm], hv⟩)
    · simp only [Function.update_of_ne hji, slot_node] at hc
      split at hc
      · rename_i hmj
        simp only [Option.some.injEq] at hc; subst hc
        exact ht j hmj
      · simp at hc

/-- Chen-grammar rule for empty odd-height slots under leaf insertion (`x ↦ y^l` at `targetOdd =
true`, `y ↦ x^k` at `targetOdd = false`). -/
@[simp, grind =]
theorem emptyOddSlots_insertAtEmptySlot {k l : ℕ} {b targetOdd : Bool} (t : ParitySlotTree k l b)
    (newLbl : ℕ) (s : t.EmptySlot targetOdd) :
    (t.insertAtEmptySlot newLbl s).emptyOddSlots =
      if targetOdd then t.emptyOddSlots - 1 else t.emptyOddSlots + k := by
  induction s with
  | @here b' _ lbl mask child hb i hm =>
    subst hb
    rw [insertAtEmptySlot_here_def, emptyOddSlots_mkSlots,
      ← mkSlots_label_slot (node lbl mask child), emptyOddSlots_mkSlots, mkSlots_label_slot]
    have hsume := sum_option_update (node lbl mask child).slot i
      (some (mkSlots newLbl fun _ ↦ none)) (fun o ↦ if o.isSome then 0 else 1)
    have hsumg := sum_option_update (node lbl mask child).slot i
      (some (mkSlots newLbl fun _ ↦ none)) (fun o ↦ o.elim 0 emptyOddSlots)
    have hei : (if ((node lbl mask child).slot i).isSome then 0 else 1) = 1 := by simp [hm]
    have hgi : ((node lbl mask child).slot i).elim 0 emptyOddSlots = 0 := by simp [hm]
    have hle_e := single_le_sum_fin
      (fun j ↦ if ((node lbl mask child).slot j).isSome then 0 else 1) i
    have hev : (if (some (mkSlots (k := k) (l := l) (b := !b') newLbl fun _ ↦ none)).isSome
        then 0 else 1) = 0 := rfl
    cases b' with
    | false =>
      have hv : (some (mkSlots (k := k) (l := l) (b := !false) newLbl fun _ ↦ none)).elim 0
          emptyOddSlots = k := by simp
      simp only [Bool.false_eq_true, ↓reduceIte] at *; omega
    | true =>
      have hv : (some (mkSlots (k := k) (l := l) (b := !true) newLbl fun _ ↦ none)).elim 0
          emptyOddSlots = 0 := by simp
      simp only [↓reduceIte] at *; omega
  | @there b' targetOdd lbl mask child i hm s' ih =>
    rw [insertAtEmptySlot_there_def, emptyOddSlots_mkSlots,
      ← mkSlots_label_slot (node lbl mask child), emptyOddSlots_mkSlots, mkSlots_label_slot]
    have he_eq : (∑ j : Fin (if b' then k else l),
          if (Function.update (node lbl mask child).slot i
            (some ((child i hm).insertAtEmptySlot newLbl s')) j).isSome then 0 else 1) =
        ∑ j : Fin (if b' then k else l),
          if ((node lbl mask child).slot j).isSome then 0 else 1 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj, hm]
    have hsumg := sum_option_update (node lbl mask child).slot i
      (some ((child i hm).insertAtEmptySlot newLbl s')) (fun o ↦ o.elim 0 emptyOddSlots)
    have hgi : ((node lbl mask child).slot i).elim 0 emptyOddSlots =
        (child i hm).emptyOddSlots := by simp [hm]
    have hle := single_le_sum_fin
      (fun j ↦ ((node lbl mask child).slot j).elim 0 emptyOddSlots) i
    rw [he_eq]
    cases targetOdd with
    | false =>
      have hv : (some ((child i hm).insertAtEmptySlot newLbl s')).elim 0 emptyOddSlots =
          (child i hm).emptyOddSlots + k := by simpa using ih
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true =>
      have hpos := emptyOddSlots_pos_of_emptySlot s'
      have hv : (some ((child i hm).insertAtEmptySlot newLbl s')).elim 0 emptyOddSlots =
          (child i hm).emptyOddSlots - 1 := by simpa using ih
      simp only [↓reduceIte]; omega

/-- Chen-grammar rule for empty even-height slots under leaf insertion (`x ↦ y^l` at `targetOdd =
true`, `y ↦ x^k` at `targetOdd = false`). -/
@[simp, grind =]
theorem emptyEvenSlots_insertAtEmptySlot {k l : ℕ} {b targetOdd : Bool} (t : ParitySlotTree k l b)
    (newLbl : ℕ) (s : t.EmptySlot targetOdd) :
    (t.insertAtEmptySlot newLbl s).emptyEvenSlots =
      if targetOdd then t.emptyEvenSlots + l else t.emptyEvenSlots - 1 := by
  induction s with
  | @here b' _ lbl mask child hb i hm =>
    subst hb
    rw [insertAtEmptySlot_here_def, emptyEvenSlots_mkSlots,
      ← mkSlots_label_slot (node lbl mask child), emptyEvenSlots_mkSlots, mkSlots_label_slot]
    have hsume := sum_option_update (node lbl mask child).slot i
      (some (mkSlots newLbl fun _ ↦ none)) (fun o ↦ if o.isSome then 0 else 1)
    have hsumg := sum_option_update (node lbl mask child).slot i
      (some (mkSlots newLbl fun _ ↦ none)) (fun o ↦ o.elim 0 emptyEvenSlots)
    have hei : (if ((node lbl mask child).slot i).isSome then 0 else 1) = 1 := by simp [hm]
    have hgi : ((node lbl mask child).slot i).elim 0 emptyEvenSlots = 0 := by simp [hm]
    have hle_e := single_le_sum_fin
      (fun j ↦ if ((node lbl mask child).slot j).isSome then 0 else 1) i
    have hev : (if (some (mkSlots (k := k) (l := l) (b := !b') newLbl fun _ ↦ none)).isSome
        then 0 else 1) = 0 := rfl
    cases b' with
    | false =>
      have hv : (some (mkSlots (k := k) (l := l) (b := !false) newLbl fun _ ↦ none)).elim 0
          emptyEvenSlots = 0 := by simp
      simp only [Bool.false_eq_true, ↓reduceIte] at *; omega
    | true =>
      have hv : (some (mkSlots (k := k) (l := l) (b := !true) newLbl fun _ ↦ none)).elim 0
          emptyEvenSlots = l := by simp
      simp only [↓reduceIte] at *; omega
  | @there b' targetOdd lbl mask child i hm s' ih =>
    rw [insertAtEmptySlot_there_def, emptyEvenSlots_mkSlots,
      ← mkSlots_label_slot (node lbl mask child), emptyEvenSlots_mkSlots, mkSlots_label_slot]
    have he_eq : (∑ j : Fin (if b' then k else l),
          if (Function.update (node lbl mask child).slot i
            (some ((child i hm).insertAtEmptySlot newLbl s')) j).isSome then 0 else 1) =
        ∑ j : Fin (if b' then k else l),
          if ((node lbl mask child).slot j).isSome then 0 else 1 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj, hm]
    have hsumg := sum_option_update (node lbl mask child).slot i
      (some ((child i hm).insertAtEmptySlot newLbl s')) (fun o ↦ o.elim 0 emptyEvenSlots)
    have hgi : ((node lbl mask child).slot i).elim 0 emptyEvenSlots =
        (child i hm).emptyEvenSlots := by simp [hm]
    have hle := single_le_sum_fin
      (fun j ↦ ((node lbl mask child).slot j).elim 0 emptyEvenSlots) i
    rw [he_eq]
    cases targetOdd with
    | false =>
      have hpos := emptyEvenSlots_pos_of_emptySlot s'
      have hv : (some ((child i hm).insertAtEmptySlot newLbl s')).elim 0 emptyEvenSlots =
          (child i hm).emptyEvenSlots - 1 := by simpa using ih
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true =>
      have hv : (some ((child i hm).insertAtEmptySlot newLbl s')).elim 0 emptyEvenSlots =
          (child i hm).emptyEvenSlots + l := by simpa using ih
      simp only [↓reduceIte]; omega

/-! ### Leaf removal and injectivity of leaf insertion -/

/-- Construct an empty slot directly from `t.slot i = none` when `b = targetOdd`. -/
private def emptySlotOfSlotNone {k l : ℕ} {b targetOdd : Bool} :
    (t : ParitySlotTree k l b) → b = targetOdd → (i : Fin (if b then k else l)) →
      t.slot i = none → t.EmptySlot targetOdd
  | .node _ mask _, hb, i, hs =>
    .here hb i (by cases hm : mask i <;> simp [hm] at hs; rfl)

/-- Lift a child empty slot along `t.slot i = some c`. -/
private def emptySlotOfSlotSome {k l : ℕ} {b targetOdd : Bool} :
    (t : ParitySlotTree k l b) → (i : Fin (if b then k else l)) →
      {c : ParitySlotTree k l (!b)} → t.slot i = some c →
      c.EmptySlot targetOdd → t.EmptySlot targetOdd
  | .node _ mask child, i, c, hs, s' =>
    let hm : mask i = true := by cases hm : mask i <;> simp [hm] at hs; rfl
    have hc : child i hm = c := by simpa [hm] using hs
    .there i hm (hc ▸ s')

private lemma insertAtEmptySlot_ofSlotNone {k l : ℕ} {b targetOdd : Bool}
    (t : ParitySlotTree k l b) (hb : b = targetOdd) (i : Fin (if b then k else l))
    (hs : t.slot i = none) (newLbl : ℕ) :
    t.insertAtEmptySlot newLbl (emptySlotOfSlotNone t hb i hs) =
      mkSlots t.label (Function.update t.slot i (some (mkSlots newLbl fun _ ↦ none))) := by
  cases t; rfl

private lemma insertAtEmptySlot_ofSlotSome {k l : ℕ} {b targetOdd : Bool}
    (t : ParitySlotTree k l b) (i : Fin (if b then k else l))
    {c : ParitySlotTree k l (!b)} (hs : t.slot i = some c)
    (s' : c.EmptySlot targetOdd) (newLbl : ℕ) :
    t.insertAtEmptySlot newLbl (emptySlotOfSlotSome t i hs s') =
      mkSlots t.label (Function.update t.slot i (some (c.insertAtEmptySlot newLbl s'))) := by
  rcases t with ⟨lbl, mask, child⟩
  dsimp only [emptySlotOfSlotSome]
  have hm : mask i = true := by cases hm : mask i <;> simp [hm] at hs; rfl
  have hc : child i hm = c := by simpa [hm] using hs
  subst hc; rfl

/-- Erase any child subtree rooted at `targetLbl`, recursing into remaining children. -/
private def eraseLabel {k l : ℕ} (targetLbl : ℕ) :
    {b : Bool} → ParitySlotTree k l b → ParitySlotTree k l b
  | _, .node lbl mask child =>
    mkSlots lbl fun i ↦
      if hm : mask i = true then
        if (child i hm).label = targetLbl then none
        else some (eraseLabel targetLbl (child i hm))
      else none

@[simp]
private lemma label_eraseLabel {k l : ℕ} (targetLbl : ℕ) {b : Bool} (t : ParitySlotTree k l b) :
    (eraseLabel targetLbl t).label = t.label := by
  cases t; rfl

@[simp]
private lemma slot_eraseLabel {k l : ℕ} (targetLbl : ℕ) {b : Bool} (t : ParitySlotTree k l b)
    (i : Fin (if b then k else l)) :
    (eraseLabel targetLbl t).slot i =
      match t.slot i with
      | none => none
      | some c => if c.label = targetLbl then none else some (eraseLabel targetLbl c) := by
  rcases t with ⟨lbl, mask, child⟩
  simp only [eraseLabel, slot_mkSlots, slot_node]
  by_cases hm : mask i = true <;> simp [hm]

private lemma eraseLabel_of_not_mem {k l : ℕ} (targetLbl : ℕ) :
    ∀ {b : Bool} (t : ParitySlotTree k l b), targetLbl ∉ t.labelsList →
      eraseLabel targetLbl t = t
  | _, .node lbl mask child, hnot => by
    refine ext (by simp) fun i ↦ ?_
    rw [slot_eraseLabel, slot_node]
    by_cases hm : mask i = true
    · have hnotc : targetLbl ∉ (child i hm).labelsList := fun hv ↦
        hnot (mem_labelsList_iff.mpr (Or.inr ⟨i, child i hm, by simp [hm], hv⟩))
      have hne : (child i hm).label ≠ targetLbl := fun heq ↦
        hnotc (heq ▸ label_mem_labelsList _)
      simp [hm, hne, eraseLabel_of_not_mem targetLbl (child i hm) hnotc]
    · simp [hm]

private lemma eraseLabel_insertAtEmptySlot {k l : ℕ} {b targetOdd : Bool}
    (t : ParitySlotTree k l b) {newLbl : ℕ} (hnot : newLbl ∉ t.labelsList)
    (s : t.EmptySlot targetOdd) :
    eraseLabel newLbl (t.insertAtEmptySlot newLbl s) = t := by
  induction s with
  | @here b' _ lbl mask child _ i hm =>
    rw [insertAtEmptySlot_here_def]
    refine ext (by simp) fun j ↦ ?_
    rw [slot_eraseLabel, slot_mkSlots]
    by_cases hji : j = i
    · subst hji; simp [hm]
    · rw [Function.update_of_ne hji, slot_node]
      by_cases hmj : mask j = true
      · have hnotc : newLbl ∉ (child j hmj).labelsList := fun hv ↦
          hnot (mem_labelsList_iff.mpr (Or.inr ⟨j, child j hmj, by simp [hmj], hv⟩))
        have hne : (child j hmj).label ≠ newLbl := fun heq ↦
          hnotc (heq ▸ label_mem_labelsList _)
        simp [hmj, hne, eraseLabel_of_not_mem newLbl (child j hmj) hnotc]
      · simp [hmj]
  | @there b' _ lbl mask child i hm s' ih =>
    have hnotc : newLbl ∉ (child i hm).labelsList := fun hv ↦
      hnot (mem_labelsList_iff.mpr (Or.inr ⟨i, child i hm, by simp [hm], hv⟩))
    rw [insertAtEmptySlot_there_def]
    refine ext (by simp) fun j ↦ ?_
    rw [slot_eraseLabel, slot_mkSlots]
    by_cases hji : j = i
    · subst hji
      have hne : (child j hm).label ≠ newLbl := fun heq ↦
        hnotc (heq ▸ label_mem_labelsList _)
      simp [hm, hne, ih hnotc]
    · rw [Function.update_of_ne hji, slot_node]
      by_cases hmj : mask j = true
      · have hnotj : newLbl ∉ (child j hmj).labelsList := fun hv ↦
          hnot (mem_labelsList_iff.mpr (Or.inr ⟨j, child j hmj, by simp [hmj], hv⟩))
        have hnej : (child j hmj).label ≠ newLbl := fun heq ↦
          hnotj (heq ▸ label_mem_labelsList _)
        simp [hmj, hnej, eraseLabel_of_not_mem newLbl (child j hmj) hnotj]
      · simp [hmj]

private lemma mem_labelsList_insertAtEmptySlot {k l : ℕ} {b targetOdd : Bool}
    (t : ParitySlotTree k l b) (newLbl : ℕ) (s : t.EmptySlot targetOdd) :
    newLbl ∈ (t.insertAtEmptySlot newLbl s).labelsList :=
  (labelsList_insertAtEmptySlot_perm t newLbl s).mem_iff.mpr List.mem_cons_self

private lemma insertAtEmptySlot_injective {k l : ℕ} {b b₁ b₂ : Bool}
    {t : ParitySlotTree k l b} {newLbl : ℕ} (hnot : newLbl ∉ t.labelsList)
    {s₁ : t.EmptySlot b₁} {s₂ : t.EmptySlot b₂}
    (heq : t.insertAtEmptySlot newLbl s₁ = t.insertAtEmptySlot newLbl s₂) :
    b₁ = b₂ ∧ HEq s₁ s₂ := by
  induction s₁ with
  | @here b' b₁ lbl mask child hb₁ i₁ hm₁ =>
    cases s₂ with
    | here hb₂ i₂ hm₂ =>
      have hbv : b₁ = b₂ := hb₁.symm.trans hb₂
      subst hbv
      refine ⟨rfl, heq_of_eq ?_⟩
      have hi : i₁ = i₂ := by
        by_contra hne
        have hs := congrArg (fun x ↦ x.slot i₁) heq
        simp [insertAtEmptySlot_here_def, hne, hm₁] at hs
      subst hi; rfl
    | there i₂ hm₂ s₂' =>
      exfalso
      have hne : i₁ ≠ i₂ := fun h ↦ by subst h; simp [hm₁] at hm₂
      have hs := congrArg (fun x ↦ x.slot i₁) heq
      simp [insertAtEmptySlot_here_def, insertAtEmptySlot_there_def, hne, hm₁] at hs
  | @there b' b₁ lbl mask child i₁ hm₁ s₁' ih =>
    cases s₂ with
    | here hb₂ i₂ hm₂ =>
      exfalso
      have hne : i₂ ≠ i₁ := fun h ↦ by subst h; simp [hm₁] at hm₂
      have hs := congrArg (fun x ↦ x.slot i₂) heq
      simp [insertAtEmptySlot_here_def, insertAtEmptySlot_there_def, hne, hm₂] at hs
    | there i₂ hm₂ s₂' =>
      have hnot₁ : newLbl ∉ (child i₁ hm₁).labelsList := fun hv ↦
        hnot (mem_labelsList_iff.mpr (Or.inr ⟨i₁, child i₁ hm₁, by simp [hm₁], hv⟩))
      have hi : i₁ = i₂ := by
        by_contra hne
        have hs := congrArg (fun x ↦ x.slot i₁) heq
        simp only [insertAtEmptySlot_there_def, slot_mkSlots, Function.update_self,
          Function.update_of_ne hne, slot_node, hm₁, ↓reduceDIte, Option.some.injEq] at hs
        have hmem := mem_labelsList_insertAtEmptySlot (child i₁ hm₁) newLbl s₁'
        rw [hs] at hmem
        exact hnot₁ hmem
      subst hi
      have hs := congrArg (fun x ↦ x.slot i₁) heq
      simp only [insertAtEmptySlot_there_def, slot_mkSlots, Function.update_self,
        Option.some.injEq] at hs
      obtain ⟨hbv, hss⟩ := ih hnot₁ hs
      subst hbv
      exact ⟨rfl, heq_of_eq (congrArg (EmptySlot.there i₁ hm₁) (eq_of_heq hss))⟩

private def findFin : {m : ℕ} → {P : Fin m → Prop} → [DecidablePred P] →
    (∃ i, P i) → { i : Fin m // P i }
  | 0, _, _, h => False.elim (by rcases h with ⟨i, _⟩; exact i.elim0)
  | _ + 1, P, _, h =>
    if h0 : P 0 then ⟨0, h0⟩
    else
      let ⟨j, hj⟩ := findFin (P := fun j ↦ P j.succ) (by
        rcases h with ⟨i, hi⟩
        exact Fin.cases (fun h0' ↦ absurd h0' h0) (fun j hj ↦ ⟨j, hj⟩) i hi)
      ⟨j.succ, hj⟩

private def insertAtSum {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) (newLbl : ℕ) :
    t.EmptySlot true ⊕ t.EmptySlot false → ParitySlotTree k l b
  | Sum.inl s₀ => t.insertAtEmptySlot newLbl s₀
  | Sum.inr s₀ => t.insertAtEmptySlot newLbl s₀

@[simp]
private lemma insertAtSum_inl {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) (newLbl : ℕ)
    (s₀ : t.EmptySlot true) :
    insertAtSum t newLbl (Sum.inl s₀) = t.insertAtEmptySlot newLbl s₀ := rfl

@[simp]
private lemma insertAtSum_inr {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) (newLbl : ℕ)
    (s₀ : t.EmptySlot false) :
    insertAtSum t newLbl (Sum.inr s₀) = t.insertAtEmptySlot newLbl s₀ := rfl

/-- Deterministically extract the unique leaf labelled `targetLbl` from `t` (when `t.label ≠
targetLbl`, `targetLbl ∈ t.labelsList`, `t.labelsList.Nodup`, `t.IsIncreasing`, and all labels are
at most `targetLbl`), returning the empty slot in `eraseLabel targetLbl t` whose re-insertion
recovers `t`. -/
private def extractMaxLeaf {k l : ℕ} (targetLbl : ℕ) :
    {b : Bool} → (t : ParitySlotTree k l b) →
      t.label ≠ targetLbl → targetLbl ∈ t.labelsList → t.labelsList.Nodup →
      t.IsIncreasing → (∀ v ∈ t.labelsList, v ≤ targetLbl) →
      { s : (eraseLabel targetLbl t).EmptySlot true ⊕ (eraseLabel targetLbl t).EmptySlot false //
        insertAtSum (eraseLabel targetLbl t) targetLbl s = t }
  | b, .node lbl mask child, hne, hmem, hnd, hinc, hmax => by
    let P : Fin (if b then k else l) → Prop :=
      fun i ↦ ∃ hm : mask i = true, targetLbl ∈ (child i hm).labelsList
    have hex : ∃ i, P i := by
      rcases mem_labelsList_iff.mp hmem with heq | ⟨i, c, hc, hv⟩
      · exact absurd heq.symm hne
      · simp only [slot_node] at hc
        split at hc
        · rename_i hm
          simp only [Option.some.injEq] at hc; subst hc
          exact ⟨i, hm, hv⟩
        · simp at hc
    have decP : DecidablePred P := fun i ↦
      if hm : mask i = true then
        decidable_of_iff (targetLbl ∈ (child i hm).labelsList) ⟨fun h ↦ ⟨hm, h⟩, fun ⟨_, h⟩ ↦ h⟩
      else isFalse fun ⟨hm', _⟩ ↦ hm hm'
    let idx := @findFin _ P decP hex
    let i := idx.1
    have hm : mask i = true := by obtain ⟨hm', _⟩ := idx.2; exact hm'
    have hmemi : targetLbl ∈ (child i hm).labelsList := by obtain ⟨_, hv⟩ := idx.2; exact hv
    have hother_not_mem : ∀ (j : Fin (if b then k else l)) (hmj : mask j = true),
        j ≠ i → targetLbl ∉ (child j hmj).labelsList := by
      intro j hmj hji hvj
      rw [labelsList_node, List.nodup_cons] at hnd
      let g : Fin (if b then k else l) → List ℕ :=
        fun r ↦ if h : mask r = true then (child r h).labelsList else []
      have hdisj : ∀ {xs : List (Fin (if b then k else l))},
          (xs.flatMap g).Nodup → xs.Nodup → j ∈ xs → i ∈ xs →
          List.Disjoint (g j) (g i) := by
        intro xs hnd_xs hxs hjx hix
        induction xs with
        | nil => cases hjx
        | cons a xs ihx =>
          rw [List.flatMap_cons, List.nodup_append] at hnd_xs
          rw [List.nodup_cons] at hxs
          rcases List.mem_cons.mp hjx with rfl | hjx'
          · rcases List.mem_cons.mp hix with rfl | hix'
            · exact absurd rfl hji
            · exact fun v hv1 hv2 ↦ hnd_xs.2.2 v hv1 v (List.mem_flatMap.mpr ⟨i, hix', hv2⟩) rfl
          · rcases List.mem_cons.mp hix with rfl | hix'
            · exact fun v hv1 hv2 ↦ hnd_xs.2.2 v hv2 v (List.mem_flatMap.mpr ⟨j, hjx', hv1⟩) rfl
            · exact ihx hnd_xs.2.1 hxs.2 hjx' hix'
      exact hdisj hnd.2 (List.nodup_finRange _) (List.mem_finRange j) (List.mem_finRange i)
        (by simpa [g, hmj] using hvj) (by simpa [g, hm] using hmemi)
    have update_eraseLabel_eq : ∀ c' : ParitySlotTree k l (!b), c' = child i hm →
        mkSlots (eraseLabel targetLbl (node lbl mask child)).label
          (Function.update (eraseLabel targetLbl (node lbl mask child)).slot i (some c')) =
          node lbl mask child := fun c' hc' ↦ by
      subst hc'
      refine ext (by simp) fun j ↦ ?_
      rw [slot_mkSlots]
      by_cases hji : j = i
      · subst hji; simp [hm]
      · rw [Function.update_of_ne hji, slot_eraseLabel, slot_node]
        by_cases hmj : mask j = true
        · have hnotj := hother_not_mem j hmj hji
          have hnej : (child j hmj).label ≠ targetLbl := fun heq ↦
            hnotj (heq ▸ label_mem_labelsList _)
          simp [hmj, hnej, eraseLabel_of_not_mem targetLbl (child j hmj) hnotj]
        · simp [hmj]
    by_cases hclbl : (child i hm).label = targetLbl
    · have hleaf : mkSlots targetLbl (fun _ ↦ none) = child i hm := by
        refine ext (by simp [hclbl]) fun r ↦ ?_
        rw [slot_mkSlots]
        cases hsr : (child i hm).slot r with
        | none => rfl
        | some cr =>
          have hlt := label_lt_of_isIncreasing_of_mem_child (hinc i hm).2 hsr
            (label_mem_labelsList cr)
          have hle := hmax cr.label (mem_labelsList_iff.mpr
            (Or.inr ⟨i, child i hm, by simp [hm],
              mem_labelsList_iff.mpr (Or.inr ⟨r, cr, hsr, label_mem_labelsList cr⟩)⟩))
          omega
      have hsloti : (eraseLabel targetLbl (node lbl mask child)).slot i = none := by
        simp [hm, hclbl]
      cases b with
      | false =>
        exact ⟨Sum.inr (emptySlotOfSlotNone _ rfl i hsloti), by
          rw [insertAtSum_inr, insertAtEmptySlot_ofSlotNone]
          exact update_eraseLabel_eq _ hleaf⟩
      | true =>
        exact ⟨Sum.inl (emptySlotOfSlotNone _ rfl i hsloti), by
          rw [insertAtSum_inl, insertAtEmptySlot_ofSlotNone]
          exact update_eraseLabel_eq _ hleaf⟩
    · have hnd_i : (child i hm).labelsList.Nodup := by
        rw [labelsList_node, List.nodup_cons] at hnd
        simpa [hm] using (List.nodup_flatMap.mp hnd.2).1 i (List.mem_finRange i)
      have hmax_i : ∀ v ∈ (child i hm).labelsList, v ≤ targetLbl := fun v hv ↦
        hmax v (mem_labelsList_iff.mpr (Or.inr ⟨i, child i hm, by simp [hm], hv⟩))
      let ⟨s', hs'⟩ := extractMaxLeaf targetLbl (child i hm) hclbl hmemi hnd_i (hinc i hm).2 hmax_i
      have hsloti : (eraseLabel targetLbl (node lbl mask child)).slot i =
          some (eraseLabel targetLbl (child i hm)) := by simp [hm, hclbl]
      rcases s' with s₀ | s₀
      · exact ⟨Sum.inl (emptySlotOfSlotSome _ i hsloti s₀), by
          rw [insertAtSum_inl, insertAtEmptySlot_ofSlotSome]
          exact update_eraseLabel_eq _ (by simpa using hs')⟩
      · exact ⟨Sum.inr (emptySlotOfSlotSome _ i hsloti s₀), by
          rw [insertAtSum_inr, insertAtEmptySlot_ofSlotSome]
          exact update_eraseLabel_eq _ (by simpa using hs')⟩

end ParitySlotTree

/-! ### Arity-parity tree leaf insertion, equivalence, and derivative sum identity -/

private lemma range_one_succ_perm (n : ℕ) :
    ((n + 1) :: List.range' 1 n).Perm (List.range' 1 (n + 1)) := by
  have hr : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
    simpa [Nat.add_comm] using (List.range'_concat (s := 1) (n := n) (step := 1))
  rw [hr]
  exact (List.perm_append_singleton (n + 1) (List.range' 1 n)).symm

/-- Insert the new maximum label `n + 1` at an odd-parent or even-parent empty slot of
`T : ArityParityTree k l n`, producing a tree in `ArityParityTree k l (n + 1)`. -/
def insertArityParityTree {k l n : ℕ} (T : ArityParityTree k l n)
    (s : T.1.EmptySlot true ⊕ T.1.EmptySlot false) : ArityParityTree k l (n + 1) :=
  let hlt : ∀ v ∈ T.1.labelsList, v < n + 1 := fun v hv ↦ by
    rcases List.mem_range'.mp (T.2.2.mem_iff.mp hv) with ⟨j, hj, rfl⟩; omega
  match s with
  | Sum.inl s₀ =>
    ⟨T.1.insertAtEmptySlot (n + 1) s₀,
      ParitySlotTree.isIncreasing_insertAtEmptySlot T.2.1 hlt s₀,
      (ParitySlotTree.labelsList_insertAtEmptySlot_perm T.1 (n + 1) s₀).trans
        ((T.2.2.cons (n + 1)).trans (range_one_succ_perm n))⟩
  | Sum.inr s₀ =>
    ⟨T.1.insertAtEmptySlot (n + 1) s₀,
      ParitySlotTree.isIncreasing_insertAtEmptySlot T.2.1 hlt s₀,
      (ParitySlotTree.labelsList_insertAtEmptySlot_perm T.1 (n + 1) s₀).trans
        ((T.2.2.cons (n + 1)).trans (range_one_succ_perm n))⟩

/-- Definitional unfolding of `insertArityParityTree`. -/
theorem insertArityParityTree_def {k l n : ℕ} (T : ArityParityTree k l n)
    (s : T.1.EmptySlot true ⊕ T.1.EmptySlot false) :
    (insertArityParityTree T s).1 =
      match s with
      | Sum.inl s₀ => T.1.insertAtEmptySlot (n + 1) s₀
      | Sum.inr s₀ => T.1.insertAtEmptySlot (n + 1) s₀ := by
  cases s <;> rfl

@[simp, grind =]
theorem val_insertArityParityTree_inl {k l n : ℕ} (T : ArityParityTree k l n)
    (s : T.1.EmptySlot true) :
    (insertArityParityTree T (Sum.inl s)).1 = T.1.insertAtEmptySlot (n + 1) s := by
  rfl

@[simp, grind =]
theorem val_insertArityParityTree_inr {k l n : ℕ} (T : ArityParityTree k l n)
    (s : T.1.EmptySlot false) :
    (insertArityParityTree T (Sum.inr s)).1 = T.1.insertAtEmptySlot (n + 1) s := by
  rfl

private lemma isIncreasing_of_insertAtEmptySlot {k l : ℕ} {b₀ tb : Bool}
    {u : ParitySlotTree k l b₀} {newLbl : ℕ} (su : u.EmptySlot tb)
    (hiu : (u.insertAtEmptySlot newLbl su).IsIncreasing) : u.IsIncreasing := by
  induction su with
  | @here b' _ lbl mask child _ i hm =>
    rw [ParitySlotTree.insertAtEmptySlot_here_def, ParitySlotTree.isIncreasing_mkSlots] at hiu
    rw [ParitySlotTree.isIncreasing_node]
    intro j hmj
    have hji : j ≠ i := fun h ↦ by subst h; simp [hm] at hmj
    exact hiu j (child j hmj) (by simp [hji, hmj])
  | @there b' _ lbl mask child i hm su' ih =>
    rw [ParitySlotTree.insertAtEmptySlot_there_def, ParitySlotTree.isIncreasing_mkSlots] at hiu
    rw [ParitySlotTree.isIncreasing_node]
    intro j hmj
    by_cases hji : j = i
    · subst hji
      have hij := hiu j ((child j hm).insertAtEmptySlot newLbl su') (by simp)
      exact ⟨by simpa using hij.1, ih hij.2⟩
    · exact hiu j (child j hmj) (by simp [hji, hmj])

private def extractArityParityTree {k l n : ℕ} (hn : 1 ≤ n)
    (T' : ArityParityTree k l (n + 1)) :
    { p : (T : ArityParityTree k l n) × (T.1.EmptySlot true ⊕ T.1.EmptySlot false) //
      insertArityParityTree p.1 p.2 = T' } :=
  have hne : T'.1.label ≠ n + 1 := by rw [T'.label_eq_one]; omega
  have hmem : n + 1 ∈ T'.1.labelsList :=
    T'.2.2.mem_iff.mpr (List.mem_range'.mpr ⟨n, by omega, by omega⟩)
  have hnd : T'.1.labelsList.Nodup :=
    T'.2.2.nodup_iff.mpr (List.nodup_range' (s := 1) (n := n + 1))
  have hmax : ∀ v ∈ T'.1.labelsList, v ≤ n + 1 := fun v hv ↦ by
    rcases List.mem_range'.mp (T'.2.2.mem_iff.mp hv) with ⟨j, hj, rfl⟩; omega
  let extracted := ParitySlotTree.extractMaxLeaf (n + 1) T'.1 hne hmem hnd T'.2.1 hmax
  let t₀ := ParitySlotTree.eraseLabel (n + 1) T'.1
  have ht₀_inc : t₀.IsIncreasing := by
    have hinc' : (ParitySlotTree.insertAtSum t₀ (n + 1) extracted.1).IsIncreasing := by
      rw [extracted.2]; exact T'.2.1
    rcases hs : extracted.1 with s₀ | s₀
    · rw [hs, ParitySlotTree.insertAtSum_inl] at hinc'
      exact isIncreasing_of_insertAtEmptySlot s₀ hinc'
    · rw [hs, ParitySlotTree.insertAtSum_inr] at hinc'
      exact isIncreasing_of_insertAtEmptySlot s₀ hinc'
  have ht₀_perm : t₀.labelsList.Perm (List.range' 1 n) := by
    have hperm' : (ParitySlotTree.insertAtSum t₀ (n + 1) extracted.1).labelsList.Perm
        ((n + 1) :: List.range' 1 n) := by
      rw [extracted.2]; exact T'.2.2.trans (range_one_succ_perm n).symm
    rcases hs : extracted.1 with s₀ | s₀
    · rw [hs, ParitySlotTree.insertAtSum_inl] at hperm'
      exact ((ParitySlotTree.labelsList_insertAtEmptySlot_perm t₀ (n + 1) s₀).symm.trans
        hperm').cons_inv
    · rw [hs, ParitySlotTree.insertAtSum_inr] at hperm'
      exact ((ParitySlotTree.labelsList_insertAtEmptySlot_perm t₀ (n + 1) s₀).symm.trans
        hperm').cons_inv
  ⟨⟨⟨t₀, ht₀_inc, ht₀_perm⟩, extracted.1⟩, by
    ext1
    have hre := extracted.2
    rcases hs : extracted.1 with s₀ | s₀
    · rw [val_insertArityParityTree_inl]; rw [hs, ParitySlotTree.insertAtSum_inl] at hre; exact hre
    · rw [val_insertArityParityTree_inr]; rw [hs, ParitySlotTree.insertAtSum_inr] at hre; exact hre⟩

private lemma insertArityParityTree_injective {k l n : ℕ} :
    Function.Injective
      (fun p : (T : ArityParityTree k l n) × (T.1.EmptySlot true ⊕ T.1.EmptySlot false) ↦
        insertArityParityTree p.1 p.2) := by
  rintro ⟨T₁, s₁⟩ ⟨T₂, s₂⟩ heq
  have hval : ParitySlotTree.insertAtSum T₁.1 (n + 1) s₁ =
      ParitySlotTree.insertAtSum T₂.1 (n + 1) s₂ := by
    have hv := congrArg Subtype.val heq
    rcases s₁ with s₁₀ | s₁₀ <;> rcases s₂ with s₂₀ | s₂₀ <;>
      simpa [val_insertArityParityTree_inl, val_insertArityParityTree_inr] using hv
  have hnot₁ : n + 1 ∉ T₁.1.labelsList := fun hv ↦ by
    rcases List.mem_range'.mp (T₁.2.2.mem_iff.mp hv) with ⟨j, hj, hjeq⟩; omega
  have hnot₂ : n + 1 ∉ T₂.1.labelsList := fun hv ↦ by
    rcases List.mem_range'.mp (T₂.2.2.mem_iff.mp hv) with ⟨j, hj, hjeq⟩; omega
  have ht_eq : T₁.1 = T₂.1 := by
    have he := congrArg (ParitySlotTree.eraseLabel (n + 1)) hval
    have hl : ParitySlotTree.eraseLabel (n + 1) (ParitySlotTree.insertAtSum T₁.1 (n + 1) s₁) =
        T₁.1 := by
      rcases s₁ with s₁₀ | s₁₀ <;>
        exact ParitySlotTree.eraseLabel_insertAtEmptySlot T₁.1 hnot₁ s₁₀
    have hr : ParitySlotTree.eraseLabel (n + 1) (ParitySlotTree.insertAtSum T₂.1 (n + 1) s₂) =
        T₂.1 := by
      rcases s₂ with s₂₀ | s₂₀ <;>
        exact ParitySlotTree.eraseLabel_insertAtEmptySlot T₂.1 hnot₂ s₂₀
    rwa [hl, hr] at he
  have hT_eq : T₁ = T₂ := Subtype.ext ht_eq
  subst hT_eq
  refine Sigma.ext rfl (heq_of_eq ?_)
  rcases s₁ with s₁₀ | s₁₀ <;> rcases s₂ with s₂₀ | s₂₀
  · exact congrArg Sum.inl (eq_of_heq (ParitySlotTree.insertAtEmptySlot_injective hnot₁ hval).2)
  · exact absurd (ParitySlotTree.insertAtEmptySlot_injective hnot₁ hval).1 Bool.noConfusion
  · exact absurd (ParitySlotTree.insertAtEmptySlot_injective hnot₁ hval).1 Bool.noConfusion
  · exact congrArg Sum.inr (eq_of_heq (ParitySlotTree.insertAtEmptySlot_injective hnot₁ hval).2)

/-- Two-sided equivalence between pairs `(T, s)` (with `T` of size `n ≥ 1` and `s` an empty slot of
`T`) and `(k, l)`-arity-parity trees of size `n + 1`, proved via unique maximum-label leaf
extraction. -/
def emptySlotInsertEquiv (k l n : ℕ) (hn : 1 ≤ n) :
    (T : ArityParityTree k l n) × (T.1.EmptySlot true ⊕ T.1.EmptySlot false) ≃
      ArityParityTree k l (n + 1) where
  toFun p := insertArityParityTree p.1 p.2
  invFun T' := (extractArityParityTree hn T').1
  left_inv _ := insertArityParityTree_injective (extractArityParityTree hn _).2
  right_inv T' := (extractArityParityTree hn T').2

@[simp, grind =]
theorem emptySlotInsertEquiv_apply {k l n : ℕ} (hn : 1 ≤ n)
    (p : (T : ArityParityTree k l n) × (T.1.EmptySlot true ⊕ T.1.EmptySlot false)) :
    emptySlotInsertEquiv k l n hn p = insertArityParityTree p.1 p.2 := by
  rfl

/-- Summing the weights of all single-leaf insertions into `T` equals applying the differential
operator $\Delta^{\langle k + 1, l + 1 \rangle}$ to the weight of `T`. -/
theorem sum_weight_insertArityParityTree {R : Type*} [CommSemiring R] {k l n : ℕ}
    (T : ArityParityTree k l n) :
    (∑ s : T.1.EmptySlot true ⊕ T.1.EmptySlot false, (insertArityParityTree T s).weight R) =
      deltaOp R (k + 1) (l + 1) (T.weight R) := by
  rw [Fintype.sum_sum_type]
  have hinl : (∑ s : T.1.EmptySlot true, (insertArityParityTree T (Sum.inl s)).weight R) =
      (T.1.emptyOddSlots : MvPolynomial (Fin 2) R) *
        (MvPolynomial.X 0 ^ (T.1.emptyOddSlots - 1) *
          MvPolynomial.X 1 ^ (T.1.emptyEvenSlots + l)) := by
    have hconst : ∀ s : T.1.EmptySlot true,
        (insertArityParityTree T (Sum.inl s)).weight R =
          MvPolynomial.X 0 ^ (T.1.emptyOddSlots - 1) *
            MvPolynomial.X 1 ^ (T.1.emptyEvenSlots + l) := fun s ↦ by
      simp [ArityParityTree.weight_apply]
    rw [Finset.sum_congr rfl fun s _ ↦ hconst s]
    simp [nsmul_eq_mul]
  have hinr : (∑ s : T.1.EmptySlot false, (insertArityParityTree T (Sum.inr s)).weight R) =
      (T.1.emptyEvenSlots : MvPolynomial (Fin 2) R) *
        (MvPolynomial.X 0 ^ (T.1.emptyOddSlots + k) *
          MvPolynomial.X 1 ^ (T.1.emptyEvenSlots - 1)) := by
    have hconst : ∀ s : T.1.EmptySlot false,
        (insertArityParityTree T (Sum.inr s)).weight R =
          MvPolynomial.X 0 ^ (T.1.emptyOddSlots + k) *
            MvPolynomial.X 1 ^ (T.1.emptyEvenSlots - 1) := fun s ↦ by
      simp [ArityParityTree.weight_apply]
    rw [Finset.sum_congr rfl fun s _ ↦ hconst s]
    simp [nsmul_eq_mul]
  rw [hinl, hinr, ArityParityTree.weight_apply, deltaOp_apply]
  simp only [Nat.add_sub_cancel, Derivation.leibniz, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_one,
    add_zero, zero_add, smul_eq_mul, pow_add]
  ring

/-! ### Combinatorial interpretation of the generalised hyperbolic polynomials -/

/-- For all `k, l : ℕ` and `1 ≤ n`, the `(k + 1, l + 1)`-hyperbolic polynomial equals the sum of
monomial weights over all `(k, l)`-arity-parity trees of size `n`. -/
theorem genHypPoly_succ_succ_eq_sum_weight {R : Type*} [CommSemiring R] (k l : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    genHypPoly R (k + 1) (l + 1) n = ∑ T : ArityParityTree k l n, T.weight R := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [genHypPoly_one, Nat.add_sub_cancel, Fintype.sum_unique]
    change MvPolynomial.X 1 ^ l = (ArityParityTree.rootSingleton k l).weight R
    rw [ArityParityTree.weight_apply, ArityParityTree.rootSingleton_def]
    simp
  | succ m hm ih =>
    rw [genHypPoly_succ, ih, map_sum]
    have hstep : (∑ T : ArityParityTree k l m, deltaOp R (k + 1) (l + 1) (T.weight R)) =
        ∑ p : (T : ArityParityTree k l m) × (T.1.EmptySlot true ⊕ T.1.EmptySlot false),
          (emptySlotInsertEquiv k l m hm p).weight R := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun T _ ↦ (sum_weight_insertArityParityTree T).symm
    rw [hstep]
    exact Fintype.sum_equiv (emptySlotInsertEquiv k l m hm) _ _ fun _ ↦ rfl

private lemma genHypPoly_eq_succ_pred {R : Type*} [CommSemiring R] (p q n : ℕ) :
    genHypPoly R p q n = genHypPoly R (p - 1 + 1) (q - 1 + 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genHypPoly_succ, genHypPoly_succ, ih, deltaOp_apply, deltaOp_apply,
      Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- Combinatorial formula for the generalised hyperbolic polynomials: for all `p, q : ℕ` (including
the main regime `2 ≤ p, 2 ≤ q` as well as boundary parameters) and `1 ≤ n`,
$X_n^{\langle p, q \rangle}(x, y) = \sum_{T \in \mathcal{T}_n^{\langle p - 1, q - 1 \rangle}}
\mathrm{wt}(T)$. -/
theorem genHypPoly_eq_sum_weight {R : Type*} [CommSemiring R] (p q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    genHypPoly R p q n = ∑ T : ArityParityTree (p - 1) (q - 1) n, T.weight R := by
  rw [genHypPoly_eq_succ_pred p q n]
  exact genHypPoly_succ_succ_eq_sum_weight (p - 1) (q - 1) hn

/-- Explicit bivariate expansion $X_3^{\langle 3, 4 \rangle}(x, y) = 6 x^4 y + 6 x y^5$. -/
theorem genHypPoly_three_four_three {R : Type*} [CommSemiring R] :
    genHypPoly R 3 4 3 =
      6 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 +
        6 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 5 := by
  rw [genHypPoly_three (by decide : 2 ≤ 3) (by decide : 3 ≤ 4)]
  norm_num
  ring

/-- There are `12` increasing `(2, 3)`-arity-parity trees of size `3`
($|\mathcal{T}_3^{\langle 2, 3 \rangle}| = 12$). -/
theorem card_arityParityTree_two_three_three :
    Fintype.card (ArityParityTree 2 3 3) = 12 := by
  have heval := congrArg (MvPolynomial.aeval ![(1 : ℕ), 1])
    (genHypPoly_eq_sum_weight (R := ℕ) 3 4 (n := 3) (by decide))
  rw [genHypPoly_three_four_three, map_sum] at heval
  have hrhs : (∑ x : ArityParityTree 2 3 3, MvPolynomial.aeval ![(1 : ℕ), 1] (x.weight ℕ)) =
      Fintype.card (ArityParityTree 2 3 3) := by simp
  have hlhs : MvPolynomial.aeval ![(1 : ℕ), 1]
      (6 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 +
        6 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 5 : MvPolynomial (Fin 2) ℕ) = 12 := by simp
  exact (hrhs.symm.trans heval.symm).trans hlhs

/-! ### Specialisations at `(1, 0)` and `(0, 1)` for even-full and odd-full trees -/

/-- Evaluating $X_n^{\langle k + 1, l + 1 \rangle}$ at $(1, 0)$ for $1 \le n$ counts the subclass
$\mathcal{C}_n^{\langle k, l \rangle}$ of even-full $(k, l)$-arity-parity trees of size $n$. -/
theorem eval_one_zero_genHypPoly {R : Type*} [CommSemiring R] (k l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.aeval ![(1 : R), 0] (genHypPoly R (k + 1) (l + 1) n) =
      (Fintype.card (EvenFullTree k l n) : R) := by
  rw [genHypPoly_succ_succ_eq_sum_weight k l hn, map_sum]
  simp only [ArityParityTree.eval_one_zero_weight]
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h : T.1.IsEvenFull <;> simp [h]

/-- Evaluating $X_n^{\langle k + 1, l + 1 \rangle}$ at $(0, 1)$ for all $n \ge 0$ counts the
subclass $\mathcal{S}_n^{\langle k, l \rangle}$ of odd-full $(k, l)$-arity-parity trees of size
$n$. -/
theorem eval_zero_one_genHypPoly {R : Type*} [CommSemiring R] (k l n : ℕ) :
    MvPolynomial.aeval ![(0 : R), 1] (genHypPoly R (k + 1) (l + 1) n) =
      (Fintype.card (OddFullTree k l n) : R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [genHypPoly_succ_succ_eq_sum_weight k l hn, map_sum]
    simp only [ArityParityTree.eval_zero_one_weight]
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h : T.1.IsOddFull <;> simp [h]

/-- When $1 \le q$, $1 \le n$, and $q \nmid n$, the evaluation $X_n^{\langle p, q \rangle}(1, 0)$
vanishes. -/
theorem eval_one_zero_genHypPoly_of_not_dvd {R : Type*} [CommSemiring R] (p : ℕ) {q n : ℕ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hdvd : ¬ q ∣ n) :
    MvPolynomial.aeval ![(1 : R), 0] (genHypPoly R p q n) = 0 := by
  rw [genHypPoly_eq_succ_pred p q n, eval_one_zero_genHypPoly (p - 1) (q - 1) hn]
  have hempty : IsEmpty (EvenFullTree (p - 1) (q - 1) n) :=
    ⟨fun T ↦ hdvd (by simpa [Nat.sub_add_cancel hq] using T.dvd_size)⟩
  simp

/-- When $1 \le p$ and $n \not\equiv 1 \pmod p$, the evaluation $X_n^{\langle p, q \rangle}(0, 1)$
vanishes. -/
theorem eval_zero_one_genHypPoly_of_not_mod {R : Type*} [CommSemiring R] {p : ℕ} (hp : 1 ≤ p)
    (q n : ℕ) (hmod : ¬ n ≡ 1 [MOD p]) :
    MvPolynomial.aeval ![(0 : R), 1] (genHypPoly R p q n) = 0 := by
  rw [genHypPoly_eq_succ_pred p q n, eval_zero_one_genHypPoly (p - 1) (q - 1) n]
  have hempty : IsEmpty (OddFullTree (p - 1) (q - 1) n) :=
    ⟨fun T ↦ hmod (by simpa [Nat.sub_add_cancel hp] using T.mod_size)⟩
  simp

/-! ### Diagonal multifactorial enumeration, unary trees (`p = q = 2`), and binary trees
(`p = q = 3`) -/

/-- Every `(k, k)`-arity-parity tree of size `n` (with `1 ≤ k`) has `1 + (k - 1) * n` total empty
child slots. -/
theorem total_emptySlots_diag {k n : ℕ} (hk : 1 ≤ k) (T : ArityParityTree k k n) :
    T.1.emptyOddSlots + T.1.emptyEvenSlots = 1 + (k - 1) * n := by
  have hodd : T.1.emptyOddSlots + T.1.evenCount = k * T.1.oddCount + 1 := by
    simpa using T.1.emptyOddSlots_add_evenCount
  have heven : T.1.emptyEvenSlots + T.1.oddCount = k * T.1.evenCount := by
    simpa using T.1.emptyEvenSlots_add_oddCount
  have hsum : T.1.oddCount + T.1.evenCount = n := by
    rw [T.1.oddCount_add_evenCount, T.size_eq]
  have htot : T.1.emptyOddSlots + T.1.emptyEvenSlots + n = k * n + 1 := by
    calc
      T.1.emptyOddSlots + T.1.emptyEvenSlots + n =
          (T.1.emptyOddSlots + T.1.evenCount) + (T.1.emptyEvenSlots + T.1.oddCount) := by omega
      _ = k * (T.1.oddCount + T.1.evenCount) + 1 := by linarith
      _ = k * n + 1 := by rw [hsum]
  have hkmul : k * n = (k - 1) * n + n := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    ring
  omega

/-- For `2 ≤ p` and `1 ≤ n`, the number of increasing `(p - 1)`-ary trees of size `n` is the
multifactorial $\prod_{j = 0}^{n - 1} (1 + (p - 2) j)$. -/
theorem card_arityParityTree_diag {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ArityParityTree (p - 1) (p - 1) n) =
      ∏ j ∈ Finset.range n, (1 + (p - 2) * j) := by
  have hk : 1 ≤ p - 1 := by omega
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Fintype.card_congr (emptySlotInsertEquiv (p - 1) (p - 1) m hm).symm,
      Fintype.card_sigma, Finset.prod_range_succ, ← ih]
    have hfiber : ∀ T : ArityParityTree (p - 1) (p - 1) m,
        Fintype.card (T.1.EmptySlot true ⊕ T.1.EmptySlot false) = 1 + (p - 2) * m := fun T ↦ by
      rw [Fintype.card_sum, ParitySlotTree.card_emptySlot_true,
        ParitySlotTree.card_emptySlot_false, total_emptySlots_diag hk T]
      have hsub : p - 1 - 1 = p - 2 := Nat.sub_sub p 1 1
      rw [hsub]
    rw [Finset.sum_congr rfl fun T _ ↦ hfiber T, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Specialising $X_n^{\langle p, p \rangle}(x, y)$ at $(1, 1)$ for $2 \le p$ and $1 \le n$ yields
the multifactorial $\prod_{j = 0}^{n - 1} (1 + (p - 2) j)$. -/
theorem eval_one_one_genHypPoly_diag {R : Type*} [CommSemiring R] {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    (hn : 1 ≤ n) :
    MvPolynomial.aeval ![(1 : R), 1] (genHypPoly R p p n) =
      ((∏ j ∈ Finset.range n, (1 + (p - 2) * j) : ℕ) : R) := by
  rw [genHypPoly_eq_sum_weight p p hn, map_sum]
  simp [card_arityParityTree_diag hp hn]

/-- There is exactly `1` unary `(1, 1)`-arity-parity tree of size `n` for every `1 ≤ n`. -/
theorem card_arityParityTree_one_one {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ArityParityTree 1 1 n) = 1 := by
  simpa using card_arityParityTree_diag (p := 2) (by decide) hn

private def unaryEmptySlot : {b : Bool} → (t : ParitySlotTree 1 1 b) →
    t.EmptySlot true ⊕ t.EmptySlot false
  | false, .node _ mask child =>
    let i : Fin (if false then 1 else 1) := ⟨0, Nat.zero_lt_one⟩
    if hm : mask i = true then
      match unaryEmptySlot (child i hm) with
      | Sum.inl s => Sum.inl (.there i hm s)
      | Sum.inr s => Sum.inr (.there i hm s)
    else Sum.inr (.here rfl i (Bool.eq_false_iff.mpr hm))
  | true, .node _ mask child =>
    let i : Fin (if true then 1 else 1) := ⟨0, Nat.zero_lt_one⟩
    if hm : mask i = true then
      match unaryEmptySlot (child i hm) with
      | Sum.inl s => Sum.inl (.there i hm s)
      | Sum.inr s => Sum.inr (.there i hm s)
    else Sum.inl (.here rfl i (Bool.eq_false_iff.mpr hm))

private def unaryChainTree : (n : ℕ) → 1 ≤ n → ArityParityTree 1 1 n
  | 0, hn => absurd hn (by decide)
  | 1, _ => ArityParityTree.rootSingleton 1 1
  | m + 2, _ =>
    let prev := unaryChainTree (m + 1) (Nat.succ_pos m)
    insertArityParityTree prev (unaryEmptySlot prev.1)

/-- Unique inhabitant structure for unary `(1, 1)`-arity-parity trees of size `n ≥ 1`. -/
theorem nonempty_arityParityTree_one_one (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (ArityParityTree 1 1 n) := ⟨unaryChainTree n hn⟩

/-- Typeclass instance witnessing uniqueness of `ArityParityTree 1 1 n` for `[NeZero n]`. -/
noncomputable instance instUniqueArityParityTreeOneOne (n : ℕ) [NeZero n] :
    Unique (ArityParityTree 1 1 n) where
  default := (nonempty_arityParityTree_one_one n (Nat.pos_of_ne_zero (NeZero.ne n))).some
  uniq T := Fintype.card_le_one_iff.mp
    (le_of_eq (card_arityParityTree_one_one (Nat.pos_of_ne_zero (NeZero.ne n)))) T _

/-- The unique `(1, 1)`-arity-parity tree of size `n` has weight `X 0` when `n` is even and `X 1`
when `n` is odd. -/
theorem arityParityTree_one_one_weight {R : Type*} [CommSemiring R] {n : ℕ}
    (T : ArityParityTree 1 1 n) :
    T.weight R = if Even n then MvPolynomial.X 0 else MvPolynomial.X 1 := by
  have _ : NeZero n := ⟨Nat.ne_of_gt T.one_le_size⟩
  have hpoly : genHypPoly R 2 2 n = T.weight R := by
    rw [genHypPoly_eq_sum_weight 2 2 T.one_le_size]
    exact (Fintype.sum_unique (f := fun x : ArityParityTree 1 1 n ↦ x.weight R)).trans
      (congrArg (fun x : ArityParityTree 1 1 n ↦ x.weight R) (Unique.eq_default T).symm)
  rw [← hpoly]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have he : Even (m + m) := ⟨m, rfl⟩
    rw [ite_eq_left he, ← two_mul, genHypPoly_two_two_even]
  · have hno : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    rw [ite_eq_right hno, genHypPoly_two_two_odd]

private theorem card_binary_emptySlots {n : ℕ} (T : ArityParityTree 2 2 n) :
    Fintype.card (T.1.EmptySlot true ⊕ T.1.EmptySlot false) = n + 1 := by
  rw [Fintype.card_sum, ParitySlotTree.card_emptySlot_true, ParitySlotTree.card_emptySlot_false,
    total_emptySlots_diag (k := 2) (by decide) T]
  ring

/-- Equivalence between increasing binary trees (`ArityParityTree 2 2 n` for `1 ≤ n`) and
permutations of `Fin n`, built inductively via `emptySlotInsertEquiv` and
`Equiv.Perm.decomposeFin`. -/
noncomputable def arityParityTreeTwoTwoEquivPerm :
    (n : ℕ) → 1 ≤ n → ArityParityTree 2 2 n ≃ Equiv.Perm (Fin n)
  | 0, hn => absurd hn (by decide)
  | 1, _ => Equiv.ofUnique (ArityParityTree 2 2 1) (Equiv.Perm (Fin 1))
  | m + 2, _ =>
    let ih := arityParityTreeTwoTwoEquivPerm (m + 1) (Nat.succ_pos m)
    ((emptySlotInsertEquiv 2 2 (m + 1) (Nat.succ_pos m)).symm.trans
      (Equiv.sigmaCongrRight fun T ↦ Fintype.equivFinOfCardEq (card_binary_emptySlots T))).trans <|
      (Equiv.sigmaEquivProd (ArityParityTree 2 2 (m + 1)) (Fin (m + 2))).trans <|
        (Equiv.prodCongr ih (Equiv.refl (Fin (m + 2)))).trans <|
          (Equiv.prodComm _ _).trans Equiv.Perm.decomposeFin.symm

/-- For `1 ≤ n`, the number of increasing binary trees of size `n`
($|\mathcal{T}_n^{\langle 2, 2 \rangle}|$) equals `n!`. -/
theorem card_arityParityTree_two_two {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ArityParityTree 2 2 n) = Nat.factorial n := by
  rw [Fintype.card_congr (arityParityTreeTwoTwoEquivPerm n hn), Fintype.card_perm,
    Fintype.card_fin]

/-- Counterexample to the unamended subscript in Section 2.1:
$|\mathcal{T}_3^{\langle 3, 3 \rangle}| = 15 \neq 6 = 3!$. -/
theorem card_arityParityTree_three_three_three :
    Fintype.card (ArityParityTree 3 3 3) = 15 := by
  simpa [Finset.prod_range_succ] using
    card_arityParityTree_diag (p := 4) (by decide) (n := 3) (by decide)

/-- Evaluating the Dixon–Schett polynomial $X_n^{\langle 3, 3 \rangle}(x, y)$ at $(1, 1)$ yields
`n!` for all `n : ℕ`. -/
theorem eval_one_one_genHypPoly_three_three {R : Type*} [CommSemiring R] (n : ℕ) :
    MvPolynomial.aeval ![(1 : R), 1] (genHypPoly R 3 3 n) = (Nat.factorial n : R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [genHypPoly_eq_sum_weight 3 3 hn, map_sum]
    simp [card_arityParityTree_two_two hn]

end GenHyperbolic

end Papers.arxiv_2610_37931
