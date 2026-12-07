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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arity-Parity Trees

Combinatorial tree structures underlying the generalised hyperbolic polynomials of Bishal Deb
(`arXiv:2610.37931v1`, Section 2):

- `ParitySlotTree k l b`: canonical ordered trees with alternating child-slot arities `k` at odd
  heights (`b = true`) and `l` at even heights (`b = false`), carrying natural-number vertex
  labels, vertex/slot statistics, fullness predicates, and bivariate monomial weights in
  `MvPolynomial (Fin 2) R`.
- `ArityParityTree k l n`: `(k, l)`-arity-parity trees of size `n`
  ($\mathcal{T}_n^{\langle k,l\rangle}$), equipped with `Fintype` structure, base cases $n = 0$ and
  $n = 1$, and the alternate and binary weight formulas.
- `EvenFullTree k l n` ($\mathcal{C}_n^{\langle k,l\rangle}$) and `OddFullTree k l n`
  ($\mathcal{S}_n^{\langle k,l\rangle}$): the even-full and odd-full subclasses, weight
  specialisations at $(1, 0)$ and $(0, 1)$, and the size divisibility $l + 1 \mid n$ and congruence
  $n \equiv 1 \pmod{k + 1}$.

## Main declarations

- `Papers.arxiv_2610_37931.GenHyperbolic.ParitySlotTree`, `GenHyperbolic.ParitySlotTree.mkSlots`,
  `GenHyperbolic.ParitySlotTree.equivSlots`.
- `Papers.arxiv_2610_37931.GenHyperbolic.ParitySlotTree.size`,
  `GenHyperbolic.ParitySlotTree.labelsList`, `GenHyperbolic.ParitySlotTree.IsIncreasing`,
  `GenHyperbolic.ParitySlotTree.oddCount`, `GenHyperbolic.ParitySlotTree.evenCount`,
  `GenHyperbolic.ParitySlotTree.emptyOddSlots`, `GenHyperbolic.ParitySlotTree.emptyEvenSlots`,
  `GenHyperbolic.ParitySlotTree.oddDegCount`, `GenHyperbolic.ParitySlotTree.evenDegCount`,
  `GenHyperbolic.ParitySlotTree.weight`, `GenHyperbolic.ParitySlotTree.IsEvenFull`,
  `GenHyperbolic.ParitySlotTree.IsOddFull`.
- `Papers.arxiv_2610_37931.GenHyperbolic.ParitySlotTree.emptyOddSlots_eq`,
  `GenHyperbolic.ParitySlotTree.emptyEvenSlots_eq`,
  `GenHyperbolic.ParitySlotTree.weight_eq_X_pow_mul`,
  `GenHyperbolic.ParitySlotTree.emptyOddSlots_eq_binary`,
  `GenHyperbolic.ParitySlotTree.emptyEvenSlots_eq_binary`.
- `Papers.arxiv_2610_37931.GenHyperbolic.ArityParityTree`, `GenHyperbolic.ArityParityTree.weight`,
  `GenHyperbolic.ArityParityTree.weight_eq_alternate_one`,
  `GenHyperbolic.ArityParityTree.weight_eq_alternate_two`,
  `GenHyperbolic.ArityParityTree.weight_binary_eq`.
- `Papers.arxiv_2610_37931.GenHyperbolic.EvenFullTree`, `GenHyperbolic.EvenFullTree.dvd_size`,
  `GenHyperbolic.OddFullTree`, `GenHyperbolic.OddFullTree.mod_size`.

## Source correspondence

- `Gentrig_realrooted_v2.tex`, Section 2, even-full and odd-full subclasses
  $\mathcal{C}_n^{\langle k,l\rangle}$ and $\mathcal{S}_n^{\langle k,l\rangle}$, and binary weight
  formula.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37931

namespace GenHyperbolic

/-! ### Canonical parity-slot ordered trees -/

/-- Canonical ordered tree with alternating slot arities `k` (at odd height, `isOdd = true`) and
`l` (at even height, `isOdd = false`), where each vertex carries a natural-number label, a slot
occupancy mask, and child subtrees of opposite height parity at occupied slots. -/
inductive ParitySlotTree (k l : ℕ) : Bool → Type
  | /-- Construct a vertex with `label`, occupancy `mask`, and `child` subtrees at occupied
    slots. -/
    node {isOdd : Bool} (label : ℕ) (mask : Fin (if isOdd then k else l) → Bool)
      (child : (i : Fin (if isOdd then k else l)) → mask i = true → ParitySlotTree k l (!isOdd)) :
      ParitySlotTree k l isOdd

namespace ParitySlotTree

/-- Root vertex label of a parity-slot tree. -/
def label {k l : ℕ} {b : Bool} : ParitySlotTree k l b → ℕ | .node lbl _ _ => lbl

theorem label_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).label = lbl := rfl

@[simp, grind =]
theorem label_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).label = lbl := rfl

/-- Optional child subtree at slot `i` of the root vertex. -/
def slot {k l : ℕ} {b : Bool} :
    ParitySlotTree k l b → Fin (if b then k else l) → Option (ParitySlotTree k l (!b))
  | .node _ mask child, i => if h : mask i = true then some (child i h) else none

theorem slot_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b))
    (i : Fin (if b then k else l)) :
    (node lbl mask child).slot i = if h : mask i = true then some (child i h) else none := rfl

@[simp, grind =]
theorem slot_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b))
    (i : Fin (if b then k else l)) :
    (node lbl mask child).slot i = if h : mask i = true then some (child i h) else none := rfl

/-- Construct a parity-slot tree from a root `label` and an `Option`-valued slot tuple. -/
def mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    ParitySlotTree k l b :=
  .node lbl (fun i ↦ (slots i).isSome) (fun i h ↦ (slots i).get h)

theorem mkSlots_def {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    mkSlots lbl slots =
      .node lbl (fun i ↦ (slots i).isSome) (fun i h ↦ (slots i).get h) := rfl

@[simp, grind =]
theorem label_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).label = lbl := rfl

@[simp, grind =]
theorem slot_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b)))
    (i : Fin (if b then k else l)) :
    (mkSlots lbl slots).slot i = slots i := by
  simp only [mkSlots, slot_node]
  cases slots i <;> rfl

/-- Two parity-slot trees are equal when their root labels and child slot tuples coincide. -/
@[ext]
theorem ext {k l : ℕ} {b : Bool} {t₁ t₂ : ParitySlotTree k l b}
    (hlbl : t₁.label = t₂.label) (hslot : ∀ i, t₁.slot i = t₂.slot i) : t₁ = t₂ := by
  rcases t₁ with ⟨lbl₁, mask₁, child₁⟩
  rcases t₂ with ⟨lbl₂, mask₂, child₂⟩
  simp only [label_node] at hlbl; subst hlbl
  have hmask : mask₁ = mask₂ := funext fun i ↦ by
    have hi := congrArg Option.isSome (hslot i)
    cases hm₁ : mask₁ i <;> cases hm₂ : mask₂ i <;> simp_all
  subst hmask; congr; funext i h
  simpa [slot_node, h] using hslot i

@[simp, grind =]
theorem mkSlots_label_slot {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    mkSlots t.label t.slot = t := by ext <;> simp

/-- Canonical equivalence decomposing a parity-slot tree into its root label and optional child
slots. -/
def equivSlots (k l : ℕ) (b : Bool) :
    ParitySlotTree k l b ≃ ℕ × (Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) where
  toFun t := (t.label, t.slot)
  invFun p := mkSlots p.1 p.2
  left_inv := mkSlots_label_slot
  right_inv p := by ext <;> simp

@[simp, grind =]
theorem equivSlots_apply {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    equivSlots k l b t = (t.label, t.slot) := rfl

@[simp, grind =]
theorem equivSlots_symm_apply {k l : ℕ} {b : Bool}
    (p : ℕ × (Fin (if b then k else l) → Option (ParitySlotTree k l (!b)))) :
    (equivSlots k l b).symm p = mkSlots p.1 p.2 := rfl

/-- Decidable equality on `ParitySlotTree k l b` by structural recursion. -/
instance instDecidableEqParitySlotTree {k l : ℕ} :
    {b : Bool} → DecidableEq (ParitySlotTree k l b)
  | b, .node lbl₁ mask₁ child₁, .node lbl₂ mask₂ child₂ =>
    if hlbl : lbl₁ = lbl₂ then
      if hmask : mask₁ = mask₂ then
        let decChild : ∀ i : Fin (if b then k else l),
            Decidable (∀ h₁ : mask₁ i = true, child₁ i h₁ = child₂ i (hmask ▸ h₁)) := fun i ↦
          if hm : mask₁ i = true then
            match instDecidableEqParitySlotTree (child₁ i hm) (child₂ i (hmask ▸ hm)) with
            | isTrue heq => isTrue fun _ ↦ heq
            | isFalse hne => isFalse fun hall ↦ hne (hall hm)
          else isTrue fun h₁ ↦ absurd h₁ hm
        match @Fintype.decidableForallFintype (Fin (if b then k else l)) _ decChild _ with
        | isTrue hall =>
          isTrue (by subst hlbl hmask; congr; funext i h₁; exact hall i h₁)
        | isFalse hnot =>
          isFalse fun heq ↦ hnot fun i h₁ ↦ by
            have hs := congrArg (fun x ↦ x.slot i) heq
            subst hmask; simpa [slot_node, h₁] using hs
      else
        isFalse fun heq ↦ hmask <| funext fun i ↦ by
          have hs := congrArg (fun x ↦ (x.slot i).isSome) heq
          cases hm₁ : mask₁ i <;> cases hm₂ : mask₂ i <;> simp_all
    else isFalse fun heq ↦ hlbl (congrArg label heq)

/-! ### Structural statistics, predicates, and weights on `ParitySlotTree` -/

/-- Number of vertices in a parity-slot tree. -/
def size {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → ℕ
  | b, .node _ mask child =>
    1 + ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).size else 0

theorem size_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).size =
      1 + ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).size else 0 := rfl

@[simp, grind =]
theorem size_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).size =
      1 + ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).size else 0 := rfl

@[simp, grind =]
theorem size_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).size = 1 + ∑ i : Fin (if b then k else l), (slots i).elim 0 size := by
  simp only [mkSlots, size_node]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ by cases slots i <;> simp)

/-- Every parity-slot tree has at least one vertex (its root). -/
theorem size_pos {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) : 0 < t.size := by
  cases t; simp only [size_node]; omega

/-- Every child subtree has strictly fewer vertices than its parent tree. -/
theorem child_size_lt {k l : ℕ} {b : Bool} {t : ParitySlotTree k l b}
    {i : Fin (if b then k else l)} {c : ParitySlotTree k l (!b)} (hc : t.slot i = some c) :
    c.size < t.size := by
  rcases t with ⟨lbl, mask, child⟩
  simp only [slot_node] at hc
  split at hc
  · rename_i hm
    simp only [Option.some.injEq] at hc; subst hc; simp only [size_node]
    have hle : (child i hm).size ≤
        ∑ j : Fin (if b then k else l), if h : mask j = true then (child j h).size else 0 := by
      simpa [hm] using Finset.single_le_sum
        (f := fun j : Fin (if b then k else l) ↦ if h : mask j = true then (child j h).size else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · simp at hc

/-- Preorder list of vertex labels of a parity-slot tree. -/
def labelsList {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → List ℕ
  | b, .node lbl mask child =>
    lbl :: (List.finRange (if b then k else l)).flatMap fun i ↦
      if h : mask i = true then (child i h).labelsList else []

theorem labelsList_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).labelsList =
      lbl :: (List.finRange (if b then k else l)).flatMap fun i ↦
        if h : mask i = true then (child i h).labelsList else [] := rfl

@[simp, grind =]
theorem labelsList_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).labelsList =
      lbl :: (List.finRange (if b then k else l)).flatMap fun i ↦
        if h : mask i = true then (child i h).labelsList else [] := rfl

@[simp, grind =]
theorem labelsList_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).labelsList =
      lbl :: (List.finRange (if b then k else l)).flatMap fun i ↦
        (slots i).elim [] labelsList := by
  simp only [mkSlots, labelsList_node]
  exact congrArg (lbl :: ·) (List.flatMap_congr fun i _ ↦ by cases slots i <;> simp)

/-- The preorder label list of a parity-slot tree has length equal to its vertex count. -/
@[simp, grind =]
theorem labelsList_length {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    t.labelsList.length = t.size := by
  induction t with
  | @node b' lbl mask child ih =>
    simp only [labelsList_node, List.length_cons, List.length_flatMap, size_node, Fin.sum_univ_def]
    have hmap : List.map (fun i : Fin (if b' then k else l) ↦
          (if h : mask i = true then (child i h).labelsList else []).length)
          (List.finRange (if b' then k else l)) =
        List.map (fun i : Fin (if b' then k else l) ↦
          if h : mask i = true then (child i h).size else 0)
          (List.finRange (if b' then k else l)) :=
      List.map_congr_left fun i _ ↦ by by_cases hm : mask i = true <;> simp [hm, ih]
    rw [hmap]; omega

/-- The root label belongs to the preorder label list of the tree. -/
theorem label_mem_labelsList {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    t.label ∈ t.labelsList := by cases t; simp

/-- Membership in `t.labelsList` holds iff `v` is the root label or belongs to an occupied child
subtree's label list. -/
theorem mem_labelsList_iff {k l : ℕ} {b : Bool} {t : ParitySlotTree k l b} {v : ℕ} :
    v ∈ t.labelsList ↔ v = t.label ∨ ∃ i c, t.slot i = some c ∧ v ∈ c.labelsList := by
  rcases t with ⟨lbl, mask, child⟩
  simp only [labelsList_node, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
    label_node, slot_node]
  refine or_congr Iff.rfl ⟨fun ⟨i, hv⟩ ↦ ?_, fun ⟨i, c, hc, hv⟩ ↦ ?_⟩
  · by_cases hm : mask i = true
    · exact ⟨i, child i hm, by simp [hm], by simpa [hm] using hv⟩
    · simp [hm] at hv
  · by_cases hm : mask i = true
    · have hce : child i hm = c := by simpa [hm] using hc
      subst hce; exact ⟨i, by simpa [hm] using hv⟩
    · simp [hm] at hc

/-- Increasing-label predicate: every occupied child's root label strictly exceeds its parent's
label, and every child subtree is recursively increasing. -/
def IsIncreasing {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → Prop
  | b, .node lbl mask child =>
    ∀ (i : Fin (if b then k else l)) (h : mask i = true),
      lbl < (child i h).label ∧ (child i h).IsIncreasing

theorem isIncreasing_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).IsIncreasing ↔
      ∀ (i : Fin (if b then k else l)) (h : mask i = true),
        lbl < (child i h).label ∧ (child i h).IsIncreasing := Iff.rfl

@[simp, grind =]
theorem isIncreasing_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).IsIncreasing ↔
      ∀ (i : Fin (if b then k else l)) (h : mask i = true),
        lbl < (child i h).label ∧ (child i h).IsIncreasing := Iff.rfl

@[simp, grind =]
theorem isIncreasing_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).IsIncreasing ↔
      ∀ i c, slots i = some c → lbl < c.label ∧ c.IsIncreasing := by
  simp only [mkSlots, isIncreasing_node]
  refine ⟨fun h i c hc ↦ ?_, fun h i hm ↦ h i ((slots i).get hm) (Option.some_get hm).symm⟩
  have hm : (slots i).isSome = true := by simp [hc]
  have hget : (slots i).get hm = c := by simp [hc]
  simpa [hget] using h i hm

/-- Decidability of `IsIncreasing` by structural recursion. -/
instance instDecidableIsIncreasing {k l : ℕ} :
    {b : Bool} → (t : ParitySlotTree k l b) → Decidable t.IsIncreasing
  | b, .node lbl mask child =>
    let decSlot : ∀ i : Fin (if b then k else l),
        Decidable (∀ h : mask i = true, lbl < (child i h).label ∧ (child i h).IsIncreasing) :=
      fun i ↦
        if hm : mask i = true then
          let _ : Decidable (child i hm).IsIncreasing := instDecidableIsIncreasing (child i hm)
          decidable_of_iff (lbl < (child i hm).label ∧ (child i hm).IsIncreasing)
            ⟨fun h _ ↦ h, fun h ↦ h hm⟩
        else isTrue fun h ↦ absurd h hm
    @Fintype.decidableForallFintype (Fin (if b then k else l)) _ decSlot _

private lemma label_le_of_isIncreasing_aux {k l : ℕ} :
    ∀ {b : Bool} (t : ParitySlotTree k l b),
      t.IsIncreasing → ∀ {v : ℕ}, v ∈ t.labelsList → t.label ≤ v
  | _, .node _ mask child, ht, _, hv => by
    rw [mem_labelsList_iff] at hv
    rcases hv with rfl | ⟨i, c, hc, hv⟩
    · exact Nat.le_refl _
    · simp only [slot_node] at hc
      split at hc
      · rename_i hm
        simp only [Option.some.injEq] at hc; subst hc
        have hi := ht i hm
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le hi.1 (label_le_of_isIncreasing_aux _ hi.2 hv))
      · simp at hc

/-- In an increasing parity-slot tree, the root label is at most every label in the tree. -/
theorem label_le_of_isIncreasing_of_mem {k l : ℕ} {b : Bool} {t : ParitySlotTree k l b}
    (ht : t.IsIncreasing) {v : ℕ} (hv : v ∈ t.labelsList) : t.label ≤ v :=
  label_le_of_isIncreasing_aux t ht hv

/-- In an increasing parity-slot tree, every label appearing in a child subtree strictly exceeds
the root label. -/
theorem label_lt_of_isIncreasing_of_mem_child {k l : ℕ} {b : Bool} {t : ParitySlotTree k l b}
    (ht : t.IsIncreasing) {i : Fin (if b then k else l)} {c : ParitySlotTree k l (!b)}
    (hc : t.slot i = some c) {v : ℕ} (hv : v ∈ c.labelsList) : t.label < v := by
  have hstep : t.label < c.label ∧ c.IsIncreasing := by
    rw [← mkSlots_label_slot t, isIncreasing_mkSlots] at ht; exact ht i c hc
  exact Nat.lt_of_lt_of_le hstep.1 (label_le_of_isIncreasing_of_mem hstep.2 hv)

/-- Number of vertices in `t` located at odd height (`isOdd = true`). -/
def oddCount {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → ℕ
  | b, .node _ mask child =>
    (if b then 1 else 0) + ∑ i : Fin (if b then k else l),
      if h : mask i = true then (child i h).oddCount else 0

theorem oddCount_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).oddCount = (if b then 1 else 0) +
      ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).oddCount else 0 := rfl

@[simp, grind =]
theorem oddCount_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).oddCount = (if b then 1 else 0) +
      ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).oddCount else 0 := rfl

@[simp, grind =]
theorem oddCount_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).oddCount =
      (if b then 1 else 0) + ∑ i : Fin (if b then k else l), (slots i).elim 0 oddCount := by
  simp only [mkSlots, oddCount_node]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by cases slots i <;> simp)

/-- Number of vertices in `t` located at even height (`isOdd = false`). -/
def evenCount {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → ℕ
  | b, .node _ mask child =>
    (if b then 0 else 1) + ∑ i : Fin (if b then k else l),
      if h : mask i = true then (child i h).evenCount else 0

theorem evenCount_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).evenCount = (if b then 0 else 1) +
      ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).evenCount else 0 := rfl

@[simp, grind =]
theorem evenCount_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).evenCount = (if b then 0 else 1) +
      ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).evenCount else 0 := rfl

@[simp, grind =]
theorem evenCount_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).evenCount =
      (if b then 0 else 1) + ∑ i : Fin (if b then k else l), (slots i).elim 0 evenCount := by
  simp only [mkSlots, evenCount_node]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by cases slots i <;> simp)

/-- Odd-height and even-height vertex counts sum to the total number of vertices. -/
theorem oddCount_add_evenCount {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    t.oddCount + t.evenCount = t.size := by
  induction t with
  | @node b' lbl mask child ih =>
    simp only [oddCount_node, evenCount_node, size_node]
    have hsum :
        (∑ i : Fin (if b' then k else l), if h : mask i = true then (child i h).oddCount else 0) +
          (∑ i : Fin (if b' then k else l),
            if h : mask i = true then (child i h).evenCount else 0) =
        ∑ i : Fin (if b' then k else l), if h : mask i = true then (child i h).size else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hm : mask i = true <;> simp [hm, ih]
    cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A parity-slot tree rooted at even height (`b = false`) has at least one even-height vertex. -/
theorem evenCount_pos_of_false {k l : ℕ} (t : ParitySlotTree k l false) : 0 < t.evenCount := by
  cases t; simp only [evenCount_node, Bool.false_eq_true, ↓reduceIte]; omega

/-- A parity-slot tree rooted at odd height (`b = true`) has at least one odd-height vertex. -/
theorem oddCount_pos_of_true {k l : ℕ} (t : ParitySlotTree k l true) : 0 < t.oddCount := by
  cases t; simp only [oddCount_node, ↓reduceIte]; omega

/-- Total number of empty child slots belonging to odd-height vertices in `t`. -/
def emptyOddSlots {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → ℕ
  | b, .node _ mask child =>
    (if b then ∑ i : Fin (if b then k else l), (if mask i then 0 else 1) else 0) +
      ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).emptyOddSlots else 0

theorem emptyOddSlots_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).emptyOddSlots =
      (if b then ∑ i : Fin (if b then k else l), (if mask i then 0 else 1) else 0) +
        ∑ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).emptyOddSlots else 0 := rfl

@[simp, grind =]
theorem emptyOddSlots_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).emptyOddSlots =
      (if b then ∑ i : Fin (if b then k else l), (if mask i then 0 else 1) else 0) +
        ∑ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).emptyOddSlots else 0 := rfl

@[simp, grind =]
theorem emptyOddSlots_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).emptyOddSlots =
      (if b then ∑ i : Fin (if b then k else l), (if (slots i).isSome then 0 else 1) else 0) +
        ∑ i : Fin (if b then k else l), (slots i).elim 0 emptyOddSlots := by
  simp only [mkSlots, emptyOddSlots_node]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by cases slots i <;> simp)

/-- Total number of empty child slots belonging to even-height vertices in `t`. -/
def emptyEvenSlots {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → ℕ
  | b, .node _ mask child =>
    (if b then 0 else ∑ i : Fin (if b then k else l), (if mask i then 0 else 1)) +
      ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).emptyEvenSlots else 0

theorem emptyEvenSlots_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).emptyEvenSlots =
      (if b then 0 else ∑ i : Fin (if b then k else l), (if mask i then 0 else 1)) +
        ∑ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).emptyEvenSlots else 0 := rfl

@[simp, grind =]
theorem emptyEvenSlots_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).emptyEvenSlots =
      (if b then 0 else ∑ i : Fin (if b then k else l), (if mask i then 0 else 1)) +
        ∑ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).emptyEvenSlots else 0 := rfl

@[simp, grind =]
theorem emptyEvenSlots_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).emptyEvenSlots =
      (if b then 0 else ∑ i : Fin (if b then k else l), (if (slots i).isSome then 0 else 1)) +
        ∑ i : Fin (if b then k else l), (slots i).elim 0 emptyEvenSlots := by
  simp only [mkSlots, emptyEvenSlots_node]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases slots i <;> rfl

private lemma sum_empty_add_occupied {m : ℕ} (mask : Fin m → Bool) :
    (∑ i : Fin m, if mask i then 0 else 1) + (∑ i : Fin m, if mask i then 1 else 0) = m := by
  have h1 : (∑ i : Fin m, if mask i then 0 else 1) + (∑ i : Fin m, if mask i then 1 else 0) =
      ∑ _ : Fin m, 1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by cases mask i <;> rfl
  simpa using h1

/-- Additive slot-conservation identity for empty odd slots across both root parities. -/
theorem emptyOddSlots_add_evenCount {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    t.emptyOddSlots + t.evenCount = k * t.oddCount + (if b then 0 else 1) := by
  induction t with
  | @node b' lbl mask child ih =>
    cases b' with
    | false =>
      simp only [emptyOddSlots_node, Bool.false_eq_true, ↓reduceIte, zero_add, evenCount_node,
        oddCount_node]
      have hsum :
          (∑ i : Fin (if false then k else l),
              if h : mask i = true then (child i h).emptyOddSlots else 0) +
            (∑ i : Fin (if false then k else l),
              if h : mask i = true then (child i h).evenCount else 0) =
          k * ∑ i : Fin (if false then k else l),
              if h : mask i = true then (child i h).oddCount else 0 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hm : mask i = true
        · simpa [hm] using ih i hm
        · simp [hm]
      linarith
    | true =>
      simp only [emptyOddSlots_node, ↓reduceIte, evenCount_node, zero_add, oddCount_node]
      have hsum :
          (∑ i : Fin (if true then k else l),
              if h : mask i = true then (child i h).emptyOddSlots else 0) +
            (∑ i : Fin (if true then k else l),
              if h : mask i = true then (child i h).evenCount else 0) =
          k * (∑ i : Fin (if true then k else l),
              if h : mask i = true then (child i h).oddCount else 0) +
            ∑ i : Fin (if true then k else l), if mask i then 1 else 0 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hm : mask i = true
        · simpa [hm] using ih i hm
        · simp [hm]
      have hpart : (∑ i : Fin (if true then k else l), if mask i then 0 else 1) +
          (∑ i : Fin (if true then k else l), if mask i then 1 else 0) = k := by
        simpa using sum_empty_add_occupied mask
      linarith

/-- Additive slot-conservation identity for empty even slots across both root parities. -/
theorem emptyEvenSlots_add_oddCount {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    t.emptyEvenSlots + t.oddCount = l * t.evenCount + (if b then 1 else 0) := by
  induction t with
  | @node b' lbl mask child ih =>
    cases b' with
    | false =>
      simp only [emptyEvenSlots_node, Bool.false_eq_true, ↓reduceIte, oddCount_node, zero_add,
        evenCount_node]
      have hsum :
          (∑ i : Fin (if false then k else l),
              if h : mask i = true then (child i h).emptyEvenSlots else 0) +
            (∑ i : Fin (if false then k else l),
              if h : mask i = true then (child i h).oddCount else 0) =
          l * (∑ i : Fin (if false then k else l),
              if h : mask i = true then (child i h).evenCount else 0) +
            ∑ i : Fin (if false then k else l), if mask i then 1 else 0 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hm : mask i = true
        · simpa [hm] using ih i hm
        · simp [hm]
      have hpart : (∑ i : Fin (if false then k else l), if mask i then 0 else 1) +
          (∑ i : Fin (if false then k else l), if mask i then 1 else 0) = l := by
        simpa using sum_empty_add_occupied mask
      linarith
    | true =>
      simp only [emptyEvenSlots_node, ↓reduceIte, zero_add, oddCount_node, evenCount_node]
      have hsum :
          (∑ i : Fin (if true then k else l),
              if h : mask i = true then (child i h).emptyEvenSlots else 0) +
            (∑ i : Fin (if true then k else l),
              if h : mask i = true then (child i h).oddCount else 0) =
          l * ∑ i : Fin (if true then k else l),
              if h : mask i = true then (child i h).evenCount else 0 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hm : mask i = true
        · simpa [hm] using ih i hm
        · simp [hm]
      linarith

/-- In an even-rooted `(k, l)`-parity-slot tree, the number of non-root even-height vertices is at
most `k` times the number of odd-height vertices. -/
theorem evenCount_sub_one_le_mul_oddCount {k l : ℕ} (t : ParitySlotTree k l false) :
    t.evenCount - 1 ≤ k * t.oddCount := by
  have h : t.emptyOddSlots + t.evenCount = k * t.oddCount + 1 := by
    simpa using t.emptyOddSlots_add_evenCount
  omega

/-- In an even-rooted `(k, l)`-parity-slot tree, the number of odd-height vertices is at most `l`
times the number of even-height vertices. -/
theorem oddCount_le_mul_evenCount {k l : ℕ} (t : ParitySlotTree k l false) :
    t.oddCount ≤ l * t.evenCount := by
  have h : t.emptyEvenSlots + t.oddCount = l * t.evenCount := by
    simpa using t.emptyEvenSlots_add_oddCount
  omega

/-- Exact count of empty odd-height child slots in an even-rooted `(k, l)`-parity-slot tree. -/
theorem emptyOddSlots_eq {k l : ℕ} (t : ParitySlotTree k l false) :
    t.emptyOddSlots = k * t.oddCount - (t.evenCount - 1) := by
  have h : t.emptyOddSlots + t.evenCount = k * t.oddCount + 1 := by
    simpa using t.emptyOddSlots_add_evenCount
  have hpos := t.evenCount_pos_of_false
  omega

/-- Exact count of empty even-height child slots in an even-rooted `(k, l)`-parity-slot tree. -/
theorem emptyEvenSlots_eq {k l : ℕ} (t : ParitySlotTree k l false) :
    t.emptyEvenSlots = l * t.evenCount - t.oddCount := by
  have h : t.emptyEvenSlots + t.oddCount = l * t.evenCount := by
    simpa using t.emptyEvenSlots_add_oddCount
  omega

/-- Number of odd-height vertices in `t` having exactly `d` occupied child slots. -/
def oddDegCount {k l : ℕ} (d : ℕ) : {b : Bool} → ParitySlotTree k l b → ℕ
  | b, .node _ mask child =>
    (if b ∧ (∑ i : Fin (if b then k else l), if mask i then 1 else 0) = d then 1 else 0) +
      ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).oddDegCount d else 0

theorem oddDegCount_def {k l : ℕ} (d : ℕ) {b : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).oddDegCount d =
      (if b ∧ (∑ i : Fin (if b then k else l), if mask i then 1 else 0) = d then 1 else 0) +
        ∑ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).oddDegCount d else 0 := rfl

@[simp, grind =]
theorem oddDegCount_node {k l : ℕ} (d : ℕ) {b : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).oddDegCount d =
      (if b ∧ (∑ i : Fin (if b then k else l), if mask i then 1 else 0) = d then 1 else 0) +
        ∑ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).oddDegCount d else 0 := rfl

@[simp, grind =]
theorem oddDegCount_mkSlots {k l : ℕ} (d : ℕ) {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).oddDegCount d =
      (if b ∧ (∑ i : Fin (if b then k else l), if (slots i).isSome then 1 else 0) = d
        then 1 else 0) +
        ∑ i : Fin (if b then k else l), (slots i).elim 0 (oddDegCount d) := by
  simp only [mkSlots, oddDegCount_node]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by cases slots i <;> simp)

/-- Number of even-height vertices in `t` having exactly `d` occupied child slots. -/
def evenDegCount {k l : ℕ} (d : ℕ) : {b : Bool} → ParitySlotTree k l b → ℕ
  | b, .node _ mask child =>
    (if !b ∧ (∑ i : Fin (if b then k else l), if mask i then 1 else 0) = d then 1 else 0) +
      ∑ i : Fin (if b then k else l), if h : mask i = true then (child i h).evenDegCount d else 0

theorem evenDegCount_def {k l : ℕ} (d : ℕ) {b : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).evenDegCount d =
      (if !b ∧ (∑ i : Fin (if b then k else l), if mask i then 1 else 0) = d then 1 else 0) +
        ∑ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).evenDegCount d else 0 := rfl

@[simp, grind =]
theorem evenDegCount_node {k l : ℕ} (d : ℕ) {b : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).evenDegCount d =
      (if !b ∧ (∑ i : Fin (if b then k else l), if mask i then 1 else 0) = d then 1 else 0) +
        ∑ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).evenDegCount d else 0 := rfl

@[simp, grind =]
theorem evenDegCount_mkSlots {k l : ℕ} (d : ℕ) {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).evenDegCount d =
      (if !b ∧ (∑ i : Fin (if b then k else l), if (slots i).isSome then 1 else 0) = d
        then 1 else 0) +
        ∑ i : Fin (if b then k else l), (slots i).elim 0 (evenDegCount d) := by
  simp only [mkSlots, evenDegCount_node]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by cases slots i <;> simp)

private lemma binary_slot_empty_eq (mask : Fin 2 → Bool) :
    (∑ i : Fin 2, if mask i then 0 else 1) =
      (if (∑ i : Fin 2, if mask i then 1 else 0) = 1 then 1 else 0) +
        2 * (if (∑ i : Fin 2, if mask i then 1 else 0) = 0 then 1 else 0) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]; cases mask 0 <;> cases mask 1 <;> rfl

/-- In a binary (`k = 2, l = 2`) parity-slot tree, the number of empty odd slots equals
`oddDegCount 1 + 2 * oddDegCount 0`. -/
theorem emptyOddSlots_eq_binary {b : Bool} (t : ParitySlotTree 2 2 b) :
    t.emptyOddSlots = t.oddDegCount 1 + 2 * t.oddDegCount 0 := by
  induction t with
  | @node b' lbl mask child ih =>
    have hsum :
        (∑ i : Fin (if b' then 2 else 2),
            if h : mask i = true then (child i h).emptyOddSlots else 0) =
          (∑ i : Fin (if b' then 2 else 2),
              if h : mask i = true then (child i h).oddDegCount 1 else 0) +
            2 * ∑ i : Fin (if b' then 2 else 2),
              if h : mask i = true then (child i h).oddDegCount 0 else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hm : mask i = true <;> simp [hm, ih]
    cases b' with
    | false =>
      simpa [emptyOddSlots_node, oddDegCount_node] using hsum
    | true =>
      simp only [emptyOddSlots_node, oddDegCount_node, true_and, ↓reduceIte] at hsum ⊢
      have hbin : (∑ i : Fin (if true then 2 else 2), if mask i then 0 else 1) =
          (if (∑ i : Fin (if true then 2 else 2), if mask i then 1 else 0) = 1 then 1 else 0) +
            2 * (if (∑ i : Fin (if true then 2 else 2), if mask i then 1 else 0) = 0
              then 1 else 0) := binary_slot_empty_eq mask
      linarith

/-- In a binary (`k = 2, l = 2`) parity-slot tree, the number of empty even slots equals
`evenDegCount 1 + 2 * evenDegCount 0`. -/
theorem emptyEvenSlots_eq_binary {b : Bool} (t : ParitySlotTree 2 2 b) :
    t.emptyEvenSlots = t.evenDegCount 1 + 2 * t.evenDegCount 0 := by
  induction t with
  | @node b' lbl mask child ih =>
    have hsum :
        (∑ i : Fin (if b' then 2 else 2),
            if h : mask i = true then (child i h).emptyEvenSlots else 0) =
          (∑ i : Fin (if b' then 2 else 2),
              if h : mask i = true then (child i h).evenDegCount 1 else 0) +
            2 * ∑ i : Fin (if b' then 2 else 2),
              if h : mask i = true then (child i h).evenDegCount 0 else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hm : mask i = true <;> simp [hm, ih]
    cases b' with
    | false =>
      simp only [emptyEvenSlots_node, evenDegCount_node, Bool.false_eq_true, Bool.not_false,
        true_and, ↓reduceIte] at hsum ⊢
      have hbin : (∑ i : Fin (if false then 2 else 2), if mask i then 0 else 1) =
          (if (∑ i : Fin (if false then 2 else 2), if mask i then 1 else 0) = 1 then 1 else 0) +
            2 * (if (∑ i : Fin (if false then 2 else 2), if mask i then 1 else 0) = 0
              then 1 else 0) := binary_slot_empty_eq mask
      linarith
    | true =>
      simpa [emptyEvenSlots_node, evenDegCount_node] using hsum

/-- Bivariate monomial weight of a parity-slot tree in `MvPolynomial (Fin 2) R`, multiplying
`X 0 ^ emptySlots` at each odd-height vertex and `X 1 ^ emptySlots` at each even-height vertex. -/
noncomputable def weight {k l : ℕ} (R : Type*) [CommSemiring R] :
    {b : Bool} → ParitySlotTree k l b → MvPolynomial (Fin 2) R
  | b, .node _ mask child =>
    (if b then MvPolynomial.X 0 else MvPolynomial.X 1) ^
        (∑ i : Fin (if b then k else l), if mask i then 0 else 1) *
      ∏ i : Fin (if b then k else l), if h : mask i = true then (child i h).weight R else 1

theorem weight_def {k l : ℕ} (R : Type*) [CommSemiring R] {b : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).weight R =
      (if b then MvPolynomial.X 0 else MvPolynomial.X 1) ^
          (∑ i : Fin (if b then k else l), if mask i then 0 else 1) *
        ∏ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).weight R else 1 := rfl

@[simp, grind =]
theorem weight_node {k l : ℕ} (R : Type*) [CommSemiring R] {b : Bool} (lbl : ℕ)
    (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).weight R =
      (if b then MvPolynomial.X 0 else MvPolynomial.X 1) ^
          (∑ i : Fin (if b then k else l), if mask i then 0 else 1) *
        ∏ i : Fin (if b then k else l),
          if h : mask i = true then (child i h).weight R else 1 := rfl

@[simp, grind =]
theorem weight_mkSlots {k l : ℕ} (R : Type*) [CommSemiring R] {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).weight R =
      (if b then MvPolynomial.X 0 else MvPolynomial.X 1) ^
          (∑ i : Fin (if b then k else l), if (slots i).isSome then 0 else 1) *
        ∏ i : Fin (if b then k else l), (slots i).elim 1 (weight R) := by
  simp only [mkSlots, weight_node]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ by cases slots i <;> simp)

/-- The weight of any parity-slot tree equals `X 0 ^ emptyOddSlots * X 1 ^ emptyEvenSlots`. -/
theorem weight_eq_X_pow_mul {k l : ℕ} {b : Bool} (R : Type*) [CommSemiring R]
    (t : ParitySlotTree k l b) :
    t.weight R = MvPolynomial.X 0 ^ t.emptyOddSlots * MvPolynomial.X 1 ^ t.emptyEvenSlots := by
  induction t with
  | @node b' lbl mask child ih =>
    simp only [weight_node, emptyOddSlots_node, emptyEvenSlots_node]
    have hprod :
        (∏ i : Fin (if b' then k else l),
            if h : mask i = true then (child i h).weight R else 1) =
          MvPolynomial.X 0 ^
              (∑ i : Fin (if b' then k else l),
                if h : mask i = true then (child i h).emptyOddSlots else 0) *
            MvPolynomial.X 1 ^
              (∑ i : Fin (if b' then k else l),
                if h : mask i = true then (child i h).emptyEvenSlots else 0) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by by_cases hm : mask i = true <;> simp [hm, ih]
    rw [hprod]
    cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, pow_add] <;> ring

/-- Ring homomorphisms commute with the bivariate monomial weight of a parity-slot tree. -/
@[simp, grind =]
theorem weight_map {k l : ℕ} {b : Bool} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (t : ParitySlotTree k l b) :
    MvPolynomial.map f (t.weight R) = t.weight S := by simp [weight_eq_X_pow_mul]

/-- Even-fullness predicate: every even-height vertex (`isOdd = false`) has all `l` child slots
occupied. -/
def IsEvenFull {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → Prop
  | b, .node _ mask child =>
    (b = false → ∀ i : Fin (if b then k else l), mask i = true) ∧
      ∀ (i : Fin (if b then k else l)) (h : mask i = true), (child i h).IsEvenFull

theorem isEvenFull_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).IsEvenFull ↔
      (b = false → ∀ i : Fin (if b then k else l), mask i = true) ∧
        ∀ (i : Fin (if b then k else l)) (h : mask i = true), (child i h).IsEvenFull := Iff.rfl

@[simp, grind =]
theorem isEvenFull_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).IsEvenFull ↔
      (b = false → ∀ i : Fin (if b then k else l), mask i = true) ∧
        ∀ (i : Fin (if b then k else l)) (h : mask i = true), (child i h).IsEvenFull := Iff.rfl

@[simp, grind =]
theorem isEvenFull_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).IsEvenFull ↔
      (b = false → ∀ i, (slots i).isSome = true) ∧
        ∀ i c, slots i = some c → c.IsEvenFull := by
  simp only [mkSlots, isEvenFull_node]
  refine and_congr Iff.rfl ⟨fun h i c hc ↦ ?_, fun h i hm ↦ ?_⟩
  · have hm : (slots i).isSome = true := by simp [hc]
    have hget : (slots i).get hm = c := by simp [hc]
    simpa [hget] using h i hm
  · exact h i ((slots i).get hm) (Option.some_get hm).symm

/-- Decidability of `IsEvenFull` by structural recursion. -/
instance instDecidableIsEvenFull {k l : ℕ} :
    {b : Bool} → (t : ParitySlotTree k l b) → Decidable t.IsEvenFull
  | b, .node _ mask child =>
    let decRec : ∀ i : Fin (if b then k else l),
        Decidable (∀ h : mask i = true, (child i h).IsEvenFull) := fun i ↦
      if hm : mask i = true then
        let _ : Decidable (child i hm).IsEvenFull := instDecidableIsEvenFull (child i hm)
        decidable_of_iff (child i hm).IsEvenFull ⟨fun h _ ↦ h, fun h ↦ h hm⟩
      else isTrue fun h ↦ absurd h hm
    let _ : Decidable (∀ i h, (child i h).IsEvenFull) :=
      @Fintype.decidableForallFintype (Fin (if b then k else l)) _ decRec _
    inferInstanceAs (Decidable ((b = false → ∀ i, mask i = true) ∧ ∀ i h, (child i h).IsEvenFull))

/-- Odd-fullness predicate: every odd-height vertex (`isOdd = true`) has all `k` child slots
occupied. -/
def IsOddFull {k l : ℕ} : {b : Bool} → ParitySlotTree k l b → Prop
  | b, .node _ mask child =>
    (b = true → ∀ i : Fin (if b then k else l), mask i = true) ∧
      ∀ (i : Fin (if b then k else l)) (h : mask i = true), (child i h).IsOddFull

theorem isOddFull_def {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).IsOddFull ↔
      (b = true → ∀ i : Fin (if b then k else l), mask i = true) ∧
        ∀ (i : Fin (if b then k else l)) (h : mask i = true), (child i h).IsOddFull := Iff.rfl

@[simp, grind =]
theorem isOddFull_node {k l : ℕ} {b : Bool} (lbl : ℕ) (mask : Fin (if b then k else l) → Bool)
    (child : (i : Fin (if b then k else l)) → mask i = true → ParitySlotTree k l (!b)) :
    (node lbl mask child).IsOddFull ↔
      (b = true → ∀ i : Fin (if b then k else l), mask i = true) ∧
        ∀ (i : Fin (if b then k else l)) (h : mask i = true), (child i h).IsOddFull := Iff.rfl

@[simp, grind =]
theorem isOddFull_mkSlots {k l : ℕ} {b : Bool} (lbl : ℕ)
    (slots : Fin (if b then k else l) → Option (ParitySlotTree k l (!b))) :
    (mkSlots lbl slots).IsOddFull ↔
      (b = true → ∀ i, (slots i).isSome = true) ∧
        ∀ i c, slots i = some c → c.IsOddFull := by
  simp only [mkSlots, isOddFull_node]
  refine and_congr Iff.rfl ⟨fun h i c hc ↦ ?_, fun h i hm ↦ ?_⟩
  · have hm : (slots i).isSome = true := by simp [hc]
    have hget : (slots i).get hm = c := by simp [hc]
    simpa [hget] using h i hm
  · exact h i ((slots i).get hm) (Option.some_get hm).symm

/-- Decidability of `IsOddFull` by structural recursion. -/
instance instDecidableIsOddFull {k l : ℕ} :
    {b : Bool} → (t : ParitySlotTree k l b) → Decidable t.IsOddFull
  | b, .node _ mask child =>
    let decRec : ∀ i : Fin (if b then k else l),
        Decidable (∀ h : mask i = true, (child i h).IsOddFull) := fun i ↦
      if hm : mask i = true then
        let _ : Decidable (child i hm).IsOddFull := instDecidableIsOddFull (child i hm)
        decidable_of_iff (child i hm).IsOddFull ⟨fun h _ ↦ h, fun h ↦ h hm⟩
      else isTrue fun h ↦ absurd h hm
    let _ : Decidable (∀ i h, (child i h).IsOddFull) :=
      @Fintype.decidableForallFintype (Fin (if b then k else l)) _ decRec _
    inferInstanceAs (Decidable ((b = true → ∀ i, mask i = true) ∧ ∀ i h, (child i h).IsOddFull))

/-- A parity-slot tree is even-full if and only if it has zero empty even-height child slots. -/
theorem isEvenFull_iff_emptyEvenSlots_eq_zero {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    t.IsEvenFull ↔ t.emptyEvenSlots = 0 := by
  induction t with
  | @node b' lbl mask child ih =>
    simp only [isEvenFull_node, emptyEvenSlots_node, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff,
      Finset.mem_univ, forall_true_left]
    refine and_congr (by cases b' <;> simp [Finset.sum_eq_zero_iff])
      ⟨fun h i ↦ ?_, fun h i hm ↦ (ih i hm).mpr (by simpa [hm] using h i)⟩
    by_cases hm : mask i = true
    · simp [hm, (ih i hm).mp (h i hm)]
    · simp [hm]

/-- A parity-slot tree is odd-full if and only if it has zero empty odd-height child slots. -/
theorem isOddFull_iff_emptyOddSlots_eq_zero {k l : ℕ} {b : Bool} (t : ParitySlotTree k l b) :
    t.IsOddFull ↔ t.emptyOddSlots = 0 := by
  induction t with
  | @node b' lbl mask child ih =>
    simp only [isOddFull_node, emptyOddSlots_node, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff,
      Finset.mem_univ, forall_true_left]
    refine and_congr (by cases b' <;> simp [Finset.sum_eq_zero_iff])
      ⟨fun h i ↦ ?_, fun h i hm ↦ (ih i hm).mpr (by simpa [hm] using h i)⟩
    by_cases hm : mask i = true
    · simp [hm, (ih i hm).mp (h i hm)]
    · simp [hm]

end ParitySlotTree

/-! ### `(k, l)`-arity-parity trees of size `n` -/

/-- A `(k, l)`-arity-parity tree of size `n` ($\mathcal{T}_n^{\langle k,l\rangle}$) is an
even-rooted `(k, l)`-parity-slot tree whose vertex labels strictly increase along parent-to-child
edges and form a permutation of `{1, ..., n}`. -/
abbrev ArityParityTree (k l n : ℕ) : Type :=
  { t : ParitySlotTree k l false // t.IsIncreasing ∧ t.labelsList.Perm (List.range' 1 n) }

namespace ArityParityTree

/-- Decidable equality on `(k, l)`-arity-parity trees of size `n`. -/
instance instDecidableEqArityParityTree (k l n : ℕ) : DecidableEq (ArityParityTree k l n) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.1 = T₂.1) Subtype.ext_iff.symm

private theorem finite_bounded_paritySlotTree (k l M : ℕ) :
    ∀ (m : ℕ) (b : Bool),
      Finite { t : ParitySlotTree k l b // t.size ≤ m ∧ ∀ v ∈ t.labelsList, v ≤ M }
  | 0, b =>
    Finite.of_injective (fun t : { t : ParitySlotTree k l b // t.size ≤ 0 ∧ _ } ↦
      (False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le t.1.size_pos t.2.1)) : Empty))
      fun t _ _ ↦ False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le t.1.size_pos t.2.1))
  | m + 1, b => by
    let ih : Finite { t : ParitySlotTree k l (!b) // t.size ≤ m ∧ ∀ v ∈ t.labelsList, v ≤ M } :=
      finite_bounded_paritySlotTree k l M m (!b)
    let wrapSlot : (t : ParitySlotTree k l b) → t.size ≤ m + 1 →
        (∀ v ∈ t.labelsList, v ≤ M) → Fin (if b then k else l) →
          Option { c : ParitySlotTree k l (!b) // c.size ≤ m ∧ ∀ v ∈ c.labelsList, v ≤ M } :=
      fun t hsz hbd i ↦
        if hs : (t.slot i).isSome = true then
          let c := (t.slot i).get hs
          have hcs : t.slot i = some c := (Option.some_get hs).symm
          some ⟨c, Nat.le_of_lt_succ (lt_of_lt_of_le (t.child_size_lt hcs) hsz),
            fun v hv ↦ hbd v (ParitySlotTree.mem_labelsList_iff.mpr (Or.inr ⟨i, c, hcs, hv⟩))⟩
        else none
    let toData :
        { t : ParitySlotTree k l b // t.size ≤ m + 1 ∧ ∀ v ∈ t.labelsList, v ≤ M } →
          Fin (M + 1) × (Fin (if b then k else l) →
            Option { c : ParitySlotTree k l (!b) // c.size ≤ m ∧ ∀ v ∈ c.labelsList, v ≤ M }) :=
      fun ⟨t, hsz, hbd⟩ ↦
        (⟨t.label, Nat.lt_succ_of_le (hbd t.label t.label_mem_labelsList)⟩, wrapSlot t hsz hbd)
    refine Finite.of_injective toData fun ⟨t₁, hsz₁, hbd₁⟩ ⟨t₂, hsz₂, hbd₂⟩ heq ↦ ?_
    ext1
    refine ParitySlotTree.ext (congrArg Fin.val (congrArg Prod.fst heq)) fun i ↦ ?_
    have hi : (wrapSlot t₁ hsz₁ hbd₁ i).map Subtype.val =
        (wrapSlot t₂ hsz₂ hbd₂ i).map Subtype.val :=
      congrArg (Option.map Subtype.val) (congrFun (congrArg Prod.snd heq) i)
    have hmap : ∀ (t : ParitySlotTree k l b) (hsz : t.size ≤ m + 1)
        (hbd : ∀ v ∈ t.labelsList, v ≤ M),
        (wrapSlot t hsz hbd i).map Subtype.val = t.slot i := fun t hsz hbd ↦ by
      dsimp only [wrapSlot]
      by_cases hs : (t.slot i).isSome = true
      · rw [dite_eq_left_of_eq_true (eq_true hs), Option.map_some]
        exact Option.some_get hs
      · rw [dite_eq_right_of_eq_false (eq_false hs), Option.map_none]
        cases hslot : t.slot i with
        | none => rfl
        | some _ => simp [hslot] at hs
    rwa [hmap, hmap] at hi

/-- There are finitely many `(k, l)`-arity-parity trees of size `n`. -/
instance instFiniteArityParityTree (k l n : ℕ) : Finite (ArityParityTree k l n) := by
  have hfin :
      Finite { t : ParitySlotTree k l false // t.size ≤ n ∧ ∀ v ∈ t.labelsList, v ≤ n } :=
    finite_bounded_paritySlotTree k l n n false
  let emb : ArityParityTree k l n →
      { t : ParitySlotTree k l false // t.size ≤ n ∧ ∀ v ∈ t.labelsList, v ≤ n } :=
    fun T ↦ ⟨T.1, by
      have hlen := T.2.2.length_eq
      simp only [ParitySlotTree.labelsList_length, List.length_range'] at hlen
      exact Nat.le_of_eq hlen, fun v hv ↦ by
      rcases List.mem_range'.mp ((T.2.2.mem_iff).mp hv) with ⟨j, hj, rfl⟩; omega⟩
  exact Finite.of_injective emb fun T₁ T₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)

/-- Noncomputable `Fintype` structure on `(k, l)`-arity-parity trees of size `n`. -/
noncomputable instance instFintypeArityParityTree (k l n : ℕ) :
    Fintype (ArityParityTree k l n) := Fintype.ofFinite _

/-- Every `(k, l)`-arity-parity tree of size `n` has `n` vertices. -/
@[simp, grind =]
theorem size_eq {k l n : ℕ} (T : ArityParityTree k l n) : T.1.size = n := by
  simpa using T.2.2.length_eq

/-- If a `(k, l)`-arity-parity tree of size `n` exists, then `1 ≤ n`. -/
theorem one_le_size {k l n : ℕ} (T : ArityParityTree k l n) : 1 ≤ n := by
  have hpos := T.1.size_pos; rwa [T.size_eq] at hpos

/-- There is no `(k, l)`-arity-parity tree of size `0`. -/
instance isEmpty_zero (k l : ℕ) : IsEmpty (ArityParityTree k l 0) :=
  ⟨fun T ↦ Nat.not_lt_zero _ T.one_le_size⟩

/-- Every `(k, l)`-arity-parity tree of size `n` has root label `1`. -/
@[simp, grind =]
theorem label_eq_one {k l n : ℕ} (T : ArityParityTree k l n) : T.1.label = 1 := by
  have hn : 1 ≤ n := T.one_le_size
  have h1mem : 1 ∈ T.1.labelsList :=
    (T.2.2.mem_iff).mpr (List.mem_range'.mpr ⟨0, by omega, by simp⟩)
  have hle1 : T.1.label ≤ 1 := ParitySlotTree.label_le_of_isIncreasing_of_mem T.2.1 h1mem
  rcases List.mem_range'.mp ((T.2.2.mem_iff).mp T.1.label_mem_labelsList) with ⟨j, _, hjeq⟩
  omega

/-- The unique `(k, l)`-arity-parity tree of size `1` (root labelled `1` with empty slots). -/
def rootSingleton (k l : ℕ) : ArityParityTree k l 1 :=
  ⟨ParitySlotTree.mkSlots 1 fun _ ↦ none, ⟨by simp, by simp [ParitySlotTree.labelsList_mkSlots]⟩⟩

theorem rootSingleton_def (k l : ℕ) :
    rootSingleton k l = ⟨ParitySlotTree.mkSlots 1 fun _ ↦ none, (rootSingleton k l).2⟩ := rfl

/-- Unique inhabitant instance for `(k, l)`-arity-parity trees of size `1`. -/
instance instUniqueArityParityTreeOne (k l : ℕ) : Unique (ArityParityTree k l 1) where
  default := rootSingleton k l
  uniq T := by
    ext1
    refine ParitySlotTree.ext (by simp [rootSingleton]) fun i ↦ ?_
    simp only [rootSingleton, ParitySlotTree.slot_mkSlots]
    cases hs : T.1.slot i with
    | none => rfl
    | some c =>
      have hlt := T.1.child_size_lt hs
      have hcpos := c.size_pos
      have hsz := T.size_eq
      omega

/-- Bivariate monomial weight of an arity-parity tree `T` in `MvPolynomial (Fin 2) R`. -/
noncomputable def weight {k l n : ℕ} (R : Type*) [CommSemiring R] (T : ArityParityTree k l n) :
    MvPolynomial (Fin 2) R := T.1.weight R

theorem weight_def {k l n : ℕ} (R : Type*) [CommSemiring R] (T : ArityParityTree k l n) :
    T.weight R = T.1.weight R := rfl

@[simp, grind =]
theorem weight_apply {k l n : ℕ} (R : Type*) [CommSemiring R] (T : ArityParityTree k l n) :
    T.weight R = MvPolynomial.X 0 ^ T.1.emptyOddSlots * MvPolynomial.X 1 ^ T.1.emptyEvenSlots :=
  T.1.weight_eq_X_pow_mul R

/-- Ring homomorphisms commute with the bivariate monomial weight of an arity-parity tree. -/
theorem weight_map {k l n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (T : ArityParityTree k l n) :
    MvPolynomial.map f (T.weight R) = T.weight S := by simp

/-- Specialising both variables `x = 1` and `y = 1` sends every tree's weight to `1`. -/
theorem eval_one_one_weight {k l n : ℕ} (R : Type*) [CommSemiring R]
    (T : ArityParityTree k l n) :
    MvPolynomial.aeval ![(1 : R), 1] (T.weight R) = 1 := by simp [weight_apply]

/-- In a `(k, l)`-arity-parity tree of size `n`, the number of non-root even-height vertices is at
most `k` times the number of odd-height vertices. -/
theorem evenCount_sub_one_le {k l n : ℕ} (T : ArityParityTree k l n) :
    T.1.evenCount - 1 ≤ k * T.1.oddCount := T.1.evenCount_sub_one_le_mul_oddCount

/-- In a `(k, l)`-arity-parity tree of size `n`, the number of odd-height vertices is at most `l`
times the number of even-height vertices. -/
theorem oddCount_le {k l n : ℕ} (T : ArityParityTree k l n) :
    T.1.oddCount ≤ l * T.1.evenCount := T.1.oddCount_le_mul_evenCount

/-- In a `(k, l)`-arity-parity tree of size `n`, `n - 1 ≤ (k + 1) * oddCount`. -/
theorem sub_one_le_mul_oddCount {k l n : ℕ} (T : ArityParityTree k l n) :
    n - 1 ≤ (k + 1) * T.1.oddCount := by
  have hsum : T.1.oddCount + T.1.evenCount = n := by rw [T.1.oddCount_add_evenCount, T.size_eq]
  have hle := T.1.evenCount_sub_one_le_mul_oddCount
  have hpos := T.1.evenCount_pos_of_false
  have hmul : (k + 1) * T.1.oddCount = k * T.1.oddCount + T.1.oddCount := add_one_mul k _
  omega

/-- In a `(k, l)`-arity-parity tree of size `n`, `n ≤ (l + 1) * evenCount`. -/
theorem le_mul_evenCount {k l n : ℕ} (T : ArityParityTree k l n) :
    n ≤ (l + 1) * T.1.evenCount := by
  have hsum : T.1.oddCount + T.1.evenCount = n := by rw [T.1.oddCount_add_evenCount, T.size_eq]
  have hle := T.1.oddCount_le_mul_evenCount
  linarith

/-- First alternate weight formula:
$\mathrm{wt}(T) = x^{k \cdot \mathrm{odd}(T) - (\mathrm{even}(T) - 1)}
y^{l \cdot \mathrm{even}(T) - \mathrm{odd}(T)}$. -/
theorem weight_eq_alternate_one {k l n : ℕ} (R : Type*) [CommSemiring R]
    (T : ArityParityTree k l n) :
    T.weight R =
      MvPolynomial.X 0 ^ (k * T.1.oddCount - (T.1.evenCount - 1)) *
        MvPolynomial.X 1 ^ (l * T.1.evenCount - T.1.oddCount) := by
  rw [weight_apply, T.1.emptyOddSlots_eq, T.1.emptyEvenSlots_eq]

/-- Second alternate weight formula in terms of total size `n`:
$\mathrm{wt}(T) = x^{(k + 1)\mathrm{odd}(T) - (n - 1)} y^{(l + 1)\mathrm{even}(T) - n}$. -/
theorem weight_eq_alternate_two {k l n : ℕ} (R : Type*) [CommSemiring R]
    (T : ArityParityTree k l n) :
    T.weight R =
      MvPolynomial.X 0 ^ ((k + 1) * T.1.oddCount - (n - 1)) *
        MvPolynomial.X 1 ^ ((l + 1) * T.1.evenCount - n) := by
  rw [T.weight_eq_alternate_one R]
  have hsum : T.1.oddCount + T.1.evenCount = n := by rw [T.1.oddCount_add_evenCount, T.size_eq]
  have hpos := T.1.evenCount_pos_of_false
  have hodd : k * T.1.oddCount - (T.1.evenCount - 1) = (k + 1) * T.1.oddCount - (n - 1) := by
    have heq : (k + 1) * T.1.oddCount = k * T.1.oddCount + T.1.oddCount := add_one_mul k _
    omega
  have heven : l * T.1.evenCount - T.1.oddCount = (l + 1) * T.1.evenCount - n := by
    have heq : (l + 1) * T.1.evenCount = l * T.1.evenCount + T.1.evenCount := add_one_mul l _
    omega
  rw [hodd, heven]

/-- Binary tree weight formula (`k = 2, l = 2`):
$\mathrm{wt}(T) = x^{\mathrm{odd}_1(T) + 2\mathrm{odd}_0(T)}
y^{\mathrm{even}_1(T) + 2\mathrm{even}_0(T)}$. -/
theorem weight_binary_eq {n : ℕ} (R : Type*) [CommSemiring R] (T : ArityParityTree 2 2 n) :
    T.weight R =
      MvPolynomial.X 0 ^ (T.1.oddDegCount 1 + 2 * T.1.oddDegCount 0) *
        MvPolynomial.X 1 ^ (T.1.evenDegCount 1 + 2 * T.1.evenDegCount 0) := by
  rw [weight_apply, T.1.emptyOddSlots_eq_binary, T.1.emptyEvenSlots_eq_binary]

/-- Evaluating a tree weight at `(1, 0)` yields `1` if `T` is even-full and `0` otherwise. -/
theorem eval_one_zero_weight {k l n : ℕ} (R : Type*) [CommSemiring R]
    (T : ArityParityTree k l n) :
    MvPolynomial.aeval ![(1 : R), 0] (T.weight R) = if T.1.IsEvenFull then 1 else 0 := by
  rw [weight_apply]
  by_cases hf : T.1.IsEvenFull
  · have he := (T.1.isEvenFull_iff_emptyEvenSlots_eq_zero).mp hf
    simp [hf, he]
  · have he : T.1.emptyEvenSlots ≠ 0 :=
      fun h0 ↦ hf ((T.1.isEvenFull_iff_emptyEvenSlots_eq_zero).mpr h0)
    simp [hf, zero_pow he]

/-- Evaluating a tree weight at `(0, 1)` yields `1` if `T` is odd-full and `0` otherwise. -/
theorem eval_zero_one_weight {k l n : ℕ} (R : Type*) [CommSemiring R]
    (T : ArityParityTree k l n) :
    MvPolynomial.aeval ![(0 : R), 1] (T.weight R) = if T.1.IsOddFull then 1 else 0 := by
  rw [weight_apply]
  by_cases hf : T.1.IsOddFull
  · have ho := (T.1.isOddFull_iff_emptyOddSlots_eq_zero).mp hf
    simp [hf, ho]
  · have ho : T.1.emptyOddSlots ≠ 0 :=
      fun h0 ↦ hf ((T.1.isOddFull_iff_emptyOddSlots_eq_zero).mpr h0)
    simp [hf, zero_pow ho]

end ArityParityTree

/-! ### Even-full ($\mathcal{C}_n^{\langle k,l\rangle}$) and odd-full
($\mathcal{S}_n^{\langle k,l\rangle}$) arity-parity trees -/

/-- Subclass $\mathcal{C}_n^{\langle k,l\rangle}$ of `(k, l)`-arity-parity trees of size `n` in
which every even-height vertex has all `l` child slots occupied. -/
abbrev EvenFullTree (k l n : ℕ) : Type := { T : ArityParityTree k l n // T.1.IsEvenFull }

/-- Subclass $\mathcal{S}_n^{\langle k,l\rangle}$ of `(k, l)`-arity-parity trees of size `n` in
which every odd-height vertex has all `k` child slots occupied. -/
abbrev OddFullTree (k l n : ℕ) : Type := { T : ArityParityTree k l n // T.1.IsOddFull }

namespace EvenFullTree

/-- Decidable equality on `EvenFullTree k l n`. -/
instance instDecidableEqEvenFullTree (k l n : ℕ) : DecidableEq (EvenFullTree k l n) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.1 = T₂.1) Subtype.ext_iff.symm

/-- Finite enumeration instance on `EvenFullTree k l n`. -/
noncomputable instance instFintypeEvenFullTree (k l n : ℕ) : Fintype (EvenFullTree k l n) :=
  Fintype.ofFinite _

/-- Every `(k, l)`-arity-parity tree of size `n` in which each even-height vertex has `l` children
satisfies `l + 1 ∣ n`. -/
theorem dvd_size {k l n : ℕ} (T : EvenFullTree k l n) : l + 1 ∣ n := by
  have hez : T.1.1.emptyEvenSlots = 0 := (T.1.1.isEvenFull_iff_emptyEvenSlots_eq_zero).mp T.2
  have hcons : T.1.1.emptyEvenSlots + T.1.1.oddCount = l * T.1.1.evenCount := by
    simpa using T.1.1.emptyEvenSlots_add_oddCount
  have hsum : T.1.1.oddCount + T.1.1.evenCount = n := by
    rw [T.1.1.oddCount_add_evenCount, T.1.size_eq]
  exact ⟨T.1.1.evenCount, by linarith⟩

end EvenFullTree

namespace OddFullTree

/-- Decidable equality on `OddFullTree k l n`. -/
instance instDecidableEqOddFullTree (k l n : ℕ) : DecidableEq (OddFullTree k l n) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.1 = T₂.1) Subtype.ext_iff.symm

/-- Finite enumeration instance on `OddFullTree k l n`. -/
noncomputable instance instFintypeOddFullTree (k l n : ℕ) : Fintype (OddFullTree k l n) :=
  Fintype.ofFinite _

/-- Every `(k, l)`-arity-parity tree of size `n` in which each odd-height vertex has `k` children
satisfies `n ≡ 1 [MOD k + 1]`. -/
theorem mod_size {k l n : ℕ} (T : OddFullTree k l n) : n ≡ 1 [MOD k + 1] := by
  have hoz : T.1.1.emptyOddSlots = 0 := (T.1.1.isOddFull_iff_emptyOddSlots_eq_zero).mp T.2
  have hcons : T.1.1.emptyOddSlots + T.1.1.evenCount = k * T.1.1.oddCount + 1 := by
    simpa using T.1.1.emptyOddSlots_add_evenCount
  have hsum : T.1.1.oddCount + T.1.1.evenCount = n := by
    rw [T.1.1.oddCount_add_evenCount, T.1.size_eq]
  have hn : n = (k + 1) * T.1.1.oddCount + 1 := by linarith
  rw [hn, Nat.ModEq]; simp

end OddFullTree

/-! ### Non-vacuity witnesses -/

/-- Non-degenerate inhabitation witness for `EvenFullTree 2 1 2`
($\mathcal{C}_2^{\langle 2,1\rangle}$): root `1` at height `0` (arity `1`) with sole child `2` at
height `1` (arity `2`, empty slots). -/
theorem nonempty_evenFullTree_two_one_two : Nonempty (EvenFullTree 2 1 2) := by
  let leaf2 : ParitySlotTree 2 1 true := ParitySlotTree.mkSlots 2 fun _ ↦ none
  let tree : ParitySlotTree 2 1 false := ParitySlotTree.mkSlots 1 fun _ ↦ some leaf2
  have hinc : tree.IsIncreasing := by simp [tree, leaf2]
  have hlbls : tree.labelsList = [1, 2] := by simp [tree, leaf2, List.finRange_succ]
  have hfull : tree.IsEvenFull := by simp [tree, leaf2]
  exact ⟨⟨⟨tree, hinc, by rw [hlbls]; rfl⟩, hfull⟩⟩

/-- Non-degenerate inhabitation witness for `OddFullTree 1 2 3`
($\mathcal{S}_3^{\langle 1,2\rangle}$): chain `1 → 2 → 3` where root `1` occupies slot `0` of `2`,
odd node `2` occupies its unique slot, and even leaf `3` has empty slots. -/
theorem nonempty_oddFullTree_one_two_three : Nonempty (OddFullTree 1 2 3) := by
  let leaf3 : ParitySlotTree 1 2 false := ParitySlotTree.mkSlots 3 fun _ ↦ none
  let mid2 : ParitySlotTree 1 2 true := ParitySlotTree.mkSlots 2 fun _ ↦ some leaf3
  let tree : ParitySlotTree 1 2 false :=
    ParitySlotTree.mkSlots 1 fun i ↦ if i.1 = 0 then some mid2 else none
  have hinc : tree.IsIncreasing := by
    rw [ParitySlotTree.isIncreasing_mkSlots]
    intro i c hc
    fin_cases i
    · simp only [↓reduceIte, Option.some.injEq] at hc
      subst hc; simp [mid2, leaf3]
    · simp at hc
  have hlbls : tree.labelsList = [1, 2, 3] := by simp [tree, mid2, leaf3, List.finRange_succ]
  have hfull : tree.IsOddFull := by
    rw [ParitySlotTree.isOddFull_mkSlots]
    refine ⟨fun h ↦ Bool.noConfusion h, fun i c hc ↦ ?_⟩
    fin_cases i
    · simp only [↓reduceIte, Option.some.injEq] at hc
      subst hc; simp [mid2, leaf3]
    · simp at hc
  exact ⟨⟨⟨tree, hinc, by rw [hlbls]; rfl⟩, hfull⟩⟩

/-- Non-degenerate inhabitation witness for `ArityParityTree 2 3 3`
($\mathcal{T}_3^{\langle 2,3\rangle}$, matching the size-`3` example in Section 2). -/
theorem nonempty_arityParityTree_two_three_three : Nonempty (ArityParityTree 2 3 3) := by
  let leaf2 : ParitySlotTree 2 3 true := ParitySlotTree.mkSlots 2 fun _ ↦ none
  let leaf3 : ParitySlotTree 2 3 true := ParitySlotTree.mkSlots 3 fun _ ↦ none
  let tree : ParitySlotTree 2 3 false :=
    ParitySlotTree.mkSlots 1 fun i ↦
      if i.1 = 0 then some leaf2 else if i.1 = 1 then some leaf3 else none
  have hinc : tree.IsIncreasing := by
    rw [ParitySlotTree.isIncreasing_mkSlots]
    intro i c hc
    fin_cases i
    · simp only [↓reduceIte, Option.some.injEq] at hc
      subst hc; simp [leaf2]
    · simp only [Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hc
      subst hc; simp [leaf3]
    · simp at hc
  have hlbls : tree.labelsList = [1, 2, 3] := by simp [tree, leaf2, leaf3, List.finRange_succ]
  exact ⟨⟨tree, hinc, by rw [hlbls]; rfl⟩⟩

end GenHyperbolic

end Papers.arxiv_2610_37931
