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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Increasing Bilabelled `k`-ary Trees

Canonical ordered `k`-ary slot trees (`GenHyperbolic.BilabelledSlotTree`) and increasing
bilabelled `k`-ary trees on `n` vertices (`GenHyperbolic.BilabelledTree`, $\mathcal{I}_n^{(k)}$),
whose vertex label sets are disjoint pairs partitioning $\{1, \ldots, 2n\}$ and strictly increase
along parent-to-child edges, following Bishal Deb (`arXiv:2610.37931v1`, Section 2.1).

## Main declarations

- `Papers.arxiv_2610_37931.GenHyperbolic.BilabelledSlotTree`,
  `GenHyperbolic.BilabelledSlotTree.mkSlots`, `GenHyperbolic.BilabelledSlotTree.size`,
  `GenHyperbolic.BilabelledSlotTree.labelsList`,
  `GenHyperbolic.BilabelledSlotTree.IsBilabelledIncreasing`,
  `GenHyperbolic.BilabelledSlotTree.IsBilabelledTree`.
- `Papers.arxiv_2610_37931.GenHyperbolic.BilabelledTree`,
  `GenHyperbolic.BilabelledTree.instFintypeBilabelledTree`,
  `GenHyperbolic.BilabelledTree.size_eq`, `GenHyperbolic.BilabelledTree.isEmpty_zero`.
- `Papers.arxiv_2610_37931.GenHyperbolic.nonempty_bilabelledTree_two_one`: non-degenerate witness
  in $\mathcal{I}_1^{(2)}$.

## Source correspondence

- `Gentrig_realrooted_v2.tex`, Section 2.1,
  definition of increasing bilabelled $k$-ary trees $\mathcal{I}_n^{(k)}$ prior to the final
  proposition of Section 2.1 (Kuba–Panholzer).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37931

namespace GenHyperbolic

/-! ### Increasing bilabelled `k`-ary trees ($\mathcal{I}_n^{(k)}$) -/

/-- Canonical ordered `k`-ary slot tree in which each vertex carries a finite set of natural-number
labels, a slot occupancy mask, and child subtrees at occupied slots. -/
inductive BilabelledSlotTree (k : ℕ) : Type
  | /-- Construct a bilabelled vertex with finite label set `labels`, occupancy `mask`, and `child`
    subtrees at occupied slots. -/
    node (labels : Finset ℕ) (mask : Fin k → Bool)
      (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) : BilabelledSlotTree k

namespace BilabelledSlotTree

/-- Finite label set attached to the root vertex of a bilabelled slot tree. -/
def labels {k : ℕ} : BilabelledSlotTree k → Finset ℕ | .node lbls _ _ => lbls

theorem labels_def {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    (node lbls mask child).labels = lbls := rfl

@[simp, grind =]
theorem labels_node {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    (node lbls mask child).labels = lbls := rfl

/-- Optional child subtree at slot `i` of the root vertex of a bilabelled slot tree. -/
def slot {k : ℕ} : BilabelledSlotTree k → Fin k → Option (BilabelledSlotTree k)
  | .node _ mask child, i => if h : mask i = true then some (child i h) else none

theorem slot_def {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) (i : Fin k) :
    (node lbls mask child).slot i = if h : mask i = true then some (child i h) else none := rfl

@[simp, grind =]
theorem slot_node {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) (i : Fin k) :
    (node lbls mask child).slot i = if h : mask i = true then some (child i h) else none := rfl

/-- Construct a bilabelled slot tree from a root `labels` finset and an `Option`-valued `k`-tuple
of child slots. -/
def mkSlots {k : ℕ} (lbls : Finset ℕ) (slots : Fin k → Option (BilabelledSlotTree k)) :
    BilabelledSlotTree k :=
  .node lbls (fun i ↦ (slots i).isSome) (fun i h ↦ (slots i).get h)

theorem mkSlots_def {k : ℕ} (lbls : Finset ℕ) (slots : Fin k → Option (BilabelledSlotTree k)) :
    mkSlots lbls slots =
      .node lbls (fun i ↦ (slots i).isSome) (fun i h ↦ (slots i).get h) := rfl

@[simp, grind =]
theorem labels_mkSlots {k : ℕ} (lbls : Finset ℕ) (slots : Fin k → Option (BilabelledSlotTree k)) :
    (mkSlots lbls slots).labels = lbls := rfl

@[simp, grind =]
theorem slot_mkSlots {k : ℕ} (lbls : Finset ℕ) (slots : Fin k → Option (BilabelledSlotTree k))
    (i : Fin k) :
    (mkSlots lbls slots).slot i = slots i := by
  simp only [mkSlots, slot_node]; cases slots i <;> rfl

/-- Two bilabelled slot trees are equal when their root label finsets and child slot tuples
coincide. -/
@[ext]
theorem ext {k : ℕ} {t₁ t₂ : BilabelledSlotTree k}
    (hlbls : t₁.labels = t₂.labels) (hslot : ∀ i, t₁.slot i = t₂.slot i) : t₁ = t₂ := by
  rcases t₁ with ⟨lbls₁, mask₁, child₁⟩
  rcases t₂ with ⟨lbls₂, mask₂, child₂⟩
  simp only [labels_node] at hlbls; subst hlbls
  have hmask : mask₁ = mask₂ := funext fun i ↦ by
    have hi := congrArg Option.isSome (hslot i)
    cases hm₁ : mask₁ i <;> cases hm₂ : mask₂ i <;> simp_all
  subst hmask; congr; funext i h
  simpa [slot_node, h] using hslot i

@[simp, grind =]
theorem mkSlots_labels_slot {k : ℕ} (t : BilabelledSlotTree k) :
    mkSlots t.labels t.slot = t := by ext <;> simp

/-- Decidable equality on `BilabelledSlotTree k` by structural recursion. -/
instance instDecidableEqBilabelledSlotTree {k : ℕ} : DecidableEq (BilabelledSlotTree k)
  | .node lbls₁ mask₁ child₁, .node lbls₂ mask₂ child₂ =>
    if hlbls : lbls₁ = lbls₂ then
      if hmask : mask₁ = mask₂ then
        let decChild : ∀ i : Fin k,
            Decidable (∀ h₁ : mask₁ i = true, child₁ i h₁ = child₂ i (hmask ▸ h₁)) := fun i ↦
          if hm : mask₁ i = true then
            match instDecidableEqBilabelledSlotTree (child₁ i hm) (child₂ i (hmask ▸ hm)) with
            | isTrue heq => isTrue fun _ ↦ heq
            | isFalse hne => isFalse fun hall ↦ hne (hall hm)
          else isTrue fun h₁ ↦ absurd h₁ hm
        match @Fintype.decidableForallFintype (Fin k) _ decChild _ with
        | isTrue hall =>
          isTrue (by subst hlbls hmask; congr; funext i h₁; exact hall i h₁)
        | isFalse hnot =>
          isFalse fun heq ↦ hnot fun i h₁ ↦ by
            have hs := congrArg (fun x ↦ x.slot i) heq
            subst hmask; simpa [slot_node, h₁] using hs
      else
        isFalse fun heq ↦ hmask <| funext fun i ↦ by
          have hs := congrArg (fun x ↦ (x.slot i).isSome) heq
          cases hm₁ : mask₁ i <;> cases hm₂ : mask₂ i <;> simp_all
    else isFalse fun heq ↦ hlbls (congrArg labels heq)

/-- Number of vertices in a bilabelled slot tree. -/
def size {k : ℕ} : BilabelledSlotTree k → ℕ
  | .node _ mask child => 1 + ∑ i : Fin k, if h : mask i = true then (child i h).size else 0

theorem size_def {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    (node lbls mask child).size =
      1 + ∑ i : Fin k, if h : mask i = true then (child i h).size else 0 := rfl

@[simp, grind =]
theorem size_node {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    (node lbls mask child).size =
      1 + ∑ i : Fin k, if h : mask i = true then (child i h).size else 0 := rfl

@[simp, grind =]
theorem size_mkSlots {k : ℕ} (lbls : Finset ℕ) (slots : Fin k → Option (BilabelledSlotTree k)) :
    (mkSlots lbls slots).size = 1 + ∑ i : Fin k, (slots i).elim 0 size := by
  simp only [mkSlots, size_node]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases slots i <;> rfl

/-- Every bilabelled slot tree has at least one vertex (its root). -/
theorem size_pos {k : ℕ} (t : BilabelledSlotTree k) : 0 < t.size := by
  cases t; simp only [size_node]; omega

/-- Every child subtree of a bilabelled slot tree has strictly fewer vertices than its parent. -/
theorem child_size_lt {k : ℕ} {t : BilabelledSlotTree k} {i : Fin k} {c : BilabelledSlotTree k}
    (hc : t.slot i = some c) : c.size < t.size := by
  rcases t with ⟨lbls, mask, child⟩
  simp only [slot_node] at hc; split at hc
  · rename_i hm
    simp only [Option.some.injEq] at hc; subst hc; simp only [size_node]
    have hle : (child i hm).size ≤
        ∑ j : Fin k, if h : mask j = true then (child j h).size else 0 := by
      simpa [hm] using Finset.single_le_sum
        (f := fun j : Fin k ↦ if h : mask j = true then (child j h).size else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · simp at hc

/-- Preorder list of all labels across all vertices of a bilabelled slot tree, sorting each
vertex's finset in `≤` order. -/
def labelsList {k : ℕ} : BilabelledSlotTree k → List ℕ
  | .node lbls mask child =>
    lbls.sort (· ≤ ·) ++ (List.finRange k).flatMap fun i ↦
      if h : mask i = true then (child i h).labelsList else []

theorem labelsList_def {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    (node lbls mask child).labelsList = lbls.sort (· ≤ ·) ++
      (List.finRange k).flatMap fun i ↦ if h : mask i = true then (child i h).labelsList else [] :=
  rfl

@[simp, grind =]
theorem labelsList_node {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    (node lbls mask child).labelsList = lbls.sort (· ≤ ·) ++
      (List.finRange k).flatMap fun i ↦ if h : mask i = true then (child i h).labelsList else [] :=
  rfl

@[simp, grind =]
theorem labelsList_mkSlots {k : ℕ} (lbls : Finset ℕ)
    (slots : Fin k → Option (BilabelledSlotTree k)) :
    (mkSlots lbls slots).labelsList =
      lbls.sort (· ≤ ·) ++ (List.finRange k).flatMap fun i ↦ (slots i).elim [] labelsList := by
  simp only [mkSlots, labelsList_node]
  congr 1
  refine List.flatMap_congr fun i _ ↦ ?_
  cases slots i <;> rfl

/-- Membership in `t.labelsList` holds iff `v` belongs to the root's `labels` finset or to an
occupied child subtree's `labelsList`. -/
theorem mem_labelsList_iff {k : ℕ} {t : BilabelledSlotTree k} {v : ℕ} :
    v ∈ t.labelsList ↔ v ∈ t.labels ∨ ∃ i c, t.slot i = some c ∧ v ∈ c.labelsList := by
  rcases t with ⟨lbls, mask, child⟩
  simp only [labelsList_node, List.mem_append, Finset.mem_sort, List.mem_flatMap,
    List.mem_finRange, true_and, labels_node, slot_node]
  refine or_congr Iff.rfl ⟨fun ⟨i, hv⟩ ↦ ?_, fun ⟨i, c, hc, hv⟩ ↦ ?_⟩
  · by_cases hm : mask i = true
    · exact ⟨i, child i hm, by simp [hm], by simpa [hm] using hv⟩
    · simp [hm] at hv
  · by_cases hm : mask i = true
    · have hce : child i hm = c := by simpa [hm] using hc
      subst hce; exact ⟨i, by simpa [hm] using hv⟩
    · simp [hm] at hc

/-- Structural predicate asserting that every vertex has `2` labels and every child's labels
strictly exceed every label of its parent. -/
def IsBilabelledIncreasing {k : ℕ} : BilabelledSlotTree k → Prop
  | .node lbls mask child =>
    lbls.card = 2 ∧
      ∀ (i : Fin k) (h : mask i = true),
        (∀ y ∈ lbls, ∀ x ∈ (child i h).labels, y < x) ∧ (child i h).IsBilabelledIncreasing

theorem isBilabelledIncreasing_def {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    (node lbls mask child).IsBilabelledIncreasing ↔
      lbls.card = 2 ∧
        ∀ (i : Fin k) (h : mask i = true),
          (∀ y ∈ lbls, ∀ x ∈ (child i h).labels, y < x) ∧
            (child i h).IsBilabelledIncreasing := Iff.rfl

@[simp, grind =]
theorem isBilabelledIncreasing_node {k : ℕ} (lbls : Finset ℕ) (mask : Fin k → Bool)
    (child : (i : Fin k) → mask i = true → BilabelledSlotTree k) :
    (node lbls mask child).IsBilabelledIncreasing ↔
      lbls.card = 2 ∧
        ∀ (i : Fin k) (h : mask i = true),
          (∀ y ∈ lbls, ∀ x ∈ (child i h).labels, y < x) ∧
            (child i h).IsBilabelledIncreasing := Iff.rfl

@[simp, grind =]
theorem isBilabelledIncreasing_mkSlots {k : ℕ} (lbls : Finset ℕ)
    (slots : Fin k → Option (BilabelledSlotTree k)) :
    (mkSlots lbls slots).IsBilabelledIncreasing ↔
      lbls.card = 2 ∧
        ∀ i c, slots i = some c →
          (∀ y ∈ lbls, ∀ x ∈ c.labels, y < x) ∧ c.IsBilabelledIncreasing := by
  simp only [mkSlots, isBilabelledIncreasing_node]
  refine and_congr Iff.rfl ⟨fun h i c hc ↦ ?_, fun h i hm ↦ ?_⟩
  · have hm : (slots i).isSome = true := by simp [hc]
    have hget : (slots i).get hm = c := by simp [hc]
    simpa [hget] using h i hm
  · exact h i ((slots i).get hm) (Option.some_get hm).symm

/-- When every vertex in `t` has `2` labels, the total number of labels in `t.labelsList` is
`2 * t.size`. -/
theorem labelsList_length_of_isBilabelledIncreasing {k : ℕ} {t : BilabelledSlotTree k}
    (ht : t.IsBilabelledIncreasing) : t.labelsList.length = 2 * t.size := by
  induction t with
  | node lbls mask child ih =>
    rcases ht with ⟨hcard, hrec⟩
    simp only [labelsList_node, List.length_append, Finset.length_sort, hcard, List.length_flatMap,
      size_node, Fin.sum_univ_def]
    have hmap : List.map (fun i : Fin k ↦
          (if h : mask i = true then (child i h).labelsList else []).length) (List.finRange k) =
        List.map (fun i : Fin k ↦
          2 * if h : mask i = true then (child i h).size else 0) (List.finRange k) :=
      List.map_congr_left fun i _ ↦ by
        by_cases hm : mask i = true <;> simp [hm, ih, hrec]
    rw [hmap, List.sum_map_mul_left]; omega

/-- Predicate characterizing an increasing bilabelled `k`-ary tree on `n` vertices
($\mathcal{I}_n^{(k)}$): each vertex carries `2` labels, child labels strictly exceed parent
labels, and all vertex labels partition `{1, ..., 2 * n}`. -/
def IsBilabelledTree {k : ℕ} (n : ℕ) (t : BilabelledSlotTree k) : Prop :=
  t.IsBilabelledIncreasing ∧ t.labelsList.Perm (List.range' 1 (2 * n))

theorem isBilabelledTree_def {k : ℕ} (n : ℕ) (t : BilabelledSlotTree k) :
    t.IsBilabelledTree n ↔
      t.IsBilabelledIncreasing ∧ t.labelsList.Perm (List.range' 1 (2 * n)) := Iff.rfl

@[simp, grind =]
theorem isBilabelledTree_iff {k : ℕ} (n : ℕ) (t : BilabelledSlotTree k) :
    t.IsBilabelledTree n ↔
      t.IsBilabelledIncreasing ∧ t.labelsList.Perm (List.range' 1 (2 * n)) := Iff.rfl

/-- Any tree satisfying `IsBilabelledTree n` has exactly `n` vertices. -/
theorem size_eq_of_isBilabelledTree {k n : ℕ} {t : BilabelledSlotTree k}
    (ht : t.IsBilabelledTree n) : t.size = n := by
  have hlen := ht.2.length_eq
  rw [labelsList_length_of_isBilabelledIncreasing ht.1, List.length_range'] at hlen; omega

end BilabelledSlotTree

/-- Type $\mathcal{I}_n^{(k)}$ of increasing bilabelled `k`-ary trees on `n` vertices with labels
in `{1, ..., 2 * n}`. -/
abbrev BilabelledTree (k n : ℕ) : Type := { t : BilabelledSlotTree k // t.IsBilabelledTree n }

namespace BilabelledTree

/-- Decidable equality on `BilabelledTree k n`. -/
instance instDecidableEqBilabelledTree (k n : ℕ) : DecidableEq (BilabelledTree k n) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.1 = T₂.1) Subtype.ext_iff.symm

private theorem finite_bounded_bilabelledSlotTree (k M : ℕ) :
    ∀ m : ℕ, Finite { t : BilabelledSlotTree k // t.size ≤ m ∧ ∀ v ∈ t.labelsList, v ≤ M }
  | 0 =>
    Finite.of_injective (fun t : { t : BilabelledSlotTree k // t.size ≤ 0 ∧ _ } ↦
      (False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le t.1.size_pos t.2.1)) : Empty))
      fun t _ _ ↦ False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le t.1.size_pos t.2.1))
  | m + 1 => by
    let ih : Finite { t : BilabelledSlotTree k // t.size ≤ m ∧ ∀ v ∈ t.labelsList, v ≤ M } :=
      finite_bounded_bilabelledSlotTree k M m
    let wrapSlot : (t : BilabelledSlotTree k) → t.size ≤ m + 1 →
        (∀ v ∈ t.labelsList, v ≤ M) → Fin k →
          Option { c : BilabelledSlotTree k // c.size ≤ m ∧ ∀ v ∈ c.labelsList, v ≤ M } :=
      fun t hsz hbd i ↦
        if hs : (t.slot i).isSome = true then
          let c := (t.slot i).get hs
          have hcs : t.slot i = some c := (Option.some_get hs).symm
          some ⟨c, Nat.le_of_lt_succ (lt_of_lt_of_le (t.child_size_lt hcs) hsz), fun v hv ↦
            hbd v (BilabelledSlotTree.mem_labelsList_iff.mpr (Or.inr ⟨i, c, hcs, hv⟩))⟩
        else none
    let toData :
        { t : BilabelledSlotTree k // t.size ≤ m + 1 ∧ ∀ v ∈ t.labelsList, v ≤ M } →
          Finset (Fin (M + 1)) × (Fin k →
            Option { c : BilabelledSlotTree k // c.size ≤ m ∧ ∀ v ∈ c.labelsList, v ≤ M }) :=
      fun ⟨t, hsz, hbd⟩ ↦ ((Finset.univ : Finset (Fin (M + 1))).filter (fun x ↦ x.1 ∈ t.labels),
        wrapSlot t hsz hbd)
    refine Finite.of_injective toData fun ⟨t₁, hsz₁, hbd₁⟩ ⟨t₂, hsz₂, hbd₂⟩ heq ↦ ?_
    ext1
    refine BilabelledSlotTree.ext ?_ fun i ↦ ?_
    · ext v
      have hfst : (toData ⟨t₁, hsz₁, hbd₁⟩).1 = (toData ⟨t₂, hsz₂, hbd₂⟩).1 :=
        congrArg Prod.fst heq
      refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · have hlt : v < M + 1 :=
          Nat.lt_succ_of_le (hbd₁ v (BilabelledSlotTree.mem_labelsList_iff.mpr (Or.inl hv)))
        have hmem : (⟨v, hlt⟩ : Fin (M + 1)) ∈ (toData ⟨t₁, hsz₁, hbd₁⟩).1 := by
          dsimp only [toData]; simp [hv]
        rw [hfst] at hmem
        simpa [toData] using hmem
      · have hlt : v < M + 1 :=
          Nat.lt_succ_of_le (hbd₂ v (BilabelledSlotTree.mem_labelsList_iff.mpr (Or.inl hv)))
        have hmem : (⟨v, hlt⟩ : Fin (M + 1)) ∈ (toData ⟨t₂, hsz₂, hbd₂⟩).1 := by
          dsimp only [toData]; simp [hv]
        rw [← hfst] at hmem
        simpa [toData] using hmem
    · have hi : (wrapSlot t₁ hsz₁ hbd₁ i).map Subtype.val =
          (wrapSlot t₂ hsz₂ hbd₂ i).map Subtype.val :=
        congrArg (Option.map Subtype.val) (congrFun (congrArg Prod.snd heq) i)
      have hmap : ∀ (t : BilabelledSlotTree k) (hsz : t.size ≤ m + 1)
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

/-- There are finitely many increasing bilabelled `k`-ary trees on `n` vertices. -/
instance instFiniteBilabelledTree (k n : ℕ) : Finite (BilabelledTree k n) := by
  have hfin :
      Finite { t : BilabelledSlotTree k // t.size ≤ n ∧ ∀ v ∈ t.labelsList, v ≤ 2 * n } :=
    finite_bounded_bilabelledSlotTree k (2 * n) n
  let emb : BilabelledTree k n →
      { t : BilabelledSlotTree k // t.size ≤ n ∧ ∀ v ∈ t.labelsList, v ≤ 2 * n } :=
    fun T ↦ ⟨T.1, le_of_eq (BilabelledSlotTree.size_eq_of_isBilabelledTree T.2), fun v hv ↦ by
      rcases List.mem_range'.mp ((T.2.2.mem_iff).mp hv) with ⟨j, hj, rfl⟩; omega⟩
  exact Finite.of_injective emb fun T₁ T₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)

/-- Noncomputable `Fintype` structure on `BilabelledTree k n`. -/
noncomputable instance instFintypeBilabelledTree (k n : ℕ) : Fintype (BilabelledTree k n) :=
  Fintype.ofFinite _

/-- Every `T : BilabelledTree k n` has `n` vertices. -/
@[simp, grind =]
theorem size_eq {k n : ℕ} (T : BilabelledTree k n) : T.1.size = n :=
  BilabelledSlotTree.size_eq_of_isBilabelledTree T.2

/-- There is no increasing bilabelled `k`-ary tree on `0` vertices. -/
instance isEmpty_zero (k : ℕ) : IsEmpty (BilabelledTree k 0) :=
  ⟨fun T ↦ by have hpos := T.1.size_pos; rw [T.size_eq] at hpos; exact Nat.not_lt_zero _ hpos⟩

end BilabelledTree

/-- Non-degenerate inhabitation witness for `BilabelledTree 2 1` ($\mathcal{I}_1^{(2)}$):
single vertex labelled `{1, 2}` with two empty child slots. -/
theorem nonempty_bilabelledTree_two_one : Nonempty (BilabelledTree 2 1) := by
  let tree : BilabelledSlotTree 2 := BilabelledSlotTree.mkSlots {1, 2} fun _ ↦ none
  have hinc : tree.IsBilabelledIncreasing := by simp [tree]
  have hlbls : tree.labelsList = ({1, 2} : Finset ℕ).sort (· ≤ ·) := by
    simp [tree, List.finRange_succ]
  have hperm : tree.labelsList.Perm [1, 2] := by
    rw [hlbls]
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr fun x ↦ ?_
    simp
  exact ⟨⟨tree, hinc, hperm⟩⟩

end GenHyperbolic

end Papers.arxiv_2610_37931
