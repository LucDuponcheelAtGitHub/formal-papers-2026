module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_25391.TreePaths
import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Message Passing on Marked Trees

Marked tree message passing recursion used to bound coupling independence on locally tree-like
graphs (`arXiv:2610.25391v2`, Section 3.3, `section/coupling-independence.tex`).

All declarations reside in `namespace Papers.arxiv_2610_25391`. The rerooting lemma and
decomposed message bounds are developed in `Papers.arxiv_2610_25391.TreeMessageReroot`.

## Main declarations

* `Papers.arxiv_2610_25391.treeMessageSub`, `Papers.arxiv_2610_25391.treeMessage`:
  marked tree message passing recursion (`eq:message-passing-recursion`) and monotonicity,
  homogeneity, subadditivity, and subtree-monotonicity properties.
* `Papers.arxiv_2610_25391.treeMessage_bad_component_eq`,
  `Papers.arxiv_2610_25391.treeMessage_bad_component_expansion`: bad-component message expansion
  (`eq:bad-component-message-expansion`).
* `Papers.arxiv_2610_25391.zero_le_fold_max`, `Papers.arxiv_2610_25391.le_fold_max_of_mem`,
  `Papers.arxiv_2610_25391.fold_max_mono_fn`, `Papers.arxiv_2610_25391.fold_max_mul_left`,
  `Papers.arxiv_2610_25391.fold_max_bij`: `Finset.fold max 0` helper lemmas.

## Source correspondence

`section/coupling-independence.tex` (`arXiv:2610.25391v2`),
`eq:message-passing-recursion` and `eq:bad-component-message-expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open Finset SimpleGraph

/-! ### `Finset.fold max 0` helpers -/

section FoldMax

variable {α : Type*}

lemma zero_le_fold_max (s : Finset α) (f : α → ℝ) : 0 ≤ s.fold max 0 f :=
  (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)

lemma le_fold_max_of_mem {s : Finset α} {f : α → ℝ} {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max 0 f :=
  (Finset.le_fold_max (f x)).mpr (Or.inr ⟨x, hx, le_rfl⟩)

lemma fold_max_mono_fn {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x ≤ g x) :
    s.fold max 0 f ≤ s.fold max 0 g :=
  (Finset.fold_max_le _).mpr
    ⟨zero_le_fold_max s g, fun _ hx ↦ (h _ hx).trans (le_fold_max_of_mem hx)⟩

lemma fold_max_mul_left (s : Finset α) (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    s.fold max 0 (fun x ↦ c * f x) = c * s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem, Finset.fold_insert_idem, ih, mul_max_of_nonneg _ _ hc]

private lemma fold_max_add_le (s : Finset α) (f g : α → ℝ) :
    s.fold max 0 (fun x ↦ f x + g x) ≤ s.fold max 0 f + s.fold max 0 g :=
  (Finset.fold_max_le _).mpr ⟨add_nonneg (zero_le_fold_max s f) (zero_le_fold_max s g),
    fun _ hx ↦ add_le_add (le_fold_max_of_mem hx) (le_fold_max_of_mem hx)⟩

private lemma fold_max_le_sum {s : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) :
    s.fold max 0 f ≤ ∑ x ∈ s, f x :=
  (Finset.fold_max_le _).mpr ⟨Finset.sum_nonneg hf, fun _ hx ↦ Finset.single_le_sum hf hx⟩

private lemma fold_max_attach (s : Finset α) (f : α → ℝ) :
    s.attach.fold max 0 (fun x ↦ f x.1) = s.fold max 0 f :=
  le_antisymm
    ((Finset.fold_max_le _).mpr ⟨zero_le_fold_max s f, fun x _ ↦ le_fold_max_of_mem x.2⟩)
    ((Finset.fold_max_le _).mpr ⟨zero_le_fold_max s.attach _, fun x hx ↦
      le_fold_max_of_mem (s := s.attach) (f := fun u ↦ f u.1) (x := ⟨x, hx⟩)
        (Finset.mem_attach s ⟨x, hx⟩)⟩)

lemma fold_max_bij {β : Type*} {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ}
    (i : ∀ a ∈ s, β) (hi : ∀ a ha, i a ha ∈ t)
    (hsurj : ∀ b ∈ t, ∃ a, ∃ ha : a ∈ s, i a ha = b)
    (heq : ∀ a ha, f a = g (i a ha)) :
    s.fold max 0 f = t.fold max 0 g := by
  apply le_antisymm
  · refine (Finset.fold_max_le _).mpr ⟨zero_le_fold_max t g, fun a ha ↦ ?_⟩
    rw [heq a ha]; exact le_fold_max_of_mem (hi a ha)
  · refine (Finset.fold_max_le _).mpr ⟨zero_le_fold_max s f, fun b hb ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := hsurj b hb
    rw [← heq a ha]; exact le_fold_max_of_mem ha

end FoldMax

/-! ### Marked tree message passing recursion -/

section TreeMessage

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- The marked tree message at vertex `v` in the tree `T` rooted at `ρ`, defined by well-founded
recursion on the cardinality of `treeDescendants hT ρ v`. -/
noncomputable def treeMessageSub (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    (α : ℝ) (ρ v : V) : ℝ :=
  cost v +
    if isGood v then
      α * Finset.fold max 0
        (fun w : {x // x ∈ treeChildren hT ρ v} ↦
          have : (treeDescendants hT ρ w.1).card < (treeDescendants hT ρ v).card :=
            card_treeDescendants_lt_of_mem_children hT w.2
          treeMessageSub hT isGood cost α ρ w.1)
        (treeChildren hT ρ v).attach
    else
      ∑ w ∈ (treeChildren hT ρ v).attach,
        have : (treeDescendants hT ρ w.1).card < (treeDescendants hT ρ v).card :=
          card_treeDescendants_lt_of_mem_children hT w.2
        treeMessageSub hT isGood cost α ρ w.1
termination_by (treeDescendants hT ρ v).card

/-- Unfolding recursion for `treeMessageSub`. -/
theorem treeMessageSub_eq (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    (α : ℝ) (ρ v : V) :
    treeMessageSub hT isGood cost α ρ v =
      cost v +
        if isGood v then
          α * (treeChildren hT ρ v).fold max 0 (treeMessageSub hT isGood cost α ρ)
        else
          ∑ w ∈ treeChildren hT ρ v, treeMessageSub hT isGood cost α ρ w := by
  conv_lhs => unfold treeMessageSub
  split_ifs
  · rw [fold_max_attach]
  · rw [Finset.sum_attach (treeChildren hT ρ v) (treeMessageSub hT isGood cost α ρ)]

/-- The marked tree message at the root `ρ` of a finite tree `T`. -/
noncomputable def treeMessage (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    (α : ℝ) (ρ : V) : ℝ :=
  treeMessageSub hT isGood cost α ρ ρ

/-- Definitional equation for `treeMessage`. -/
theorem treeMessage_def (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    (α : ℝ) (ρ : V) :
    treeMessage hT isGood cost α ρ = treeMessageSub hT isGood cost α ρ ρ :=
  rfl

/-- `treeMessageSub` is invariant under graph isomorphisms of trees. -/
theorem treeMessageSub_congr_iso {W : Type*} [Fintype W] {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree) (e : T ≃g T')
    (isGood : V → Bool) (isGood' : W → Bool) (hgood : ∀ v, isGood' (e v) = isGood v)
    (cost : V → ℝ) (cost' : W → ℝ) (hcost : ∀ v, cost' (e v) = cost v)
    (α : ℝ) (ρ v : V) :
    treeMessageSub hT isGood cost α ρ v =
      treeMessageSub hT' isGood' cost' α (e ρ) (e v) := by
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ treeMessageSub hT isGood cost α ρ x =
      treeMessageSub hT' isGood' cost' α (e ρ) (e x)) (fun x ih ↦ ?_) v
  rw [treeMessageSub_eq, treeMessageSub_eq, hgood x, hcost x]
  have hmap : ∀ w, w ∈ treeChildren hT ρ x → e w ∈ treeChildren hT' (e ρ) (e x) := by
    intro w hw
    rw [mem_treeChildren hT] at hw
    rw [mem_treeChildren hT', e.map_rel_iff, e.dist_eq, e.dist_eq]; exact hw
  have hsurj :
      ∀ w' ∈ treeChildren hT' (e ρ) (e x), ∃ w, w ∈ treeChildren hT ρ x ∧ e w = w' := by
    intro w' hw'
    refine ⟨e.symm w', ?_, e.apply_symm_apply w'⟩
    rw [mem_treeChildren hT'] at hw'; rw [mem_treeChildren hT]
    refine ⟨(e.map_rel_iff).mp (by simpa using hw'.1), ?_⟩
    have h1 : T'.dist (e ρ) w' = T.dist ρ (e.symm w') := by
      simpa using e.dist_eq ρ (e.symm w')
    have h2 : T'.dist (e ρ) (e x) = T.dist ρ x := e.dist_eq ρ x
    omega
  split_ifs
  · congr 2
    exact fold_max_bij (fun w _ ↦ e w) hmap
      (fun w' hw' ↦ by obtain ⟨w, hw, rfl⟩ := hsurj w' hw'; exact ⟨w, hw, rfl⟩) ih
  · congr 1
    exact Finset.sum_bij (fun w _ ↦ e w) hmap (fun _ _ _ _ h ↦ e.injective h)
      (fun w' hw' ↦ by obtain ⟨w, hw, rfl⟩ := hsurj w' hw'; exact ⟨w, hw, rfl⟩) ih

/-- `treeMessage` is invariant under graph isomorphisms of trees. -/
theorem treeMessage_congr_iso {W : Type*} [Fintype W] {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree) (e : T ≃g T')
    (isGood : V → Bool) (isGood' : W → Bool) (hgood : ∀ v, isGood' (e v) = isGood v)
    (cost : V → ℝ) (cost' : W → ℝ) (hcost : ∀ v, cost' (e v) = cost v)
    (α : ℝ) (ρ : V) :
    treeMessage hT isGood cost α ρ = treeMessage hT' isGood' cost' α (e ρ) :=
  treeMessageSub_congr_iso hT hT' e isGood isGood' hgood cost cost' hcost α ρ ρ

private lemma treeMessageSub_induce_descendants (hT : T.IsTree) (isGood : V → Bool)
    (cost : V → ℝ) (α : ℝ) (ρ v : V) (x : (treeDescendants hT ρ v : Set V)) :
    treeMessageSub (isTree_induce_treeDescendants hT ρ v)
      (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨v, self_mem_treeDescendants hT ρ v⟩ x =
      treeMessageSub hT isGood cost α ρ x.1 := by
  let hS := isTree_induce_treeDescendants hT ρ v
  let r : (treeDescendants hT ρ v : Set V) := ⟨v, self_mem_treeDescendants hT ρ v⟩
  have hr : r.1 = v := rfl
  refine tree_rooted_induction hS r
    (P := fun y ↦ treeMessageSub hS (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α r y =
      treeMessageSub hT isGood cost α ρ y.1) (fun y ih ↦ ?_) x
  rw [treeMessageSub_eq, treeMessageSub_eq]
  have hy_desc := (mem_treeDescendants hT ρ v y.1).mp y.2
  have hmap : ∀ w ∈ treeChildren hS r y, w.1 ∈ treeChildren hT ρ y.1 := by
    intro w hw
    rw [mem_treeChildren hS, induce_dist_eq hT hS, induce_dist_eq hT hS, hr] at hw
    have hw_desc := (mem_treeDescendants hT ρ v w.1).mp w.2
    rw [mem_treeChildren hT]; exact ⟨hw.1, by omega⟩
  have hsurj : ∀ w ∈ treeChildren hT ρ y.1,
      ∃ w' : (treeDescendants hT ρ v : Set V), w' ∈ treeChildren hS r y ∧ w'.1 = w := by
    intro w hw
    have hw_mem : w ∈ treeDescendants hT ρ v :=
      treeDescendants_trans hT (mem_treeDescendants_of_mem_children hT hw) y.2
    refine ⟨⟨w, hw_mem⟩, ?_, rfl⟩
    rw [mem_treeChildren hS, induce_dist_eq hT hS, induce_dist_eq hT hS, hr]
    change T.Adj y.1 w ∧ T.dist v w = T.dist v y.1 + 1
    rw [mem_treeChildren hT] at hw
    have hw_desc := (mem_treeDescendants hT ρ v w).mp hw_mem
    exact ⟨hw.1, by omega⟩
  split_ifs
  · congr 2
    exact fold_max_bij (fun w _ ↦ w.1) hmap
      (fun w hw ↦ by obtain ⟨w', hw', rfl⟩ := hsurj w hw; exact ⟨w', hw', rfl⟩) ih
  · congr 1
    exact Finset.sum_bij (fun w _ ↦ w.1) hmap (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ by obtain ⟨w', hw', rfl⟩ := hsurj w hw; exact ⟨w', hw', rfl⟩) ih

/-- `treeMessage` on the induced descendant subtree rooted at `v` equals `treeMessageSub`
at `v`. -/
theorem treeMessage_induce_descendants (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    (α : ℝ) (ρ v : V) :
    treeMessage (isTree_induce_treeDescendants hT ρ v)
      (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨v, self_mem_treeDescendants hT ρ v⟩ =
      treeMessageSub hT isGood cost α ρ v :=
  treeMessageSub_induce_descendants hT isGood cost α ρ v ⟨v, self_mem_treeDescendants hT ρ v⟩

/-- Exact message passing recursion equation in terms of `treeMessage` on child subtrees
(`eq:message-passing-recursion`). -/
theorem treeMessage_eq (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ) (α : ℝ) (ρ : V) :
    treeMessage hT isGood cost α ρ =
      cost ρ +
        if isGood ρ then
          α * (treeChildren hT ρ ρ).fold max 0 (fun w ↦
            treeMessage (isTree_induce_treeDescendants hT ρ w)
              (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
              ⟨w, self_mem_treeDescendants hT ρ w⟩)
        else
          ∑ w ∈ treeChildren hT ρ ρ,
            treeMessage (isTree_induce_treeDescendants hT ρ w)
              (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
              ⟨w, self_mem_treeDescendants hT ρ w⟩ := by
  rw [treeMessage_def, treeMessageSub_eq]
  simp_rw [treeMessage_induce_descendants]

/-- Nonnegativity of `treeMessageSub` when `α ≥ 0` and all vertex costs are nonnegative. -/
theorem treeMessageSub_nonneg (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hcost : ∀ v, 0 ≤ cost v) (ρ v : V) :
    0 ≤ treeMessageSub hT isGood cost α ρ v := by
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ 0 ≤ treeMessageSub hT isGood cost α ρ x) (fun x ih ↦ ?_) v
  rw [treeMessageSub_eq]
  split_ifs
  · exact add_nonneg (hcost x) (mul_nonneg hα (zero_le_fold_max _ _))
  · exact add_nonneg (hcost x) (Finset.sum_nonneg ih)

/-- Nonnegativity of `treeMessage` when `α ≥ 0` and all vertex costs are nonnegative. -/
theorem treeMessage_nonneg (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hcost : ∀ v, 0 ≤ cost v) (ρ : V) :
    0 ≤ treeMessage hT isGood cost α ρ :=
  treeMessageSub_nonneg hT isGood cost hα hcost ρ ρ

/-- The cost of `v` is at most `treeMessageSub` at `v`. -/
theorem cost_le_treeMessageSub (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hcost : ∀ v, 0 ≤ cost v) (ρ v : V) :
    cost v ≤ treeMessageSub hT isGood cost α ρ v := by
  rw [treeMessageSub_eq]
  refine le_add_of_nonneg_right ?_
  split_ifs
  · exact mul_nonneg hα (zero_le_fold_max _ _)
  · exact Finset.sum_nonneg (fun w _ ↦ treeMessageSub_nonneg hT isGood cost hα hcost ρ w)

/-- The cost of the root `ρ` is at most `treeMessage` at `ρ`. -/
theorem cost_le_treeMessage (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hcost : ∀ v, 0 ≤ cost v) (ρ : V) :
    cost ρ ≤ treeMessage hT isGood cost α ρ := cost_le_treeMessageSub hT isGood cost hα hcost ρ ρ

private lemma treeMessageSub_mono_cost (hT : T.IsTree) (isGood : V → Bool) {cost₁ cost₂ : V → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hcost : ∀ v, cost₁ v ≤ cost₂ v) (ρ v : V) :
    treeMessageSub hT isGood cost₁ α ρ v ≤ treeMessageSub hT isGood cost₂ α ρ v := by
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ treeMessageSub hT isGood cost₁ α ρ x ≤
      treeMessageSub hT isGood cost₂ α ρ x)
    (fun x ih ↦ ?_) v
  rw [treeMessageSub_eq, treeMessageSub_eq]
  refine add_le_add (hcost x) ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (fold_max_mono_fn ih) hα
  · exact Finset.sum_le_sum ih

/-- Monotonicity of `treeMessage` in the vertex cost function. -/
theorem treeMessage_mono_cost (hT : T.IsTree) (isGood : V → Bool) {cost₁ cost₂ : V → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hcost : ∀ v, cost₁ v ≤ cost₂ v) (ρ : V) :
    treeMessage hT isGood cost₁ α ρ ≤ treeMessage hT isGood cost₂ α ρ :=
  treeMessageSub_mono_cost hT isGood hα hcost ρ ρ

lemma treeMessageSub_mono_alpha (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (hα₂ : 0 ≤ α₂) (ρ v : V) :
    treeMessageSub hT isGood cost α₁ ρ v ≤ treeMessageSub hT isGood cost α₂ ρ v := by
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ treeMessageSub hT isGood cost α₁ ρ x ≤
      treeMessageSub hT isGood cost α₂ ρ x)
    (fun x ih ↦ ?_) v
  rw [treeMessageSub_eq, treeMessageSub_eq]
  refine add_le_add_right ?_ (cost x)
  split_ifs
  · exact (mul_le_mul_of_nonneg_right hα (zero_le_fold_max _ _)).trans
      (mul_le_mul_of_nonneg_left (fold_max_mono_fn ih) hα₂)
  · exact Finset.sum_le_sum ih

/-- Monotonicity of `treeMessage` in the attenuation parameter `α`. -/
theorem treeMessage_mono_alpha (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (hα₂ : 0 ≤ α₂) (ρ : V) :
    treeMessage hT isGood cost α₁ ρ ≤ treeMessage hT isGood cost α₂ ρ :=
  treeMessageSub_mono_alpha hT isGood cost hα hα₂ ρ ρ

private lemma treeMessageSub_mono_bad (hT : T.IsTree) {isGood₁ isGood₂ : V → Bool}
    (cost : V → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hcost : ∀ v, 0 ≤ cost v)
    (hgood : ∀ v, isGood₂ v = true → isGood₁ v = true) (ρ v : V) :
    treeMessageSub hT isGood₁ cost α ρ v ≤ treeMessageSub hT isGood₂ cost α ρ v := by
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ treeMessageSub hT isGood₁ cost α ρ x ≤
      treeMessageSub hT isGood₂ cost α ρ x)
    (fun x ih ↦ ?_) v
  rw [treeMessageSub_eq, treeMessageSub_eq]
  refine add_le_add_right ?_ (cost x)
  cases hg₂ : isGood₂ x
  · cases hg₁ : isGood₁ x
    · exact Finset.sum_le_sum ih
    · simp only [↓reduceIte, Bool.false_eq_true]
      calc α * (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood₁ cost α ρ)
        _ ≤ α * (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood₂ cost α ρ) :=
          mul_le_mul_of_nonneg_left (fold_max_mono_fn ih) hα₀
        _ ≤ 1 * (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood₂ cost α ρ) :=
          mul_le_mul_of_nonneg_right hα₁ (zero_le_fold_max _ _)
        _ = (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood₂ cost α ρ) := one_mul _
        _ ≤ ∑ w ∈ treeChildren hT ρ x, treeMessageSub hT isGood₂ cost α ρ w :=
          fold_max_le_sum (fun w _ ↦ treeMessageSub_nonneg hT isGood₂ cost hα₀ hcost ρ w)
  · simp only [hgood x hg₂, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (fold_max_mono_fn ih) hα₀

/-- Marking more vertices as bad increases `treeMessage` when `0 ≤ α ≤ 1`. -/
theorem treeMessage_mono_bad (hT : T.IsTree) {isGood₁ isGood₂ : V → Bool}
    (cost : V → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hcost : ∀ v, 0 ≤ cost v)
    (hgood : ∀ v, isGood₂ v = true → isGood₁ v = true) (ρ : V) :
    treeMessage hT isGood₁ cost α ρ ≤ treeMessage hT isGood₂ cost α ρ :=
  treeMessageSub_mono_bad hT cost hα₀ hα₁ hcost hgood ρ ρ

private lemma treeMessageSub_mono_subtree (hT : T.IsTree) {S : Finset V} {ρ : V} (hρ : ρ ∈ S)
    (hS : (T.induce (S : Set V)).IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hcost : ∀ v, 0 ≤ cost v) (v : (S : Set V)) :
    treeMessageSub hS (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨ρ, hρ⟩ v ≤
      treeMessageSub hT isGood cost α ρ v.1 := by
  let r : (S : Set V) := ⟨ρ, hρ⟩
  refine tree_rooted_induction hS r
    (P := fun x ↦ treeMessageSub hS (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α r x ≤
      treeMessageSub hT isGood cost α ρ x.1) (fun x ih ↦ ?_) v
  rw [treeMessageSub_eq, treeMessageSub_eq]
  have hchild : ∀ w ∈ treeChildren hS r x, w.1 ∈ treeChildren hT ρ x.1 := by
    intro w hw
    rw [mem_treeChildren hS, induce_dist_eq hT hS, induce_dist_eq hT hS] at hw
    rw [mem_treeChildren hT]; exact hw
  refine add_le_add_right ?_ (cost x.1)
  split_ifs
  · exact mul_le_mul_of_nonneg_left ((Finset.fold_max_le _).mpr
      ⟨zero_le_fold_max _ _, fun w hw ↦ (ih w hw).trans (le_fold_max_of_mem (hchild w hw))⟩) hα
  · calc ∑ w ∈ treeChildren hS r x,
          treeMessageSub hS (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α r w
      _ ≤ ∑ w ∈ treeChildren hS r x, treeMessageSub hT isGood cost α ρ w.1 :=
        Finset.sum_le_sum ih
      _ = ∑ w ∈ (treeChildren hS r x).map (Function.Embedding.subtype _),
          treeMessageSub hT isGood cost α ρ w := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ w ∈ treeChildren hT ρ x.1, treeMessageSub hT isGood cost α ρ w := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ ↦
          treeMessageSub_nonneg hT isGood cost hα hcost ρ w)
        intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw; exact hchild u hu

/-- Restricting to an induced subtree containing `ρ` does not increase `treeMessage`. -/
theorem treeMessage_mono_subtree (hT : T.IsTree) {S : Finset V} {ρ : V} (hρ : ρ ∈ S)
    (hS : (T.induce (S : Set V)).IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hcost : ∀ v, 0 ≤ cost v) :
    treeMessage hS (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨ρ, hρ⟩ ≤
      treeMessage hT isGood cost α ρ :=
  treeMessageSub_mono_subtree hT hρ hS isGood cost hα hcost ⟨ρ, hρ⟩

private lemma treeMessageSub_smul (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (ρ v : V) :
    treeMessageSub hT isGood (fun u ↦ c * cost u) α ρ v =
      c * treeMessageSub hT isGood cost α ρ v := by
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ treeMessageSub hT isGood (fun u ↦ c * cost u) α ρ x =
      c * treeMessageSub hT isGood cost α ρ x) (fun x ih ↦ ?_) v
  rw [treeMessageSub_eq, treeMessageSub_eq]
  split_ifs
  · have hfold : (treeChildren hT ρ x).fold max 0
        (treeMessageSub hT isGood (fun u ↦ c * cost u) α ρ) =
        c * (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood cost α ρ) := by
      rw [← fold_max_mul_left _ _ hc]
      exact fold_max_bij (fun w _ ↦ w) (fun _ hw ↦ hw) (fun w hw ↦ ⟨w, hw, rfl⟩) ih
    rw [hfold]; ring
  · have hsum : ∑ w ∈ treeChildren hT ρ x,
        treeMessageSub hT isGood (fun u ↦ c * cost u) α ρ w =
        c * ∑ w ∈ treeChildren hT ρ x, treeMessageSub hT isGood cost α ρ w := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl ih
    rw [hsum]; ring

/-- Positive homogeneity of `treeMessage` in the cost function. -/
theorem treeMessage_smul (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (ρ : V) :
    treeMessage hT isGood (fun u ↦ c * cost u) α ρ = c * treeMessage hT isGood cost α ρ :=
  treeMessageSub_smul hT isGood cost α hc ρ ρ

private lemma treeMessageSub_add_le (hT : T.IsTree) (isGood : V → Bool) (cost₁ cost₂ : V → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (ρ v : V) :
    treeMessageSub hT isGood (fun u ↦ cost₁ u + cost₂ u) α ρ v ≤
      treeMessageSub hT isGood cost₁ α ρ v + treeMessageSub hT isGood cost₂ α ρ v := by
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ treeMessageSub hT isGood (fun u ↦ cost₁ u + cost₂ u) α ρ x ≤
      treeMessageSub hT isGood cost₁ α ρ x + treeMessageSub hT isGood cost₂ α ρ x)
    (fun x ih ↦ ?_) v
  rw [treeMessageSub_eq, treeMessageSub_eq, treeMessageSub_eq]
  split_ifs
  · have h1 := (fold_max_mono_fn ih).trans (fold_max_add_le _ _ _); nlinarith
  · have h1 : ∑ w ∈ treeChildren hT ρ x,
        treeMessageSub hT isGood (fun u ↦ cost₁ u + cost₂ u) α ρ w ≤
        ∑ w ∈ treeChildren hT ρ x, treeMessageSub hT isGood cost₁ α ρ w +
        ∑ w ∈ treeChildren hT ρ x, treeMessageSub hT isGood cost₂ α ρ w := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum ih
    linarith

/-- Subadditivity of `treeMessage` in the cost function. -/
theorem treeMessage_add_le (hT : T.IsTree) (isGood : V → Bool) (cost₁ cost₂ : V → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (ρ : V) :
    treeMessage hT isGood (fun u ↦ cost₁ u + cost₂ u) α ρ ≤
      treeMessage hT isGood cost₁ α ρ + treeMessage hT isGood cost₂ α ρ :=
  treeMessageSub_add_le hT isGood cost₁ cost₂ hα ρ ρ

/-! ### Bad-component message expansion -/

lemma disjoint_treeDescendants_of_ne_children (hT : T.IsTree) {ρ v w₁ w₂ : V}
    (hw₁ : w₁ ∈ treeChildren hT ρ v) (hw₂ : w₂ ∈ treeChildren hT ρ v) (hne : w₁ ≠ w₂) :
    Disjoint (treeDescendants hT ρ w₁) (treeDescendants hT ρ w₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  apply hne
  have hvu :=
    (mem_treeDescendants hT ρ v u).mp (treeDescendants_subset_of_mem_children hT hw₁ hu₁)
  rw [mem_treeChildren hT] at hw₁ hw₂; rw [mem_treeDescendants hT] at hu₁ hu₂
  have hv₁ : w₁ ∈ (treePath hT v u).support := by
    rw [mem_treePath_iff_dist hT, dist_eq_one_iff_adj.mpr hw₁.1]; omega
  have hv₂ : w₂ ∈ (treePath hT v u).support := by
    rw [mem_treePath_iff_dist hT, dist_eq_one_iff_adj.mpr hw₂.1]; omega
  exact (hT.isAcyclic.eq_snd_of_adj_start (treePath_isPath hT v u) hw₁.1 hv₁).trans
    (hT.isAcyclic.eq_snd_of_adj_start (treePath_isPath hT v u) hw₂.1 hv₂).symm

private lemma exists_treeChild_of_mem_treeDescendants_ne (hT : T.IsTree) {ρ v u : V}
    (hu : u ∈ treeDescendants hT ρ v) (hne : u ≠ v) :
    ∃ w ∈ treeChildren hT ρ v, u ∈ treeDescendants hT ρ w ∧ w ∈ (treePath hT v u).support := by
  have hpos : 0 < T.dist v u := hT.connected.pos_dist_of_ne hne.symm
  let w := (treePath hT v u).getVert 1
  have hadj : T.Adj v w := by
    have h0 : (treePath hT v u).getVert 0 = v := Walk.getVert_zero _
    rw [← h0]; exact (treePath hT v u).adj_getVert_succ (by rw [length_treePath hT]; omega)
  have hw_supp : w ∈ (treePath hT v u).support := Walk.getVert_mem_support _ _
  have hdist_vw : T.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj
  have hdist_vu : T.dist v u = T.dist v w + T.dist w u :=
    (mem_treePath_iff_dist hT v w u).mp hw_supp
  rw [mem_treeDescendants hT] at hu
  have htri₁ : T.dist ρ w ≤ T.dist ρ v + T.dist v w := hT.connected.dist_triangle
  have htri₂ : T.dist ρ u ≤ T.dist ρ w + T.dist w u := hT.connected.dist_triangle
  exact ⟨w, (mem_treeChildren hT ρ v w).mpr ⟨hadj, by omega⟩,
    (mem_treeDescendants hT ρ w u).mpr (by omega), hw_supp⟩

private lemma tree_parent_unique (hT : T.IsTree) {ρ v₁ v₂ w : V}
    (h₁ : w ∈ treeChildren hT ρ v₁) (h₂ : w ∈ treeChildren hT ρ v₂) : v₁ = v₂ := by
  rw [mem_treeChildren hT] at h₁ h₂
  have hm₁ : v₁ ∈ (treePath hT ρ w).support := by
    rw [mem_treePath_iff_dist hT, dist_eq_one_iff_adj.mpr h₁.1]; exact h₁.2
  have hm₂ : v₂ ∈ (treePath hT ρ w).support := by
    rw [mem_treePath_iff_dist hT, dist_eq_one_iff_adj.mpr h₂.1]; exact h₂.2
  exact (hT.isAcyclic.eq_penultimate_of_adj_end (treePath_isPath hT ρ w) h₁.1.symm hm₁).trans
    (hT.isAcyclic.eq_penultimate_of_adj_end (treePath_isPath hT ρ w) h₂.1.symm hm₂).symm

/-- Exact expansion of `treeMessage` across a connected bad component `B` containing `ρ`. -/
theorem treeMessage_bad_component_eq (hT : T.IsTree) [DecidableEq V] (isGood : V → Bool)
    (cost : V → ℝ) (α : ℝ) {ρ : V} {B : Finset V} (hρB : ρ ∈ B)
    (hB_conn : (T.induce (B : Set V)).Connected) (hB_bad : ∀ x ∈ B, isGood x = false) :
    treeMessage hT isGood cost α ρ =
      ∑ x ∈ B, cost x +
        ∑ w ∈ treeBoundaryChildren hT ρ B, treeMessageSub hT isGood cost α ρ w := by
  have hB_tree : (T.induce (B : Set V)).IsTree := ⟨hB_conn, hT.isAcyclic.induce _⟩
  suffices h : ∀ v, v ∈ B →
      treeMessageSub hT isGood cost α ρ v =
        ∑ x ∈ B ∩ treeDescendants hT ρ v, cost x +
          ∑ w ∈ (B ∩ treeDescendants hT ρ v).biUnion
            (fun x ↦ (treeChildren hT ρ x).filter (fun y ↦ y ∉ B)),
            treeMessageSub hT isGood cost α ρ w by
    have hρ := h ρ hρB; rw [treeDescendants_root hT, Finset.inter_univ] at hρ; exact hρ
  intro v
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ x ∈ B →
      treeMessageSub hT isGood cost α ρ x =
        ∑ y ∈ B ∩ treeDescendants hT ρ x, cost y +
          ∑ w ∈ (B ∩ treeDescendants hT ρ x).biUnion
            (fun y ↦ (treeChildren hT ρ y).filter (fun z ↦ z ∉ B)),
            treeMessageSub hT isGood cost α ρ w)
    (fun x ih hxB ↦ ?_) v
  rw [treeMessageSub_eq, hB_bad x hxB]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let C_in := (treeChildren hT ρ x).filter (fun w ↦ w ∈ B)
  let C_out := (treeChildren hT ρ x).filter (fun w ↦ w ∉ B)
  rw [← Finset.sum_filter_add_sum_filter_not (treeChildren hT ρ x) (fun w ↦ w ∈ B)]
  have hCin_eq : ∑ w ∈ C_in, treeMessageSub hT isGood cost α ρ w =
      ∑ w ∈ C_in, ∑ y ∈ B ∩ treeDescendants hT ρ w, cost y +
      ∑ w ∈ C_in, ∑ z ∈ (B ∩ treeDescendants hT ρ w).biUnion
        (fun y ↦ (treeChildren hT ρ y).filter (fun u ↦ u ∉ B)),
        treeMessageSub hT isGood cost α ρ z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w hw ↦ ?_)
    rw [Finset.mem_filter] at hw; exact ih w hw.1 hw.2
  rw [hCin_eq]
  have hdisj_desc :
      Set.PairwiseDisjoint (C_in : Set V) (fun w ↦ B ∩ treeDescendants hT ρ w) := by
    intro w₁ hw₁ w₂ hw₂ hne
    simp only [Finset.mem_coe, C_in, Finset.mem_filter] at hw₁ hw₂
    exact (disjoint_treeDescendants_of_ne_children hT hw₁.1 hw₂.1 hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hBx_eq : B ∩ treeDescendants hT ρ x =
      insert x (C_in.biUnion (fun w ↦ B ∩ treeDescendants hT ρ w)) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_biUnion, C_in, Finset.mem_filter]
    constructor
    · rintro ⟨huB, hu_desc⟩
      by_cases hux : u = x
      · exact Or.inl hux
      · obtain ⟨w, hw_child, huw, hw_supp⟩ :=
          exists_treeChild_of_mem_treeDescendants_ne hT hu_desc hux
        exact Or.inr
          ⟨w, ⟨hw_child, mem_of_mem_treePath_of_isTree_induce hT hB_tree hxB huB hw_supp⟩,
            huB, huw⟩
    · rintro (rfl | ⟨w, ⟨hw_child, _⟩, huB, huw⟩)
      · exact ⟨hxB, self_mem_treeDescendants hT ρ u⟩
      · exact ⟨huB, treeDescendants_subset_of_mem_children hT hw_child huw⟩
  have hx_not_mem : x ∉ C_in.biUnion (fun w ↦ B ∩ treeDescendants hT ρ w) := by
    simp only [Finset.mem_biUnion, C_in, Finset.mem_filter, Finset.mem_inter, not_exists, not_and]
    intro w hw _; exact notMem_treeDescendants_of_mem_children hT hw.1
  have hsum_cost : cost x + ∑ w ∈ C_in, ∑ y ∈ B ∩ treeDescendants hT ρ w, cost y =
      ∑ y ∈ B ∩ treeDescendants hT ρ x, cost y := by
    rw [hBx_eq, Finset.sum_insert hx_not_mem, Finset.sum_biUnion hdisj_desc]
  have hdisj_bnd : Set.PairwiseDisjoint (C_in : Set V)
      (fun w ↦ (B ∩ treeDescendants hT ρ w).biUnion
        (fun y ↦ (treeChildren hT ρ y).filter (fun u ↦ u ∉ B))) := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Finset.disjoint_left.mpr (fun z hz₁ hz₂ ↦ ?_)
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter] at hz₁ hz₂
    obtain ⟨y₁, ⟨_, hy₁⟩, hz₁', _⟩ := hz₁
    obtain ⟨y₂, ⟨_, hy₂⟩, hz₂', _⟩ := hz₂
    have hy_eq : y₁ = y₂ := tree_parent_unique hT hz₁' hz₂'
    subst hy_eq
    simp only [Finset.mem_coe, C_in, Finset.mem_filter] at hw₁ hw₂
    exact Finset.disjoint_left.mp
      (disjoint_treeDescendants_of_ne_children hT hw₁.1 hw₂.1 hne) hy₁ hy₂
  have hdisj_out : Disjoint C_out
      (C_in.biUnion (fun w ↦ (B ∩ treeDescendants hT ρ w).biUnion
        (fun y ↦ (treeChildren hT ρ y).filter (fun u ↦ u ∉ B)))) := by
    refine Finset.disjoint_left.mpr (fun z hz₁ hz₂ ↦ ?_)
    simp only [C_out, Finset.mem_filter] at hz₁
    simp only [Finset.mem_biUnion, C_in, Finset.mem_filter, Finset.mem_inter] at hz₂
    obtain ⟨w, ⟨hw_child, _⟩, y, ⟨_, hy_desc⟩, hz₂', _⟩ := hz₂
    exact notMem_treeDescendants_of_mem_children hT hw_child
      ((tree_parent_unique hT hz₁.1 hz₂') ▸ hy_desc)
  have hsum_bnd : ∑ w ∈ C_in, ∑ z ∈ (B ∩ treeDescendants hT ρ w).biUnion
        (fun y ↦ (treeChildren hT ρ y).filter (fun u ↦ u ∉ B)),
        treeMessageSub hT isGood cost α ρ z +
      ∑ w ∈ C_out, treeMessageSub hT isGood cost α ρ w =
      ∑ w ∈ (B ∩ treeDescendants hT ρ x).biUnion
        (fun y ↦ (treeChildren hT ρ y).filter (fun u ↦ u ∉ B)),
        treeMessageSub hT isGood cost α ρ w := by
    rw [hBx_eq, Finset.biUnion_insert, Finset.biUnion_biUnion,
      Finset.sum_union hdisj_out, Finset.sum_biUnion hdisj_bnd, add_comm]
  linarith

/-- Lower bound expansion of `treeMessage` across a connected bad component `B` containing `ρ`
(`eq:bad-component-message-expansion`). -/
theorem treeMessage_bad_component_expansion (hT : T.IsTree) [DecidableEq V] (isGood : V → Bool)
    (cost : V → ℝ) (α : ℝ) {ρ : V} {B : Finset V} (hρB : ρ ∈ B)
    (hB_conn : (T.induce (B : Set V)).Connected) (hB_bad : ∀ x ∈ B, isGood x = false) :
    ∑ x ∈ B, cost x + ∑ w ∈ treeBoundaryChildren hT ρ B, treeMessageSub hT isGood cost α ρ w ≤
      treeMessage hT isGood cost α ρ :=
  (treeMessage_bad_component_eq hT isGood cost α hρB hB_conn hB_bad).ge

end TreeMessage

end Papers.arxiv_2610_25391
