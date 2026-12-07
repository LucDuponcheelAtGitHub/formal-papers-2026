module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871v1,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Identity-Epoch Binary Tree for FoSAM's Asymmetric Ratchet

This module formalizes the complete binary identity-epoch tree underlying Canetti's
HIBE-to-ke-PKE transformation as used in FoSAM (`arXiv:2603.12871v1`, Section 5.2, Algorithms 2–3,
and Figure 1, `main.tex:497–586`).

A binary tree of depth `D` contains `2^(D + 1) - 1` identities, represented as bit lists
`EpochId := List Bool` of length at most `D` (`[]` is the root, `false` branches left, `true`
branches right). Epochs `0, 1, ..., 2^(D + 1) - 2` enumerate the tree in depth-first pre-order,
matching Figure 1 (`0 = []`, `1 = [false]`, `2 = [false, false]`, `3 = [false, true]`,
`4 = [true]`, `5 = [true, false]`, `6 = [true, true]` for `D = 2`).

## Main definitions

* `Papers.arxiv_2603_12871.EpochId`: binary-tree identities (`List Bool`).
* `Papers.arxiv_2603_12871.totalEpochs`: total epochs `2^(D + 1) - 1` in a depth-`D` tree.
* `Papers.arxiv_2603_12871.preorderFrom`, `Papers.arxiv_2603_12871.preorderList`: depth-first
  pre-order enumeration of all identities in a subtree / full tree.
* `Papers.arxiv_2603_12871.epochId`: identity representing epoch `t` in a depth-`D` tree.
* `Papers.arxiv_2603_12871.stackStep`, `Papers.arxiv_2603_12871.stackIds`: one-step and
  iterated DFS key-stack evolution (Algorithm 3, `FS.Update`).
* `Papers.arxiv_2603_12871.fastStackIds`: `O(D)` direct computation of the key-stack identities
  at epoch `t` without `t`-step iteration.

## Main results

* `Papers.arxiv_2603_12871.expandStack_stackIds`: expanding the DFS key stack at epoch `t`
  equals `(preorderList D).drop t`.
* `Papers.arxiv_2603_12871.stackIds_head?`: for `t < totalEpochs D`, the top of the key stack
  at epoch `t` is `epochId D t`.
* `Papers.arxiv_2603_12871.stackIds_length_le`: the key stack holds at most `D + 1` keys.
* `Papers.arxiv_2603_12871.not_prefix_of_mem_stackIds`: **Forward-secrecy non-prefix
  invariant** — for every `t₁ < t₂ < totalEpochs D` and every `id ∈ stackIds D t₂`, `id` is
  not a prefix of `epochId D t₁`.
* `Papers.arxiv_2603_12871.fastStackIds_eq_stackIds`: `fastStackIds D t = stackIds D t` for
  all `t < totalEpochs D`.
-/

public section

namespace Papers.arxiv_2603_12871

/-- A node identity in the binary identity-epoch tree: `[]` is the root, `false` is the left
child, and `true` is the right child. -/
abbrev EpochId : Type := List Bool

/-- Left child of an identity in the binary tree (`Alg. 3`, `left(t)`). -/
@[expose] def leftChild (id : EpochId) : EpochId := id ++ [false]

/-- Right child of an identity in the binary tree (`Alg. 3`, `right(t)`). -/
@[expose] def rightChild (id : EpochId) : EpochId := id ++ [true]

/-- Whether an identity is a leaf of a complete binary tree of depth `D` (`Alg. 3`, `leaf(t)`). -/
@[expose] def isLeaf (D : ℕ) (id : EpochId) : Bool := decide (D ≤ id.length)

/-- Total number of epochs `2^(D + 1) - 1` in a complete binary tree of depth `D`. -/
@[expose] def totalEpochs (D : ℕ) : ℕ := 2 ^ (D + 1) - 1

/-- Depth-first pre-order list of identities in the complete binary subtree of height `h`
rooted at prefix `p`. -/
def preorderFrom (p : EpochId) : ℕ → List EpochId
  | 0 => [p]
  | h + 1 => p :: (preorderFrom (leftChild p) h ++ preorderFrom (rightChild p) h)

/-- Depth-first pre-order list of all identities in the complete binary tree of depth `D`. -/
def preorderList (D : ℕ) : List EpochId := preorderFrom [] D

/-- Identity associated with epoch `t` in a complete binary tree of depth `D` (returning `[]` if
`t ≥ totalEpochs D`). -/
def epochId (D t : ℕ) : EpochId := (preorderList D).getD t []

/-- One DFS key-stack transition corresponding to `FS.Update` (`main.tex:519–532`):
pop the current epoch identity; if it is not a leaf, push its right child and then its left
child onto the top of the stack. -/
def stackStep (D : ℕ) : List EpochId → List EpochId
  | [] => []
  | id :: rest =>
    if id.length < D then
      leftChild id :: rightChild id :: rest
    else
      rest

/-- Key-stack identities after `t` updates starting from the root `[[]]`. -/
def stackIds (D t : ℕ) : List EpochId := (stackStep D)^[t] [[]]

/-- Direct `O(D)` computation of the key-stack identities for offset `k` in the subtree of height
`h` rooted at `p`. -/
def fastStackFrom (p : EpochId) : ℕ → ℕ → List EpochId
  | _, 0 => [p]
  | 0, _ + 1 => []
  | h + 1, k + 1 =>
    if k < totalEpochs h then
      fastStackFrom (leftChild p) h k ++ [rightChild p]
    else
      fastStackFrom (rightChild p) h (k - totalEpochs h)

/-- Direct `O(D)` computation of the key-stack identities at epoch `t` in a depth-`D` tree. -/
def fastStackIds (D t : ℕ) : List EpochId := fastStackFrom [] D t

/-- Subtree expansion of a stack of identities in a depth-`D` tree. -/
def expandStack (D : ℕ) (st : List EpochId) : List EpochId :=
  st.flatMap fun id => preorderFrom id (D - id.length)

/-! ### Basic Properties of `totalEpochs` and `preorderFrom` -/

theorem leftChild_length (id : EpochId) : (leftChild id).length = id.length + 1 := by
  simp [leftChild]

theorem rightChild_length (id : EpochId) : (rightChild id).length = id.length + 1 := by
  simp [rightChild]

theorem isLeaf_eq_decide (D : ℕ) (id : EpochId) : isLeaf D id = decide (D ≤ id.length) := rfl

theorem isLeaf_eq_true_iff (D : ℕ) (id : EpochId) :
    isLeaf D id = true ↔ D ≤ id.length := by
  simp only [isLeaf, decide_eq_true_eq]

theorem isLeaf_eq_false_iff (D : ℕ) (id : EpochId) :
    isLeaf D id = false ↔ id.length < D := by
  simp only [isLeaf, decide_eq_false_iff_not, Nat.not_le]

theorem totalEpochs_eq (D : ℕ) : totalEpochs D = 2 ^ (D + 1) - 1 := rfl

@[simp] theorem totalEpochs_zero : totalEpochs 0 = 1 := rfl

theorem totalEpochs_succ (D : ℕ) :
    totalEpochs (D + 1) = 1 + totalEpochs D + totalEpochs D := by
  have hpow : 1 ≤ 2 ^ (D + 1) := Nat.one_le_pow (D + 1) 2 (by decide)
  simp only [totalEpochs, pow_succ]
  omega

theorem totalEpochs_pos (D : ℕ) : 0 < totalEpochs D := by
  have hpow : 2 ≤ 2 ^ (D + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos D)
  simp only [totalEpochs]
  omega

@[simp] theorem preorderFrom_zero (p : EpochId) : preorderFrom p 0 = [p] := by rfl

@[simp] theorem preorderFrom_succ (p : EpochId) (h : ℕ) :
    preorderFrom p (h + 1) =
      p :: (preorderFrom (leftChild p) h ++ preorderFrom (rightChild p) h) := by rfl

@[simp] theorem length_preorderFrom (p : EpochId) (h : ℕ) :
    (preorderFrom p h).length = totalEpochs h := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    simp only [preorderFrom_succ, List.length_cons, List.length_append, ih, totalEpochs_succ]
    omega

@[simp] theorem length_preorderList (D : ℕ) :
    (preorderList D).length = totalEpochs D :=
  length_preorderFrom [] D

theorem head?_preorderFrom (p : EpochId) (h : ℕ) :
    (preorderFrom p h).head? = some p := by
  cases h <;> rfl

theorem prefix_of_mem_preorderFrom {p id : EpochId} {h : ℕ}
    (hid : id ∈ preorderFrom p h) : p <+: id := by
  induction h generalizing p id with
  | zero =>
    simp only [preorderFrom_zero, List.mem_singleton] at hid
    subst hid
    exact List.prefix_rfl
  | succ h ih =>
    simp only [preorderFrom_succ, List.mem_cons, List.mem_append] at hid
    rcases hid with rfl | hL | hR
    · exact List.prefix_rfl
    · exact (List.prefix_append p [false]).trans (ih hL)
    · exact (List.prefix_append p [true]).trans (ih hR)

theorem length_mem_preorderFrom_le {p id : EpochId} {h : ℕ}
    (hid : id ∈ preorderFrom p h) : id.length ≤ p.length + h := by
  induction h generalizing p id with
  | zero =>
    simp only [preorderFrom_zero, List.mem_singleton] at hid
    subst hid
    simp
  | succ h ih =>
    simp only [preorderFrom_succ, List.mem_cons, List.mem_append] at hid
    rcases hid with rfl | hL | hR
    · omega
    · have := ih hL
      simp only [leftChild, List.length_append, List.length_singleton] at this
      omega
    · have := ih hR
      simp only [rightChild, List.length_append, List.length_singleton] at this
      omega

theorem not_prefix_of_left_right {p u v : EpochId}
    (hu : leftChild p <+: u) (hv : rightChild p <+: v) : ¬ (u <+: v) := by
  intro huv
  have h1 : leftChild p <+: v := hu.trans huv
  obtain ⟨s₁, hs₁⟩ := h1
  obtain ⟨s₂, hs₂⟩ := hv
  have heq : p ++ (false :: s₁) = p ++ (true :: s₂) := by
    simpa only [leftChild, rightChild, List.append_assoc, List.singleton_append] using
      hs₁.trans hs₂.symm
  have htail := List.append_cancel_left heq
  cases htail

theorem not_prefix_of_right_left {p u v : EpochId}
    (hu : rightChild p <+: u) (hv : leftChild p <+: v) : ¬ (u <+: v) := by
  intro huv
  have h1 : rightChild p <+: v := hu.trans huv
  obtain ⟨s₁, hs₁⟩ := h1
  obtain ⟨s₂, hs₂⟩ := hv
  have heq : p ++ (true :: s₁) = p ++ (false :: s₂) := by
    simpa only [leftChild, rightChild, List.append_assoc, List.singleton_append] using
      hs₁.trans hs₂.symm
  have htail := List.append_cancel_left heq
  cases htail

/-- In pre-order traversal of any complete binary subtree, a node appearing strictly after another
node is never a prefix of the earlier node. -/
theorem not_prefix_of_lt_index_preorderFrom {p : EpochId} {h i j : ℕ}
    (hij : i < j) (hj : j < (preorderFrom p h).length) :
    ¬ ((preorderFrom p h)[j] <+: (preorderFrom p h)[i]'(Nat.lt_trans hij hj)) := by
  induction h generalizing p i j with
  | zero =>
    simp only [length_preorderFrom, totalEpochs_zero] at hj
    omega
  | succ h ih =>
    have hj' : j < 1 + totalEpochs h + totalEpochs h := by
      simpa only [length_preorderFrom, totalEpochs_succ] using hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [preorderFrom_succ, List.getElem_cons_zero, List.getElem_cons_succ]
        intro hpre
        have hj'' : j' < (preorderFrom (leftChild p) h ++ preorderFrom (rightChild p) h).length :=
          by simp only [List.length_append, length_preorderFrom]; omega
        have hmem : (preorderFrom (leftChild p) h ++ preorderFrom (rightChild p) h)[j']'hj'' ∈
            preorderFrom (leftChild p) h ++ preorderFrom (rightChild p) h :=
          List.getElem_mem hj''
        set x := (preorderFrom (leftChild p) h ++ preorderFrom (rightChild p) h)[j']'hj''
        have hlen_gt : p.length < x.length := by
          rcases List.mem_append.mp hmem with hL | hR
          · have hpl := (prefix_of_mem_preorderFrom hL).length_le
            simp only [leftChild, List.length_append, List.length_singleton] at hpl
            omega
          · have hpr := (prefix_of_mem_preorderFrom hR).length_le
            simp only [rightChild, List.length_append, List.length_singleton] at hpr
            omega
        have hlen_le : x.length ≤ p.length := hpre.length_le
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
        have hLlen : (preorderFrom (leftChild p) h).length = totalEpochs h :=
          length_preorderFrom _ _
        simp only [preorderFrom_succ, List.getElem_cons_succ]
        by_cases hjL : j' < totalEpochs h
        · have hiL : i' < totalEpochs h := Nat.lt_trans hij' hjL
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact ih hij' (by omega)
        · by_cases hiL : i' < totalEpochs h
          · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            have hRmem :
                (preorderFrom (rightChild p) h)[j' - (preorderFrom (leftChild p) h).length]'(by
                  simp only [length_preorderFrom]; omega) ∈
                preorderFrom (rightChild p) h := List.getElem_mem _
            have hLmem : (preorderFrom (leftChild p) h)[i']'(by omega) ∈
                preorderFrom (leftChild p) h := List.getElem_mem _
            exact not_prefix_of_right_left
              (prefix_of_mem_preorderFrom hRmem) (prefix_of_mem_preorderFrom hLmem)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            exact ih (by omega) (by simp only [length_preorderFrom]; omega)

theorem nodup_preorderFrom (p : EpochId) (h : ℕ) : (preorderFrom p h).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exfalso
    exact not_prefix_of_lt_index_preorderFrom hij hj (by rw [heq])
  · rfl
  · exfalso
    exact not_prefix_of_lt_index_preorderFrom hji hi (by rw [heq])

theorem nodup_preorderList (D : ℕ) : (preorderList D).Nodup :=
  nodup_preorderFrom [] D

theorem epochId_eq_getElem {D t : ℕ} (ht : t < totalEpochs D) :
    epochId D t = (preorderList D)[t]'(by simp [ht]) := by
  simp only [epochId, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [ht] : t < (preorderList D).length), Option.getD_some]

theorem epochId_zero (D : ℕ) : epochId D 0 = [] := by
  rw [epochId_eq_getElem (totalEpochs_pos D)]
  cases D <;> rfl

theorem epochId_length_le {D t : ℕ} (ht : t < totalEpochs D) :
    (epochId D t).length ≤ D := by
  rw [epochId_eq_getElem ht]
  have hmem : (preorderList D)[t]'(by simp [ht]) ∈ preorderFrom [] D := List.getElem_mem _
  simpa using length_mem_preorderFrom_le hmem

/-! ### Key-Stack Evolution Invariants -/

@[simp] theorem stackStep_nil (D : ℕ) : stackStep D [] = [] := by rfl

theorem stackStep_cons_lt {D : ℕ} {id : EpochId} {rest : List EpochId} (hlt : id.length < D) :
    stackStep D (id :: rest) = leftChild id :: rightChild id :: rest := by
  simp [stackStep, hlt]

theorem stackStep_cons_ge {D : ℕ} {id : EpochId} {rest : List EpochId} (hge : D ≤ id.length) :
    stackStep D (id :: rest) = rest := by
  have hnot : ¬ id.length < D := by omega
  simp [stackStep, hnot]

@[simp] theorem stackIds_zero (D : ℕ) : stackIds D 0 = [[]] := by rfl

theorem stackIds_succ (D t : ℕ) : stackIds D (t + 1) = stackStep D (stackIds D t) := by
  simp only [stackIds, Function.iterate_succ_apply']

theorem stackIds_one_of_pos {D : ℕ} (hD : 1 ≤ D) : stackIds D 1 = [[false], [true]] := by
  rw [stackIds_succ, stackIds_zero, stackStep_cons_lt (by simp; omega)]
  rfl

theorem stackStep_preserves_length_le {D : ℕ} {st : List EpochId}
    (h : ∀ id ∈ st, id.length ≤ D) :
    ∀ id ∈ stackStep D st, id.length ≤ D := by
  cases st with
  | nil => simp [stackStep]
  | cons a rest =>
    simp only [stackStep]
    split_ifs with hlt
    · intro id hid
      simp only [List.mem_cons] at hid
      rcases hid with rfl | rfl | hr
      · simp only [leftChild, List.length_append, List.length_singleton]; omega
      · simp only [rightChild, List.length_append, List.length_singleton]; omega
      · exact h id (List.mem_cons_of_mem a hr)
    · intro id hid
      exact h id (List.mem_cons_of_mem a hid)

theorem stackIds_length_mem_le (D t : ℕ) :
    ∀ id ∈ stackIds D t, id.length ≤ D := by
  induction t with
  | zero =>
    intro id hid
    simp only [stackIds, Function.iterate_zero, id_eq, List.mem_singleton] at hid
    subst hid
    exact Nat.zero_le D
  | succ t ih =>
    simpa only [stackIds, Function.iterate_succ_apply'] using
      stackStep_preserves_length_le ih

/-- Expanding a valid stack splits off its top identity and reduces to expanding `stackStep`. -/
theorem expandStack_cons_eq {D : ℕ} {id : EpochId} {rest : List EpochId}
    (hid : id.length ≤ D) :
    expandStack D (id :: rest) = id :: expandStack D (stackStep D (id :: rest)) := by
  simp only [expandStack, stackStep, List.flatMap_cons]
  split_ifs with hlt
  · have hsub : D - id.length = (D - (id.length + 1)) + 1 := by omega
    rw [hsub, preorderFrom_succ]
    simp only [List.flatMap_cons, leftChild, rightChild, List.length_append, List.length_singleton,
      List.cons_append, List.append_assoc]
  · have hsub : D - id.length = 0 := by omega
    rw [hsub, preorderFrom_zero, List.singleton_append]

/-- Core stack invariant: expanding `stackIds D t` produces the suffix `(preorderList D).drop t`. -/
theorem expandStack_stackIds (D t : ℕ) :
    expandStack D (stackIds D t) = (preorderList D).drop t := by
  induction t with
  | zero =>
    simp [expandStack, stackIds, preorderList]
  | succ t ih =>
    rw [stackIds, Function.iterate_succ_apply']
    change expandStack D (stackStep D (stackIds D t)) = (preorderList D).drop (t + 1)
    cases hst : stackIds D t with
    | nil =>
      rw [hst] at ih
      simp only [expandStack, List.flatMap_nil] at ih
      have hdrop : (preorderList D).drop (t + 1) = [] := by
        rw [← List.tail_drop, ← ih]
        rfl
      simp [stackStep, expandStack, hdrop]
    | cons id rest =>
      have hid : id.length ≤ D := stackIds_length_mem_le D t id (by simp [hst])
      have hexp := expandStack_cons_eq (rest := rest) hid
      rw [← hst, ih] at hexp
      have htail := congrArg List.tail hexp
      simpa only [List.tail_drop, List.tail_cons, hst] using htail.symm

/-- For every valid epoch `t < totalEpochs D`, the top of `stackIds D t` is `epochId D t`. -/
theorem stackIds_head? {D t : ℕ} (ht : t < totalEpochs D) :
    (stackIds D t).head? = some (epochId D t) := by
  have hexp := expandStack_stackIds D t
  cases hst : stackIds D t with
  | nil =>
    rw [hst] at hexp
    simp only [expandStack, List.flatMap_nil] at hexp
    have hlen := congrArg List.length hexp
    simp only [List.length_nil, List.length_drop, length_preorderList] at hlen
    omega
  | cons id rest =>
    have hid : id.length ≤ D := stackIds_length_mem_le D t id (by simp [hst])
    rw [hst, expandStack_cons_eq hid] at hexp
    have hhead := congrArg List.head? hexp
    simp only [List.head?_cons, List.head?_drop] at hhead
    rw [epochId_eq_getElem ht]
    rw [List.getElem?_eq_getElem (by simp [ht])] at hhead
    simpa using hhead

theorem stackIds_ne_nil {D t : ℕ} (ht : t < totalEpochs D) :
    stackIds D t ≠ [] := by
  intro hnil
  have h := stackIds_head? ht
  rw [hnil] at h
  cases h

theorem stackIds_totalEpochs (D : ℕ) : stackIds D (totalEpochs D) = [] := by
  have hexp := expandStack_stackIds D (totalEpochs D)
  rw [List.drop_eq_nil_of_le (by simp)] at hexp
  cases hst : stackIds D (totalEpochs D) with
  | nil => rfl
  | cons id rest =>
    have hid : id.length ≤ D := stackIds_length_mem_le D (totalEpochs D) id (by simp [hst])
    rw [hst, expandStack_cons_eq hid] at hexp
    cases hexp

/-- Every identity stored on `stackIds D t` belongs to `(preorderList D).drop t`. -/
theorem mem_drop_of_mem_stackIds {D t : ℕ} {id : EpochId} (hid : id ∈ stackIds D t) :
    id ∈ (preorderList D).drop t := by
  rw [← expandStack_stackIds D t]
  simp only [expandStack, List.mem_flatMap]
  refine ⟨id, hid, ?_⟩
  exact List.mem_of_head? (head?_preorderFrom id (D - id.length))

/-- **Forward-Secrecy Non-Prefix Invariant** (`main.tex:815–816`, Canetti et al. 2003):
for any challenge epoch `t₁` and strictly later break-in epoch `t₂ > t₁`, no identity remaining on
the DFS key stack at epoch `t₂` is a prefix of the identity of epoch `t₁`. -/
theorem not_prefix_of_mem_stackIds {D t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    {id : EpochId} (hid : id ∈ stackIds D t₂) :
    ¬ (id <+: epochId D t₁) := by
  have hmem : id ∈ (preorderList D).drop t₂ := mem_drop_of_mem_stackIds hid
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  rw [List.length_drop, length_preorderList] at hk
  rw [List.getElem_drop] at hget
  have ht₁ : t₁ < totalEpochs D := by omega
  rw [epochId_eq_getElem ht₁, ← hget]
  exact not_prefix_of_lt_index_preorderFrom (by omega) (by simp only [length_preorderFrom]; omega)

/-! ### Stack Height Bound (`≤ D + 1`) -/

private def TailBounded (D : ℕ) : List EpochId → Prop
  | [] => True
  | id :: rest =>
    id.length ≤ D ∧
    (∀ x ∈ rest, 1 ≤ x.length ∧ x.length ≤ id.length) ∧
    rest.Pairwise (fun x y => y.length < x.length)

private theorem tailBounded_step {D : ℕ} {st : List EpochId} (h : TailBounded D st) :
    TailBounded D (stackStep D st) := by
  cases st with
  | nil => trivial
  | cons id rest =>
    rcases h with ⟨hid, hrest, hpair⟩
    simp only [stackStep]
    split_ifs with hlt
    · refine ⟨by simp [leftChild]; omega, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hr
        · simp [leftChild, rightChild]
        · have ⟨h1, h2⟩ := hrest x hr
          simp only [leftChild, List.length_append, List.length_singleton]
          omega
      · refine List.pairwise_cons.mpr ⟨?_, hpair⟩
        intro y hy
        have ⟨_, h2⟩ := hrest y hy
        simp only [rightChild, List.length_append, List.length_singleton]
        omega
    · cases rest with
      | nil => trivial
      | cons r rest' =>
        have hpair' := List.pairwise_cons.mp hpair
        refine ⟨(hrest r (List.mem_cons_self ..)).2.trans hid, ?_, hpair'.2⟩
        intro x hx
        exact ⟨(hrest x (List.mem_cons_of_mem r hx)).1, Nat.le_of_lt (hpair'.1 x hx)⟩

private theorem tailBounded_stackIds (D t : ℕ) : TailBounded D (stackIds D t) := by
  induction t with
  | zero =>
    simp only [stackIds, Function.iterate_zero, id_eq, TailBounded]
    exact ⟨Nat.zero_le D, by simp, List.Pairwise.nil⟩
  | succ t ih =>
    simpa only [stackIds, Function.iterate_succ_apply'] using tailBounded_step ih

private theorem length_le_of_pairwise_gt :
    ∀ (l : List EpochId) (m : ℕ),
      (∀ x ∈ l, 1 ≤ x.length ∧ x.length ≤ m) →
      l.Pairwise (fun x y => y.length < x.length) →
      l.length ≤ m
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hb, hp => by
    have ⟨ha1, ham⟩ := hb a (List.mem_cons_self ..)
    have ⟨hgt, hpl⟩ := List.pairwise_cons.mp hp
    have hl : l.length ≤ a.length - 1 :=
      length_le_of_pairwise_gt l (a.length - 1)
        (fun x hx => ⟨(hb x (List.mem_cons_of_mem a hx)).1, by
          have := hgt x hx; omega⟩)
        hpl
    simp only [List.length_cons]
    omega

/-- The DFS key stack at any epoch `t` holds at most `D + 1` keys. -/
theorem stackIds_length_le (D t : ℕ) : (stackIds D t).length ≤ D + 1 := by
  have htb := tailBounded_stackIds D t
  cases hst : stackIds D t with
  | nil => simp
  | cons id rest =>
    rw [hst] at htb
    rcases htb with ⟨hid, hrest, hpair⟩
    have hrl : rest.length ≤ D :=
      length_le_of_pairwise_gt rest D
        (fun x hx => ⟨(hrest x hx).1, (hrest x hx).2.trans hid⟩) hpair
    simp only [List.length_cons]
    omega

/-! ### Direct `O(D)` Stack Computation (`fastStackIds = stackIds`) -/

private theorem stackStep_append {D : ℕ} {a : EpochId} {s₁ s₂ : List EpochId} :
    stackStep D ((a :: s₁) ++ s₂) = stackStep D (a :: s₁) ++ s₂ := by
  simp only [List.cons_append, stackStep]
  split_ifs <;> rfl

private theorem stackStep_iter_append {D : ℕ} (k : ℕ) {s₁ s₂ : List EpochId}
    (hnonempty : ∀ j < k, (stackStep D)^[j] s₁ ≠ []) :
    (stackStep D)^[k] (s₁ ++ s₂) = (stackStep D)^[k] s₁ ++ s₂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hnonempty j (Nat.lt_succ_of_lt hj))]
    have hne : (stackStep D)^[k] s₁ ≠ [] := hnonempty k (Nat.lt_succ_self k)
    cases hcur : (stackStep D)^[k] s₁ with
    | nil => exact absurd hcur hne
    | cons a rest => exact stackStep_append

private theorem fastStackFrom_ne_nil {p : EpochId} {h j : ℕ} (hj : j < totalEpochs h) :
    fastStackFrom p h j ≠ [] := by
  induction h generalizing p j with
  | zero =>
    simp only [totalEpochs_zero] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [fastStackFrom]
  | succ h ih =>
    cases j with
    | zero => simp [fastStackFrom]
    | succ j' =>
      simp only [fastStackFrom]
      split_ifs with hlt
      · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      · have htot := totalEpochs_succ h
        exact ih (p := rightChild p) (j := j' - totalEpochs h) (by omega)

private theorem fastStackFrom_totalEpochs (p : EpochId) (h : ℕ) :
    fastStackFrom p h (totalEpochs h) = [] := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    have htot := totalEpochs_succ h
    have hpos : 0 < totalEpochs (h + 1) := totalEpochs_pos _
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm]
    simp only [fastStackFrom]
    have hge : ¬ (m < totalEpochs h) := by omega
    rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt hge)]
    have hdiff : m - totalEpochs h = totalEpochs h := by omega
    rw [hdiff]
    exact ih (rightChild p)

private theorem stackStep_iter_sub {p : EpochId} {h : ℕ} :
    ∀ k ≤ totalEpochs h,
      (stackStep (p.length + h))^[k] [p] = fastStackFrom p h k := by
  induction h generalizing p with
  | zero =>
    intro k hk
    simp only [totalEpochs_zero] at hk
    cases k with
    | zero => rfl
    | succ k' =>
      have hk0 : k' = 0 := by omega
      subst hk0
      simp [fastStackFrom, stackStep]
  | succ h ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      have hstep : stackStep (p.length + (h + 1)) [p] = [leftChild p, rightChild p] := by
        simp only [stackStep, Nat.lt_add_of_pos_right (Nat.succ_pos h), ↓reduceIte]
      rw [Function.iterate_succ_apply, hstep]
      have hlenL : (leftChild p).length + h = p.length + (h + 1) := by
        simp only [leftChild, List.length_append, List.length_singleton]; omega
      have hlenR : (rightChild p).length + h = p.length + (h + 1) := by
        simp only [rightChild, List.length_append, List.length_singleton]; omega
      have hnonemptyL : ∀ j < totalEpochs h,
          (stackStep (p.length + (h + 1)))^[j] [leftChild p] ≠ [] := by
        intro j hj
        rw [← hlenL, ih j (Nat.le_of_lt hj)]
        exact fastStackFrom_ne_nil hj
      simp only [fastStackFrom]
      split_ifs with hlt
      · have happ := stackStep_iter_append (D := p.length + (h + 1)) k'
          (s₁ := [leftChild p]) (s₂ := [rightChild p])
          (fun j hj => hnonemptyL j (Nat.lt_trans hj hlt))
        simpa only [List.singleton_append, ← hlenL, ih k' (Nat.le_of_lt hlt)] using happ
      · have hsplit : k' = (k' - totalEpochs h) + totalEpochs h := by omega
        have hleftDone :
            (stackStep (p.length + (h + 1)))^[totalEpochs h] [leftChild p] = [] := by
          rw [← hlenL, ih (totalEpochs h) (le_refl _)]
          exact fastStackFrom_totalEpochs (leftChild p) h
        have happ := stackStep_iter_append (D := p.length + (h + 1)) (totalEpochs h)
          (s₁ := [leftChild p]) (s₂ := [rightChild p]) hnonemptyL
        have hrem : k' - totalEpochs h ≤ totalEpochs h := by
          have := totalEpochs_succ h
          omega
        calc (stackStep (p.length + (h + 1)))^[k'] [leftChild p, rightChild p]
            = (stackStep (p.length + (h + 1)))^[k' - totalEpochs h]
                ((stackStep (p.length + (h + 1)))^[totalEpochs h]
                  ([leftChild p] ++ [rightChild p])) := by
              rw [← Function.iterate_add_apply, ← hsplit]; rfl
          _ = (stackStep (p.length + (h + 1)))^[k' - totalEpochs h] [rightChild p] := by
              rw [happ, hleftDone, List.nil_append]
          _ = fastStackFrom (rightChild p) h (k' - totalEpochs h) := by
              rw [← hlenR]
              exact ih (k' - totalEpochs h) hrem

@[simp] theorem fastStackFrom_zero (p : EpochId) (h : ℕ) : fastStackFrom p h 0 = [p] := by
  cases h <;> rfl

theorem fastStackFrom_succ_succ (p : EpochId) (h k : ℕ) :
    fastStackFrom p (h + 1) (k + 1) =
      if k < totalEpochs h then
        fastStackFrom (leftChild p) h k ++ [rightChild p]
      else
        fastStackFrom (rightChild p) h (k - totalEpochs h) := by rfl

theorem fastStackIds_def (D t : ℕ) : fastStackIds D t = fastStackFrom [] D t := by rfl

/-- `fastStackIds D t` agrees with `stackIds D t` for every `t ≤ totalEpochs D`. -/
theorem fastStackIds_eq_stackIds {D t : ℕ} (ht : t ≤ totalEpochs D) :
    fastStackIds D t = stackIds D t := by
  have h := stackStep_iter_sub (p := []) (h := D) t ht
  simpa only [List.length_nil, Nat.zero_add, fastStackIds, stackIds] using h.symm

/-- Direct `O(D)` computation of `epochId` in the subtree of height `h` rooted at `p`. -/
def fastEpochIdFrom (p : EpochId) : ℕ → ℕ → EpochId
  | _, 0 => p
  | 0, _ + 1 => []
  | h + 1, k + 1 =>
    if k < totalEpochs h then
      fastEpochIdFrom (leftChild p) h k
    else
      fastEpochIdFrom (rightChild p) h (k - totalEpochs h)

/-- Direct `O(D)` computation of the identity associated with epoch `t` in a depth-`D` tree. -/
def fastEpochId (D t : ℕ) : EpochId := fastEpochIdFrom [] D t

theorem fastEpochId_def (D t : ℕ) : fastEpochId D t = fastEpochIdFrom [] D t := by rfl

@[simp] theorem fastEpochIdFrom_zero (p : EpochId) (h : ℕ) :
    fastEpochIdFrom p h 0 = p := by
  cases h <;> rfl

@[simp] theorem fastEpochIdFrom_zero_right (p : EpochId) (k : ℕ) :
    fastEpochIdFrom p 0 (k + 1) = [] := by rfl

theorem fastEpochIdFrom_succ_succ (p : EpochId) (h k : ℕ) :
    fastEpochIdFrom p (h + 1) (k + 1) =
      if k < totalEpochs h then
        fastEpochIdFrom (leftChild p) h k
      else
        fastEpochIdFrom (rightChild p) h (k - totalEpochs h) := by rfl

theorem fastEpochIdFrom_eq_getD (p : EpochId) (h k : ℕ) :
    fastEpochIdFrom p h k = (preorderFrom p h).getD k [] := by
  induction h generalizing p k with
  | zero =>
    cases k <;> simp [fastEpochIdFrom, preorderFrom]
  | succ h ih =>
    cases k with
    | zero =>
      simp [fastEpochIdFrom, preorderFrom]
    | succ k =>
      simp only [fastEpochIdFrom, preorderFrom_succ, List.getD_cons_succ]
      split_ifs with hk
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simpa [length_preorderFrom] using hk),
          ← List.getD_eq_getElem?_getD, ih]
      · have hge : (preorderFrom (leftChild p) h).length ≤ k := by
          simpa [length_preorderFrom] using Nat.le_of_not_lt hk
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
          length_preorderFrom, ← List.getD_eq_getElem?_getD, ih]

/-- `fastEpochId D t` agrees with `epochId D t` for every `D` and `t`. -/
theorem fastEpochId_eq_epochId (D t : ℕ) : fastEpochId D t = epochId D t :=
  fastEpochIdFrom_eq_getD [] D t

/-! ### Concrete Verification of Figure 1 (`D = 2`, Epochs `0..6`) -/

/-- Exact pre-order enumeration of Figure 1 (`main.tex:556–586`, `D = 2`). -/
theorem preorderList_two :
    preorderList 2 =
      [[], [false], [false, false], [false, true], [true], [true, false], [true, true]] := by
  rfl

/-- Exact key-stack evolution matching Figure 1 caption (`main.tex:584`):
epoch `0` holds `[0]`, epoch `1` holds `[1, 4]`, epoch `2` holds `[2, 3, 4]`. -/
theorem figure1_stack_trace :
    stackIds 2 0 = [[]] ∧
    stackIds 2 1 = [[false], [true]] ∧
    stackIds 2 2 = [[false, false], [false, true], [true]] ∧
    stackIds 2 3 = [[false, true], [true]] ∧
    stackIds 2 4 = [[true]] ∧
    stackIds 2 5 = [[true, false], [true, true]] ∧
    stackIds 2 6 = [[true, true]] := by
  decide

end Papers.arxiv_2603_12871
