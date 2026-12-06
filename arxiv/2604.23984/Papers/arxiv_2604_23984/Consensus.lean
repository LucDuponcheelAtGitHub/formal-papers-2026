module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Koshkarov, Nadia Tahiri,
   "Polynomial-time completion of phylogenetic tree sets", arXiv:2604.23984,
   https://arxiv.org/abs/2604.23984. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23984.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MCS Selection, Theorem 1 (Local Optimality), and Weighted Majority-Rule Consensus

Formalizes MCS selection, Theorem 1 (`theorem:optimal`), and overlap-weighted majority-rule
consensus from Sections 3–4 (`submission.tex:188-245, 308-328`) of Koshkarov and Tahiri,
*Polynomial-time completion of phylogenetic tree sets* (`arXiv:2604.23984`), on standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2604_23984.PhyloTree.findCladePos`: clade position lookup.
* `Papers.arxiv_2604_23984.mcsCandidateLeafSets`, `leafSetFreq`, `filteredLeafSets`,
  `selectThreshold`, `selectMCSLeafSetAt`, `selectMCSLeafSet`, `selectMCSSequence`:
  adaptive-threshold MCS selection with lexicographic tie-breaking.
* `Papers.arxiv_2604_23984.contributingIndices`, `sourceWeight`, `splitWeightedFreq`,
  `consensusEdgeLen`, `consensusConnLen`, `treeOfLaminar`, `buildConsensusSubtree`:
  overlap-weighted majority-rule consensus subtree construction.

## Main results

* `Papers.arxiv_2604_23984.PhyloTree.pos_eq_of_subtreeAt_leaves_eq`, `clades_laminar`,
  `card_internalClades_le`: clade uniqueness, laminarity, and binary internal-clade bound.
* `Papers.arxiv_2604_23984.theorem_local_optimality`, `theorem_local_optimality_adaptive`,
  `selectMCSSequence_perm_invariant`: Theorem 1 (`theorem:optimal`) and permutation invariance.
* `Papers.arxiv_2604_23984.majorityRule_compatible`, `buildConsensusSubtree_spec`,
  `buildConsensusSubtree_perm_invariant`: split compatibility, consensus well-formedness, and
  permutation invariance.
-/

public section

namespace Papers.arxiv_2604_23984

/-! ### Part 1: Clade and Subtree Uniqueness Lemmas -/

namespace PhyloTree

variable {α : Type*}

private theorem sizeOf_snd_lt_node {cs : List (ℝ × PhyloTree α)} {p : ℝ × PhyloTree α}
    (hp : p ∈ cs) : sizeOf p.2 < sizeOf (PhyloTree.node cs) := by
  have h1 : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  rcases p with ⟨w, t⟩
  simp only [Prod.mk.sizeOf_spec, PhyloTree.node.sizeOf_spec] at h1 ⊢; omega

private theorem leafListAux_nil : leafListAux ([] : List (ℝ × PhyloTree α)) = [] := rfl
private theorem leafListAux_cons (w : ℝ) (t : PhyloTree α) (r) :
    leafListAux ((w, t) :: r) = t.leafList ++ leafListAux r := rfl
private theorem leaves_leaf [DecidableEq α] (a : α) : (PhyloTree.leaf a).leaves = {a} := by
  change [a].toFinset = {a}; simp
private theorem uniqueLeaves_leaf (a : α) : (PhyloTree.leaf a).UniqueLeaves :=
  List.nodup_singleton a
private theorem subtreeAt_nil (T : PhyloTree α) : T.subtreeAt [] = some T := rfl
private theorem subtreeAt_leaf_cons (a : α) (k : ℕ) (r : TreePos) :
    (PhyloTree.leaf a).subtreeAt (k :: r) = none := rfl
private theorem subtreeAt_node_cons (cs : List (ℝ × PhyloTree α)) (k : ℕ) (r : TreePos) :
    (PhyloTree.node cs).subtreeAt (k :: r) =
      match cs[k]? with | none => none | some (_, c) => c.subtreeAt r := rfl
private theorem edgeLen_node_sing (cs : List (ℝ × PhyloTree α)) (k : ℕ) :
    (PhyloTree.node cs).edgeLen [k] =
      match cs[k]? with | none => 0 | some (w, _) => w := rfl
private theorem edgeLen_node_cons₂ (cs : List (ℝ × PhyloTree α)) (k j : ℕ) (r : TreePos) :
    (PhyloTree.node cs).edgeLen (k :: j :: r) =
      match cs[k]? with | none => 0 | some (_, c) => c.edgeLen (j :: r) := rfl
private theorem clades_leaf [DecidableEq α] (a : α) : (PhyloTree.leaf a).clades = {{a}} := rfl
private theorem clades_node [DecidableEq α] (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).clades = insert (PhyloTree.node cs).leaves (cladesAux cs) := rfl
private theorem cladesAux_nil [DecidableEq α] :
    cladesAux ([] : List (ℝ × PhyloTree α)) = ∅ := rfl
private theorem cladesAux_cons [DecidableEq α] (w : ℝ) (t : PhyloTree α) (r) :
    cladesAux ((w, t) :: r) = t.clades ∪ cladesAux r := rfl
private theorem nodeCount_leaf (a : α) : (PhyloTree.leaf a).nodeCount = 1 := rfl
private theorem nodeCount_node (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).nodeCount = 1 + nodeCountAux cs := rfl
private theorem nodeCountAux_nil : nodeCountAux ([] : List (ℝ × PhyloTree α)) = 0 := rfl
private theorem nodeCountAux_cons (w : ℝ) (t : PhyloTree α) (r) :
    nodeCountAux ((w, t) :: r) = t.nodeCount + nodeCountAux r := rfl

private theorem uniqueLeaves_of_nodup_leafListAux :
    ∀ {cs : List (ℝ × PhyloTree α)}, (leafListAux cs).Nodup → ∀ p ∈ cs, p.2.UniqueLeaves
  | [], _, _, h => nomatch h
  | (_, _) :: rest, hnd, q, hq => by
    rw [leafListAux_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hnd.1
    · exact uniqueLeaves_of_nodup_leafListAux hnd.2.1 q hq'

private theorem disjoint_leaves_of_nodup_leafListAux [DecidableEq α] :
    ∀ {cs : List (ℝ × PhyloTree α)}, (leafListAux cs).Nodup →
    ∀ {k₁ k₂ : ℕ} {w₁ w₂ : ℝ} {t₁ t₂ : PhyloTree α},
    cs[k₁]? = some (w₁, t₁) → cs[k₂]? = some (w₂, t₂) → k₁ ≠ k₂ → Disjoint t₁.leaves t₂.leaves
  | [], _, _, _, _, _, _, _, h₁, _, _ => by simp at h₁
  | (_, _) :: _, hnd, 0, 0, _, _, _, _, _, _, hne => absurd rfl hne
  | (_, _) :: rest, hnd, 0, k₂ + 1, _, w₂, _, t₂, h₁, h₂, _ => by
    rw [leafListAux_cons, List.nodup_append] at hnd
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨_, rfl⟩
    exact Finset.disjoint_left.mpr fun a ha₁ ha₂ => hnd.2.2 a (List.mem_toFinset.mp ha₁) a
      (mem_leafListAux_iff.mpr ⟨(w₂, t₂), List.mem_of_getElem? (by simpa using h₂),
        List.mem_toFinset.mp ha₂⟩) rfl
  | (_, _) :: rest, hnd, k₁ + 1, 0, _, _, _, _, h₁, h₂, _ =>
    (disjoint_leaves_of_nodup_leafListAux hnd h₂ h₁ (Nat.succ_ne_zero _).symm).symm
  | (_, _) :: rest, hnd, k₁ + 1, k₂ + 1, _, _, _, _, h₁, h₂, hne => by
    rw [leafListAux_cons, List.nodup_append] at hnd
    exact disjoint_leaves_of_nodup_leafListAux hnd.2.1 (by simpa using h₁) (by simpa using h₂)
      (fun h => hne (congrArg Nat.succ h))

private theorem subtreeAt_hereditary {P : PhyloTree α → Prop}
    (hstep : ∀ cs p, p ∈ cs → P (.node cs) → P p.2)
    {T S : PhyloTree α} {p : TreePos} (hP : P T) (h : T.subtreeAt p = some S) : P S := by
  match T, p with
  | _, [] => rw [subtreeAt_nil, Option.some.injEq] at h; exact h ▸ hP
  | .leaf _, _ :: _ => rw [subtreeAt_leaf_cons] at h; cases h
  | .node cs, k :: rest =>
    rw [subtreeAt_node_cons] at h
    cases hget : cs[k]? with
    | none => simp [hget] at h
    | some pair =>
      rcases pair with ⟨w, child⟩; simp only [hget] at h
      have hmem : (w, child) ∈ cs := List.mem_of_getElem? hget
      exact subtreeAt_hereditary hstep (hstep cs (w, child) hmem hP) h
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

/-- Every subtree of `T` has leaf set contained in `T.leaves`. -/
theorem subtreeAt_leaves_subset [DecidableEq α] {T S : PhyloTree α} {p : TreePos}
    (h : T.subtreeAt p = some S) : S.leaves ⊆ T.leaves :=
  subtreeAt_hereditary (P := fun R => R.leaves ⊆ T.leaves)
    (fun _ p hp hsub _ ha => hsub (mem_leaves_node_iff.mpr ⟨p, hp, ha⟩)) Finset.Subset.rfl h

/-- Every subtree of a proper tree is proper. -/
theorem subtreeAt_isProper {T S : PhyloTree α} {p : TreePos}
    (hprop : T.IsProper) (h : T.subtreeAt p = some S) : S.IsProper :=
  subtreeAt_hereditary (fun cs p hp hP => ((isProper_node_iff cs).mp hP).2 p hp) hprop h

/-- Incoming branch length of any valid non-root position is strictly positive under positive
branch lengths. -/
theorem edgeLen_pos_of_subtreeAt {T S : PhyloTree α} {p : TreePos}
    (hpos : T.HasPosBranches) (hsub : T.subtreeAt p = some S) (hne : p ≠ []) :
    0 < T.edgeLen p := by
  match T, p with
  | _, [] => exact absurd rfl hne
  | .leaf _, _ :: _ => rw [subtreeAt_leaf_cons] at hsub; cases hsub
  | .node cs, k :: rest =>
    rw [hasPosBranches_node_iff] at hpos; rw [subtreeAt_node_cons] at hsub
    cases hget : cs[k]? with
    | none => simp [hget] at hsub
    | some pair =>
      rcases pair with ⟨w, child⟩; simp only [hget] at hsub
      have hmem : (w, child) ∈ cs := List.mem_of_getElem? hget
      cases rest with
      | nil => rw [edgeLen_node_sing, hget]; exact (hpos (w, child) hmem).1
      | cons j tl =>
        rw [edgeLen_node_cons₂, hget]
        exact edgeLen_pos_of_subtreeAt (hpos (w, child) hmem).2 hsub (List.cons_ne_nil j tl)
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

mutual
/-- Find a node position in `T` whose rooted subtree has leaf set `A`, if `A ∈ T.clades`. -/
@[expose] def findCladePos [DecidableEq α] : PhyloTree α → Finset α → Option TreePos
  | .leaf a, A => if ({a} : Finset α) = A then some [] else none
  | .node cs, A =>
    if (PhyloTree.node cs).leaves = A then some [] else findCladePosAux cs A 0

/-- Helper searching child subtrees for clade `A` starting at index `idx`. -/
@[expose] def findCladePosAux [DecidableEq α] :
    List (ℝ × PhyloTree α) → Finset α → ℕ → Option TreePos
  | [], _, _ => none
  | (_, t) :: rest, A, idx =>
    match findCladePos t A with
    | some p => some (idx :: p)
    | none => findCladePosAux rest A (idx + 1)
end

mutual
/-- `findCladePos T A` succeeds iff `A ∈ T.clades`. -/
theorem findCladePos_isSome_iff [DecidableEq α] (T : PhyloTree α) (A : Finset α) :
    (T.findCladePos A).isSome ↔ A ∈ T.clades := by
  match T with
  | .leaf a =>
    rw [clades_leaf]
    by_cases h : ({a} : Finset α) = A
    · subst h; simp [findCladePos]
    · simp [findCladePos, h, Ne.symm h]
  | .node cs =>
    rw [clades_node]; simp only [findCladePos, Finset.mem_insert]
    by_cases h : (PhyloTree.node cs).leaves = A
    · subst h; simp
    · simp [h, Ne.symm h, findCladePosAux_isSome_iff cs A 0]

private theorem findCladePosAux_isSome_iff [DecidableEq α]
    (cs : List (ℝ × PhyloTree α)) (A : Finset α) (idx : ℕ) :
    (findCladePosAux cs A idx).isSome ↔ A ∈ cladesAux cs := by
  match cs with
  | [] => rw [cladesAux_nil]; simp [findCladePosAux]
  | (_, t) :: rest =>
    rw [cladesAux_cons]; simp only [findCladePosAux, Finset.mem_union]
    cases hfp : findCladePos t A with
    | some p => simp [(findCladePos_isSome_iff t A).mp (by simp [hfp])]
    | none =>
      have hnA : A ∉ t.clades := fun hA => by
        have := (findCladePos_isSome_iff t A).mpr hA; simp [hfp] at this
      simp [hnA, findCladePosAux_isSome_iff rest A (idx + 1)]
end

mutual
/-- Whenever `T.findCladePos A = some p`, `T.subtreeAt p` exists and has leaf set `A`. -/
theorem subtreeAt_findCladePos [DecidableEq α] {T : PhyloTree α} {A : Finset α} {p : TreePos}
    (h : T.findCladePos A = some p) : ∃ S, T.subtreeAt p = some S ∧ S.leaves = A := by
  match T with
  | .leaf a =>
    simp only [findCladePos] at h
    by_cases hA : ({a} : Finset α) = A
    · simp only [hA, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨.leaf a, rfl, by rw [leaves_leaf, hA]⟩
    · simp [hA] at h
  | .node cs =>
    simp only [findCladePos] at h
    by_cases hA : (PhyloTree.node cs).leaves = A
    · simp only [hA, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨.node cs, rfl, hA⟩
    · simp only [hA, ↓reduceIte] at h
      obtain ⟨k, q, rfl, w, t, hget, S, hsub, hleaves⟩ := subtreeAt_findCladePosAux cs A 0 h
      exact ⟨S, by rw [subtreeAt_node_cons, zero_add, hget]; exact hsub, hleaves⟩

private theorem subtreeAt_findCladePosAux [DecidableEq α]
    (cs : List (ℝ × PhyloTree α)) (A : Finset α) (idx : ℕ) {p : TreePos}
    (hp : findCladePosAux cs A idx = some p) :
    ∃ k q, p = (idx + k) :: q ∧
      ∃ w t, cs[k]? = some (w, t) ∧ ∃ S, t.subtreeAt q = some S ∧ S.leaves = A := by
  match cs with
  | [] => simp [findCladePosAux] at hp
  | (w, t) :: rest =>
    simp only [findCladePosAux] at hp
    cases hfp : findCladePos t A with
    | some q =>
      rw [hfp] at hp; injection hp with hp'
      obtain ⟨S, hsub, hleaves⟩ := subtreeAt_findCladePos hfp
      exact ⟨0, q, by simpa using hp'.symm, w, t, by simp, S, hsub, hleaves⟩
    | none =>
      rw [hfp] at hp
      obtain ⟨k, q, hp', w', t', hget, S, hsub, hleaves⟩ :=
        subtreeAt_findCladePosAux rest A (idx + 1) hp
      exact ⟨k + 1, q, by rw [hp']; congr 1; omega, w', t', by simpa using hget, S, hsub, hleaves⟩
end

private theorem mem_cladesAux_iff [DecidableEq α] :
    ∀ {cs : List (ℝ × PhyloTree α)} {A : Finset α},
      A ∈ cladesAux cs ↔ ∃ p ∈ cs, A ∈ p.2.clades
  | [], _ => by rw [cladesAux_nil]; simp
  | (_, t) :: rest, A => by rw [cladesAux_cons]; simp [mem_cladesAux_iff]

/-- The leaf set of any subtree of `T` belongs to `T.clades`. -/
theorem leaves_mem_clades_of_subtreeAt [DecidableEq α] {T S : PhyloTree α} {p : TreePos}
    (h : T.subtreeAt p = some S) : S.leaves ∈ T.clades := by
  match T, p with
  | .leaf a, [] =>
    rw [subtreeAt_nil, Option.some.injEq] at h; subst h; rw [clades_leaf, leaves_leaf]; simp
  | .node cs, [] =>
    rw [subtreeAt_nil,
      Option.some.injEq] at h; subst h; rw [clades_node]; exact Finset.mem_insert_self _ _
  | .leaf _, _ :: _ => rw [subtreeAt_leaf_cons] at h; cases h
  | .node cs, k :: rest =>
    rw [subtreeAt_node_cons] at h
    cases hget : cs[k]? with
    | none => simp [hget] at h
    | some pair =>
      rcases pair with ⟨w, child⟩; simp only [hget] at h
      have hmem : (w, child) ∈ cs := List.mem_of_getElem? hget
      rw [clades_node]
      exact Finset.mem_insert_of_mem
        (mem_cladesAux_iff.mpr ⟨(w, child), hmem, leaves_mem_clades_of_subtreeAt h⟩)
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

/-- `A ∈ T.clades` iff `A` is the leaf set of some rooted subtree of `T`. -/
theorem mem_clades_iff [DecidableEq α] {T : PhyloTree α} {A : Finset α} :
    A ∈ T.clades ↔ ∃ p S, T.subtreeAt p = some S ∧ S.leaves = A := by
  constructor
  · intro hA
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((findCladePos_isSome_iff T A).mpr hA)
    obtain ⟨S, hsub, hleaves⟩ := subtreeAt_findCladePos hp; exact ⟨p, S, hsub, hleaves⟩
  · rintro ⟨_, _, hsub, rfl⟩; exact leaves_mem_clades_of_subtreeAt hsub

/-- Every clade of `T` is a subset of `T.leaves`. -/
theorem mem_clades_subset_leaves [DecidableEq α] {T : PhyloTree α} {C : Finset α}
    (hC : C ∈ T.clades) : C ⊆ T.leaves := by
  obtain ⟨_, _, hsub, rfl⟩ := mem_clades_iff.mp hC; exact subtreeAt_leaves_subset hsub

/-- Every single leaf `{a}` (`a ∈ T.leaves`) is a clade of `T`. -/
theorem singleton_mem_clades_of_mem_leaves [DecidableEq α] {T : PhyloTree α} {a : α}
    (ha : a ∈ T.leaves) : {a} ∈ T.clades := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
    ((leafPos_isSome_iff a T).mpr (List.mem_toFinset.mp ha))
  simpa [leaves_leaf] using leaves_mem_clades_of_subtreeAt (subtreeAt_leafPos hp)

private theorem not_leaves_subset_child [DecidableEq α] {cs : List (ℝ × PhyloTree α)}
    (hprop : (PhyloTree.node cs).IsProper) (hu : (PhyloTree.node cs).UniqueLeaves)
    {k : ℕ} {w : ℝ} {child : PhyloTree α} (hget : cs[k]? = some (w, child)) :
    ¬ (PhyloTree.node cs).leaves ⊆ child.leaves := by
  intro hsub; rw [isProper_node_iff] at hprop
  let k' : ℕ := if k = 0 then 1 else 0
  have hk'_lt : k' < cs.length := by dsimp [k']; split_ifs <;> omega
  have hne : k' ≠ k := by dsimp [k']; split_ifs <;> omega
  have hmem' : cs[k'] ∈ cs := List.getElem_mem hk'_lt
  obtain ⟨b, hb⟩ := (hprop.2 cs[k'] hmem').leaves_nonempty
  exact Finset.disjoint_left.mp
    (disjoint_leaves_of_nodup_leafListAux hu (List.getElem?_eq_getElem hk'_lt) hget hne) hb
    (hsub (mem_leaves_node_iff.mpr ⟨cs[k'], hmem', hb⟩))

private theorem not_leaves_eq_subtreeAt_cons [DecidableEq α] {cs : List (ℝ × PhyloTree α)}
    (hprop : (PhyloTree.node cs).IsProper) (hu : (PhyloTree.node cs).UniqueLeaves)
    {k : ℕ} {rest : TreePos} {S : PhyloTree α}
    (h : (PhyloTree.node cs).subtreeAt (k :: rest) = some S) :
    (PhyloTree.node cs).leaves ≠ S.leaves := by
  intro heq; rw [subtreeAt_node_cons] at h
  cases hget : cs[k]? with
  | none => simp [hget] at h
  | some pair =>
    rcases pair with ⟨w, child⟩; simp only [hget] at h
    exact not_leaves_subset_child hprop hu hget (heq ▸ subtreeAt_leaves_subset h)

/-- In a proper tree with unique leaves, two positions with the same subtree leaf set are equal. -/
theorem pos_eq_of_subtreeAt_leaves_eq [DecidableEq α]
    {T S₁ S₂ : PhyloTree α} {p₁ p₂ : TreePos}
    (hprop : T.IsProper) (hu : T.UniqueLeaves)
    (h₁ : T.subtreeAt p₁ = some S₁) (h₂ : T.subtreeAt p₂ = some S₂)
    (heq : S₁.leaves = S₂.leaves) : p₁ = p₂ := by
  match T, p₁, p₂ with
  | _, [], [] => rfl
  | .leaf _, [], _ :: _ => rw [subtreeAt_leaf_cons] at h₂; cases h₂
  | .leaf _, _ :: _, _ => rw [subtreeAt_leaf_cons] at h₁; cases h₁
  | .node cs, [], k :: rest =>
    rw [subtreeAt_nil, Option.some.injEq] at h₁; subst h₁
    exact absurd heq (not_leaves_eq_subtreeAt_cons hprop hu h₂)
  | .node cs, k :: rest, [] =>
    rw [subtreeAt_nil, Option.some.injEq] at h₂; subst h₂
    exact absurd heq.symm (not_leaves_eq_subtreeAt_cons hprop hu h₁)
  | .node cs, k₁ :: r₁, k₂ :: r₂ =>
    rw [isProper_node_iff] at hprop; rw [subtreeAt_node_cons] at h₁ h₂
    cases hget₁ : cs[k₁]? with
    | none => simp [hget₁] at h₁
    | some pair₁ =>
      rcases pair₁ with ⟨w₁, c₁⟩; simp only [hget₁] at h₁
      cases hget₂ : cs[k₂]? with
      | none => simp [hget₂] at h₂
      | some pair₂ =>
        rcases pair₂ with ⟨w₂, c₂⟩; simp only [hget₂] at h₂
        have hmem₁ : (w₁, c₁) ∈ cs := List.mem_of_getElem? hget₁
        by_cases hk : k₁ = k₂
        · subst hk; rw [hget₁] at hget₂; injection hget₂ with hpair
          injection hpair with _ hc; subst hc
          rw [pos_eq_of_subtreeAt_leaves_eq (hprop.2 (w₁, c₁) hmem₁)
            (uniqueLeaves_of_nodup_leafListAux hu (w₁, c₁) hmem₁) h₁ h₂ heq]
        · exfalso
          obtain ⟨a, ha⟩ := (subtreeAt_isProper (hprop.2 (w₁, c₁) hmem₁) h₁).leaves_nonempty
          exact Finset.disjoint_left.mp (disjoint_leaves_of_nodup_leafListAux hu hget₁ hget₂ hk)
            (subtreeAt_leaves_subset h₁ ha) (subtreeAt_leaves_subset h₂ (heq ▸ ha))
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem₁

/-- Clades of a tree with unique leaves form a laminar family. -/
theorem clades_laminar [DecidableEq α] {T : PhyloTree α} (hu : T.UniqueLeaves)
    {C₁ C₂ : Finset α} (h₁ : C₁ ∈ T.clades) (h₂ : C₂ ∈ T.clades) :
    Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ := by
  match T with
  | .leaf a =>
    rw [clades_leaf, Finset.mem_singleton] at h₁ h₂; subst h₁; subst h₂
    exact Or.inr (Or.inl Finset.Subset.rfl)
  | .node cs =>
    have h₁' := h₁; have h₂' := h₂
    rw [clades_node, Finset.mem_insert] at h₁' h₂'
    rcases h₁' with rfl | h₁a
    · exact Or.inr (Or.inr (mem_clades_subset_leaves h₂))
    · rcases h₂' with rfl | h₂a
      · exact Or.inr (Or.inl (mem_clades_subset_leaves h₁))
      · obtain ⟨p₁, hp₁, hC₁⟩ := mem_cladesAux_iff.mp h₁a
        obtain ⟨p₂, hp₂, hC₂⟩ := mem_cladesAux_iff.mp h₂a
        obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hp₁
        obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hp₂
        by_cases hk : k₁ = k₂
        · subst hk; have hmem : cs[k₁] ∈ cs := List.getElem_mem hk₁
          exact clades_laminar (uniqueLeaves_of_nodup_leafListAux hu cs[k₁] hmem) hC₁ hC₂
        · left
          exact (disjoint_leaves_of_nodup_leafListAux hu
            (List.getElem?_eq_getElem hk₁) (List.getElem?_eq_getElem hk₂) hk).mono
            (mem_clades_subset_leaves hC₁) (mem_clades_subset_leaves hC₂)
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

mutual
/-- The number of clades of any tree is at most its node count. -/
theorem card_clades_le_nodeCount [DecidableEq α] (T : PhyloTree α) :
    T.clades.card ≤ T.nodeCount := by
  match T with
  | .leaf a => rw [clades_leaf, nodeCount_leaf]; simp
  | .node cs =>
    rw [clades_node, nodeCount_node]
    have h1 := Finset.card_insert_le (PhyloTree.node cs).leaves (cladesAux cs)
    have h2 := card_cladesAux_le_nodeCountAux cs; omega

private theorem card_cladesAux_le_nodeCountAux [DecidableEq α]
    (cs : List (ℝ × PhyloTree α)) : (cladesAux cs).card ≤ nodeCountAux cs := by
  match cs with
  | [] => rw [cladesAux_nil, nodeCountAux_nil]; simp
  | (_, t) :: rest =>
    rw [cladesAux_cons, nodeCountAux_cons]
    have h1 := Finset.card_union_le t.clades (cladesAux rest)
    have h2 := card_clades_le_nodeCount t
    have h3 := card_cladesAux_le_nodeCountAux rest; omega
end

/-- A rooted binary tree with unique leaves has at most `|L(T)| - 1` non-trivial internal clades
(used in Lemma 2, `submission.tex:357`). -/
theorem card_internalClades_le [DecidableEq α] {T : PhyloTree α}
    (hb : T.IsBinary) (hu : T.UniqueLeaves) :
    T.internalClades.card ≤ T.leaves.card - 1 := by
  let singletons : Finset (Finset α) := T.leaves.image fun a => {a}
  have hsing_sub : singletons ⊆ T.clades := fun C hC => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC; exact singleton_mem_clades_of_mem_leaves ha
  have hdisj : Disjoint T.internalClades singletons := Finset.disjoint_left.mpr fun C hCi hCs => by
    have hge : 2 ≤ C.card := (Finset.mem_filter.mp hCi).2.1
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hCs; simp at hge
  have hcard_sing : singletons.card = T.leaves.card :=
    Finset.card_image_of_injective T.leaves Finset.singleton_injective
  have hle_node := card_clades_le_nodeCount T
  have hnode := hb.nodeCount_eq hu
  have hle : T.internalClades.card + singletons.card ≤ T.clades.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hsing_sub)
  omega

/-- If `T.findCladePos A = some p` and `A ≠ T.leaves`, then `p ≠ []`. -/
theorem findCladePos_ne_nil_of_ne_leaves [DecidableEq α] {T : PhyloTree α} {A : Finset α}
    {p : TreePos} (h : T.findCladePos A = some p) (hne : A ≠ T.leaves) : p ≠ [] := by
  intro hnil; subst hnil
  obtain ⟨S, hsub, hleaves⟩ := subtreeAt_findCladePos h
  rw [subtreeAt_nil, Option.some.injEq] at hsub; subst hsub
  exact hne hleaves.symm

end PhyloTree

/-! ### Part 2: MCS Selection, Theorem 1 (Local Optimality), and Iterative Extraction -/

section MCSSelection

variable {α : Type*}

/-- Membership in `𝒯.sourceIndices i` holds iff `j ≠ i`. -/
theorem mem_sourceIndices_iff [DecidableEq α] {𝒯 : OverlappingTreeSet α}
    {i j : Fin 𝒯.trees.length} : j ∈ 𝒯.sourceIndices i ↔ j ≠ i := by
  change j ∈ (List.finRange 𝒯.trees.length).filter (· ≠ i) ↔ j ≠ i; simp

/-- `𝒯.trees[i] :: 𝒯.sources i` is a permutation of `𝒯.trees`. -/
theorem target_cons_sources_perm [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : (𝒯.trees[i] :: 𝒯.sources i).Perm 𝒯.trees := by
  have hfin : (i :: 𝒯.sourceIndices i).Perm (List.finRange 𝒯.trees.length) := by
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).mpr fun j => ?_
    · rw [List.nodup_cons]
      exact ⟨fun h => (mem_sourceIndices_iff.mp h) rfl, (List.nodup_finRange _).filter _⟩
    · simp only [List.mem_cons, mem_sourceIndices_iff, List.mem_finRange, iff_true]
      exact eq_or_ne j i
  have heq : (List.finRange 𝒯.trees.length).map (fun j => 𝒯.trees[j]) = 𝒯.trees :=
    List.ext_getElem (by simp) (by intro k hk _; simp)
  have hmap := hfin.map (fun j : Fin 𝒯.trees.length => 𝒯.trees[j])
  rw [heq] at hmap; exact hmap

/-- Permuting `𝒯.trees` while fixing the target tree permutes `𝒯.sources`. -/
theorem sources_perm_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) :
    (𝒯₁.sources i₁).Perm (𝒯₂.sources i₂) := by
  have h := ((target_cons_sources_perm 𝒯₁ i₁).trans hperm).trans
    (target_cons_sources_perm 𝒯₂ i₂).symm
  rw [htgt] at h; exact h.cons_inv

/-- `cladeSupportCount` equals the number of trees in `𝒯.sources i` containing clade `A`. -/
theorem cladeSupportCount_eq_sources [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) :
    cladeSupportCount 𝒯 i A = ((𝒯.sources i).filter fun T => decide (A ∈ T.clades)).length := by
  change ((𝒯.sourceIndices i).filter fun j => decide (A ∈ (𝒯.trees[j]).clades)).length =
    (((𝒯.sourceIndices i).map fun j => 𝒯.trees[j]).filter fun T => decide (A ∈ T.clades)).length
  rw [List.filter_map, List.length_map]; rfl

/-- `cladeSupportCount` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem cladeSupportCount_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A : Finset α) :
    cladeSupportCount 𝒯₁ i₁ A = cladeSupportCount 𝒯₂ i₂ A := by
  rw [cladeSupportCount_eq_sources, cladeSupportCount_eq_sources]
  exact ((sources_perm_of_perm hperm htgt).filter _).length_eq

/-- Full taxon union `𝒯.taxa` is invariant under permuting `𝒯.trees`. -/
theorem taxa_eq_of_perm [DecidableEq α] {𝒯₁ 𝒯₂ : OverlappingTreeSet α}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) : 𝒯₁.taxa = 𝒯₂.taxa := by
  change leafUnion 𝒯₁.trees = leafUnion 𝒯₂.trees
  ext a; simp only [mem_leafUnion_iff]
  exact ⟨fun ⟨T, hT, ha⟩ => ⟨T, hperm.subset hT, ha⟩,
    fun ⟨T, hT, ha⟩ => ⟨T, hperm.symm.subset hT, ha⟩⟩

/-- Missing taxa `𝒯.missingTaxa i` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem missingTaxa_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) :
    𝒯₁.missingTaxa i₁ = 𝒯₂.missingTaxa i₂ := by
  change 𝒯₁.taxa \ (𝒯₁.trees[i₁]).leaves = 𝒯₂.taxa \ (𝒯₂.trees[i₂]).leaves
  rw [taxa_eq_of_perm hperm, htgt]

/-- `0 < cladeSupportCount 𝒯 i A` iff some source tree `T_j` (`j ≠ i`) has clade `A`. -/
theorem cladeSupportCount_pos_iff [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A : Finset α} :
    0 < cladeSupportCount 𝒯 i A ↔ ∃ j ∈ 𝒯.sourceIndices i, A ∈ (𝒯.trees[j]).clades := by
  change 0 < ((𝒯.sourceIndices i).filter fun j => decide (A ∈ (𝒯.trees[j]).clades)).length ↔ _
  rw [List.length_pos_iff_exists_mem]; simp [List.mem_filter]

/-- All nonempty clade leaf sets `A ⊆ U` appearing in some source tree `j ∈ 𝒯.sourceIndices i`
(Section 3, `submission.tex:190`). -/
@[expose] def mcsCandidateLeafSets [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (U : Finset α) : Finset (Finset α) :=
  ((𝒯.sourceIndices i).toFinset.biUnion fun j => (𝒯.trees[j]).clades).filter
    fun A => A.Nonempty ∧ A ⊆ U

/-- Membership characterization of `mcsCandidateLeafSets`. -/
theorem mem_mcsCandidateLeafSets_iff [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {U A : Finset α} :
    A ∈ mcsCandidateLeafSets 𝒯 i U ↔
      A.Nonempty ∧ A ⊆ U ∧ ∃ j ∈ 𝒯.sourceIndices i, A ∈ (𝒯.trees[j]).clades := by
  simp only [mcsCandidateLeafSets, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset]; tauto

/-- `mcsCandidateLeafSets` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem mcsCandidateLeafSets_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (U : Finset α) :
    mcsCandidateLeafSets 𝒯₁ i₁ U = mcsCandidateLeafSets 𝒯₂ i₂ U := by
  ext A
  simp only [mem_mcsCandidateLeafSets_iff, ← cladeSupportCount_pos_iff,
    cladeSupportCount_eq_of_perm hperm htgt A]

/-- Source-tree frequency `P(A)` of leaf set `A` (Equation 1, `submission.tex:194`). -/
@[expose] noncomputable def leafSetFreq [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : ℝ :=
  (cladeSupportCount 𝒯 i A : ℝ) / ((𝒯.sourceIndices i).length : ℝ)

/-- Candidate leaf sets in `mcsCandidateLeafSets 𝒯 i U` passing frequency threshold `p`
(`submission.tex:200`). -/
@[expose] noncomputable def filteredLeafSets [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (U : Finset α) (p : ℝ) :
    Finset (Finset α) :=
  @Finset.filter (Finset α)
    (fun A => p * ((𝒯.sourceIndices i).length : ℝ) ≤ (cladeSupportCount 𝒯 i A : ℝ))
    (Classical.decPred _) (mcsCandidateLeafSets 𝒯 i U)

/-- Membership characterization of `filteredLeafSets`. -/
theorem mem_filteredLeafSets_iff [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {U A : Finset α} {p : ℝ} :
    A ∈ filteredLeafSets 𝒯 i U p ↔
      A ∈ mcsCandidateLeafSets 𝒯 i U ∧
      p * ((𝒯.sourceIndices i).length : ℝ) ≤ (cladeSupportCount 𝒯 i A : ℝ) := by
  unfold filteredLeafSets; exact Finset.mem_filter

/-- `filteredLeafSets` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem filteredLeafSets_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂])
    (U : Finset α) (p : ℝ) :
    filteredLeafSets 𝒯₁ i₁ U p = filteredLeafSets 𝒯₂ i₂ U p := by
  have hlen : (𝒯₁.sourceIndices i₁).length = (𝒯₂.sourceIndices i₂).length := by
    have h := (sources_perm_of_perm hperm htgt).length_eq
    change ((𝒯₁.sourceIndices i₁).map fun j => 𝒯₁.trees[j]).length =
      ((𝒯₂.sourceIndices i₂).map fun j => 𝒯₂.trees[j]).length at h
    simpa using h
  ext A
  rw [mem_filteredLeafSets_iff, mem_filteredLeafSets_iff,
    mcsCandidateLeafSets_eq_of_perm hperm htgt U,
    cladeSupportCount_eq_of_perm hperm htgt A, hlen]

/-- When `U ⊆ 𝒯.missingTaxa i` is nonempty, `filteredLeafSets 𝒯 i U 0` is nonempty. -/
theorem filteredLeafSets_nonempty_zero [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {U : Finset α}
    (hU : U ⊆ 𝒯.missingTaxa i) (hUne : U.Nonempty) :
    (filteredLeafSets 𝒯 i U 0).Nonempty := by
  obtain ⟨a, haU⟩ := hUne
  obtain ⟨ha_taxa, ha_not_i⟩ := Finset.mem_sdiff.mp (hU haU)
  obtain ⟨T, hTmem, haT⟩ := mem_leafUnion_iff.mp ha_taxa
  obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hTmem
  let jf : Fin 𝒯.trees.length := ⟨j, hjlt⟩
  have hjne : jf ≠ i := fun heq => ha_not_i (heq ▸ haT)
  exact ⟨{a}, mem_filteredLeafSets_iff.mpr
    ⟨mem_mcsCandidateLeafSets_iff.mpr ⟨Finset.singleton_nonempty a,
      Finset.singleton_subset_iff.mpr haU, jf, mem_sourceIndices_iff.mpr hjne,
      PhyloTree.singleton_mem_clades_of_mem_leaves haT⟩, by simp⟩⟩

/-- Adaptive fallback threshold starting at `1/2` and decrementing by `1/20` (`k = 0, ..., 10`)
until `filteredLeafSets` is nonempty (`submission.tex:200-202`). -/
@[expose] noncomputable def selectThreshold [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (U : Finset α) : ℝ :=
  match (List.range 11).find? (fun k : ℕ =>
    decide (filteredLeafSets 𝒯 i U ((1 : ℝ) / 2 - (k : ℝ) / 20)).Nonempty) with
  | some k => (1 : ℝ) / 2 - (k : ℝ) / 20
  | none => 0

/-- `selectThreshold` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem selectThreshold_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (U : Finset α) :
    selectThreshold 𝒯₁ i₁ U = selectThreshold 𝒯₂ i₂ U := by
  unfold selectThreshold
  congr 1; congr 1; funext k
  simp [filteredLeafSets_eq_of_perm hperm htgt U]

/-- Whenever `U ⊆ 𝒯.missingTaxa i` is nonempty, `filteredLeafSets` at `selectThreshold` is
nonempty. -/
theorem filteredLeafSets_selectThreshold_nonempty [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {U : Finset α}
    (hU : U ⊆ 𝒯.missingTaxa i) (hUne : U.Nonempty) :
    (filteredLeafSets 𝒯 i U (selectThreshold 𝒯 i U)).Nonempty := by
  unfold selectThreshold
  cases hfind : (List.range 11).find? (fun k : ℕ =>
      decide (filteredLeafSets 𝒯 i U ((1 : ℝ) / 2 - (k : ℝ) / 20)).Nonempty) with
  | some k =>
    dsimp only
    exact of_decide_eq_true (by simpa using List.find?_some hfind)
  | none => exact filteredLeafSets_nonempty_zero hU hUne

/-- Lexicographic comparison `≤` on lists over a linear order. -/
@[expose] def lexLeList [LinearOrder α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLeList as bs

private theorem lexLeList_refl [LinearOrder α] : ∀ l : List α, lexLeList l l = true
  | [] => rfl
  | _ :: as => by simp [lexLeList, lexLeList_refl as]

private theorem lexLeList_antisymm [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, lexLeList l₁ l₂ = true → lexLeList l₂ l₁ = true → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, _, h₂ => by simp [lexLeList] at h₂
  | _ :: _, [], h₁, _ => by simp [lexLeList] at h₁
  | a :: as, b :: bs, h₁, h₂ => by
    simp only [lexLeList] at h₁ h₂
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)] at h₂
    · simp only [lt_irrefl, ↓reduceIte] at h₁ h₂; rw [lexLeList_antisymm h₁ h₂]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)] at h₁

private theorem lexLeList_trans [LinearOrder α] :
    ∀ {l₁ l₂ l₃ : List α}, lexLeList l₁ l₂ = true → lexLeList l₂ l₃ = true → lexLeList l₁ l₃ = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h₁, _ => by simp [lexLeList] at h₁
  | _ :: _, _ :: _, [], _, h₂ => by simp [lexLeList] at h₂
  | a :: as, b :: bs, c :: cs, h₁, h₂ => by
    simp only [lexLeList] at h₁ h₂ ⊢
    rcases lt_trichotomy a b with hab | rfl | hba
    · rcases lt_trichotomy b c with hbc | rfl | hcb
      · simp [lt_trans hab hbc]
      · simp [hab]
      · simp [hcb, not_lt.mpr (le_of_lt hcb)] at h₂
    · simp only [lt_irrefl, ↓reduceIte] at h₁
      rcases lt_trichotomy a c with hac | rfl | hca
      · simp [hac]
      · simp only [lt_irrefl, ↓reduceIte] at h₂ ⊢; exact lexLeList_trans h₁ h₂
      · simp [hca, not_lt.mpr (le_of_lt hca)] at h₂
    · simp [hba, not_lt.mpr (le_of_lt hba)] at h₁

private theorem lexLeList_total [LinearOrder α] :
    ∀ l₁ l₂ : List α, lexLeList l₁ l₂ = true ∨ lexLeList l₂ l₁ = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    simp only [lexLeList]
    rcases lt_trichotomy a b with hab | rfl | hba
    · left; simp [hab]
    · simp only [lt_irrefl, ↓reduceIte]; exact lexLeList_total as bs
    · right; simp [hba]

/-- Deterministic lexicographic comparison `A ≤_lex B` on finite sets via sorted lists
(`submission.tex:206`). -/
@[expose] def lexLeFinset [LinearOrder α] (A B : Finset α) : Bool :=
  lexLeList (A.sort (· ≤ ·)) (B.sort (· ≤ ·))

private theorem lexLeFinset_antisymm [LinearOrder α] {A B : Finset α}
    (h₁ : lexLeFinset A B = true) (h₂ : lexLeFinset B A = true) : A = B := by
  have hsort := lexLeList_antisymm h₁ h₂
  ext x; rw [← Finset.mem_sort (· ≤ ·), hsort, Finset.mem_sort]

/-- Total preorder comparator for MCS selection: larger cardinality wins, with lexicographic
tie-breaking (`submission.tex:206`). -/
@[expose] def mcsBetter [LinearOrder α] (A B : Finset α) : Bool :=
  decide (B.card < A.card) || (decide (A.card = B.card) && lexLeFinset A B)

private theorem mcsBetter_iff [LinearOrder α] {A B : Finset α} :
    mcsBetter A B = true ↔ B.card < A.card ∨ (A.card = B.card ∧ lexLeFinset A B = true) := by
  simp [mcsBetter]

private theorem mcsBetter_refl [LinearOrder α] (A : Finset α) : mcsBetter A A = true :=
  mcsBetter_iff.mpr (Or.inr ⟨rfl, lexLeList_refl _⟩)

private theorem mcsBetter_antisymm [LinearOrder α] {A B : Finset α}
    (h₁ : mcsBetter A B = true) (h₂ : mcsBetter B A = true) : A = B := by
  rcases mcsBetter_iff.mp h₁ with _ | ⟨_, hlex₁⟩
  · rcases mcsBetter_iff.mp h₂ with _ | ⟨_, _⟩ <;> omega
  · rcases mcsBetter_iff.mp h₂ with _ | ⟨_, hlex₂⟩
    · omega
    · exact lexLeFinset_antisymm hlex₁ hlex₂

private theorem mcsBetter_trans [LinearOrder α] {A B C : Finset α}
    (h₁ : mcsBetter A B = true) (h₂ : mcsBetter B C = true) : mcsBetter A C = true := by
  rw [mcsBetter_iff] at h₁ h₂ ⊢
  rcases h₁ with _ | ⟨heq1, hlex1⟩
  · rcases h₂ with _ | ⟨_, _⟩ <;> left <;> omega
  · rcases h₂ with _ | ⟨heq2, hlex2⟩
    · left; omega
    · right; exact ⟨heq1.trans heq2, lexLeList_trans hlex1 hlex2⟩

private theorem mcsBetter_total [LinearOrder α] (A B : Finset α) :
    mcsBetter A B = true ∨ mcsBetter B A = true := by
  rcases lt_trichotomy B.card A.card with hlt | heq | hgt
  · exact Or.inl (mcsBetter_iff.mpr (Or.inl hlt))
  · rcases lexLeList_total (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) with h | h
    · exact Or.inl (mcsBetter_iff.mpr (Or.inr ⟨heq.symm, h⟩))
    · exact Or.inr (mcsBetter_iff.mpr (Or.inr ⟨heq, h⟩))
  · exact Or.inr (mcsBetter_iff.mpr (Or.inl hgt))

/-- Order-independent selection of the optimal leaf set from `S` (maximum cardinality, then
lexicographically smallest). -/
def selectBestFinset [LinearOrder α] (S : Finset (Finset α)) : Option (Finset α) :=
  (@Finset.sort (Finset α) S (fun A B => mcsBetter A B = true) (fun _ _ => inferInstance)
    ⟨fun _ _ _ => mcsBetter_trans⟩ ⟨fun _ _ => mcsBetter_antisymm⟩ ⟨mcsBetter_total⟩).head?

private theorem selectBestFinset_spec [LinearOrder α] (S : Finset (Finset α)) :
    (S = ∅ ∧ selectBestFinset S = none) ∨
    (∃ M ∈ S, selectBestFinset S = some M ∧ ∀ A ∈ S, mcsBetter M A = true) := by
  let r : Finset α → Finset α → Prop := fun A B => mcsBetter A B = true
  have : IsTrans (Finset α) r := ⟨fun _ _ _ => mcsBetter_trans⟩
  have : Std.Antisymm r := ⟨fun _ _ => mcsBetter_antisymm⟩
  have : Std.Total r := ⟨mcsBetter_total⟩
  cases hsort : S.sort r with
  | nil =>
    left
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_, by simp [selectBestFinset, r,
      hsort]⟩
    have := (Finset.mem_sort (s := S) r).mpr hA; rw [hsort] at this; cases this
  | cons M rest =>
    right
    have hpw := Finset.pairwise_sort S r
    rw [hsort, List.pairwise_cons] at hpw
    refine ⟨M, (Finset.mem_sort (s := S) r).mp (by simp [hsort]),
      by simp [selectBestFinset, r, hsort], fun A hA => ?_⟩
    have hAmem := (Finset.mem_sort (s := S) r).mpr hA
    rw [hsort, List.mem_cons] at hAmem
    rcases hAmem with rfl | hArest
    · exact mcsBetter_refl A
    · exact hpw.1 A hArest

/-- Deterministic selection of the MCS leaf set at fixed threshold `p` (`submission.tex:206`). -/
@[expose] noncomputable def selectMCSLeafSetAt [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (U : Finset α) (p : ℝ) :
    Option (Finset α) :=
  selectBestFinset (filteredLeafSets 𝒯 i U p)

/-- Deterministic selection of the MCS leaf set using the adaptive fallback threshold. -/
@[expose] noncomputable def selectMCSLeafSet [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (U : Finset α) : Option (Finset α) :=
  selectMCSLeafSetAt 𝒯 i U (selectThreshold 𝒯 i U)

/-- `selectMCSLeafSetAt` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem selectMCSLeafSetAt_eq_of_perm [LinearOrder α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂])
    (U : Finset α) (p : ℝ) :
    selectMCSLeafSetAt 𝒯₁ i₁ U p = selectMCSLeafSetAt 𝒯₂ i₂ U p := by
  simp only [selectMCSLeafSetAt, filteredLeafSets_eq_of_perm hperm htgt U p]

/-- `selectMCSLeafSet` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem selectMCSLeafSet_eq_of_perm [LinearOrder α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (U : Finset α) :
    selectMCSLeafSet 𝒯₁ i₁ U = selectMCSLeafSet 𝒯₂ i₂ U := by
  simp only [selectMCSLeafSet, selectThreshold_eq_of_perm hperm htgt U]
  exact selectMCSLeafSetAt_eq_of_perm hperm htgt U _

/-- **Theorem 1** (`theorem:optimal`, `submission.tex:308-313`), general threshold version:
whenever `selectMCSLeafSetAt 𝒯 i U p = some M` for `U ⊆ 𝒯.missingTaxa i`, every distinct-leaf
subtree `S` with `S.leaves ⊆ U` passing threshold `p` satisfies `|S.leaves ∩ U| ≤ |M ∩ U|`,
and every member of the selected group `ℳ_t` satisfies `IsMCS`. -/
theorem theorem_local_optimality [LinearOrder α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {U : Finset α}
    (hU : U ⊆ 𝒯.missingTaxa i) {p : ℝ} {M : Finset α}
    (hsel : selectMCSLeafSetAt 𝒯 i U p = some M) :
    M.Nonempty ∧ M ⊆ U ∧
    p * ((𝒯.sourceIndices i).length : ℝ) ≤ (cladeSupportCount 𝒯 i M : ℝ) ∧
    (∀ j pos S,
      IsDistinctLeafSubtree 𝒯 i j pos S → S.leaves ⊆ U →
      p * ((𝒯.sourceIndices i).length : ℝ) ≤ (cladeSupportCount 𝒯 i S.leaves : ℝ) →
      (S.leaves ∩ U).card ≤ (M ∩ U).card) ∧
    (∃ j pos S, IsMCS 𝒯 i p U j pos S ∧ S.leaves = M) ∧
    (∀ j pos S, j ∈ 𝒯.sourceIndices i → (𝒯.trees[j]).subtreeAt pos = some S →
      S.leaves = M → IsMCS 𝒯 i p U j pos S) := by
  rcases selectBestFinset_spec (filteredLeafSets 𝒯 i U p) with
    ⟨_, hnone⟩ | ⟨M', hM'mem, hsome, hopt⟩
  · unfold selectMCSLeafSetAt at hsel; rw [hnone] at hsel; cases hsel
  · unfold selectMCSLeafSetAt at hsel; rw [hsome] at hsel; injection hsel with hMM'; subst hMM'
    obtain ⟨hMcand, hMfreq⟩ := mem_filteredLeafSets_iff.mp hM'mem
    obtain ⟨hMne, hMsub, j₀, hj₀mem, hMcl⟩ := mem_mcsCandidateLeafSets_iff.mp hMcand
    have hcard_opt : ∀ j pos S, IsDistinctLeafSubtree 𝒯 i j pos S → S.leaves ⊆ U →
        p * ((𝒯.sourceIndices i).length : ℝ) ≤ (cladeSupportCount 𝒯 i S.leaves : ℝ) →
        S.leaves.card ≤ M'.card := by
      intro j pos S hdist hSsub hSfreq
      have hScl := PhyloTree.leaves_mem_clades_of_subtreeAt hdist.2.1
      have hSne := (PhyloTree.subtreeAt_isProper
        (𝒯.all_binary _ (List.getElem_mem j.isLt)).isProper hdist.2.1).leaves_nonempty
      have hSfilt : S.leaves ∈ filteredLeafSets 𝒯 i U p := mem_filteredLeafSets_iff.mpr
        ⟨mem_mcsCandidateLeafSets_iff.mpr
          ⟨hSne, hSsub, j, mem_sourceIndices_iff.mpr hdist.1, hScl⟩, hSfreq⟩
      rcases mcsBetter_iff.mp (hopt S.leaves hSfilt) with _ | ⟨_, _⟩ <;> omega
    have hmember : ∀ j pos S, j ∈ 𝒯.sourceIndices i → (𝒯.trees[j]).subtreeAt pos = some S →
        S.leaves = M' → IsMCS 𝒯 i p U j pos S := fun j pos S hj hsub hleaves =>
      ⟨⟨mem_sourceIndices_iff.mp hj, hsub, hleaves ▸ Finset.Subset.trans hMsub hU⟩,
        hleaves ▸ hMsub, hleaves ▸ hMfreq, fun j' pos' S' hd hs hf =>
          hleaves ▸ hcard_opt j' pos' S' hd hs hf⟩
    obtain ⟨pos₀, S₀, hsub₀, hleaves₀⟩ := PhyloTree.mem_clades_iff.mp hMcl
    refine ⟨hMne, hMsub, hMfreq, ?_,
      ⟨j₀, pos₀, S₀, hmember j₀ pos₀ S₀ hj₀mem hsub₀ hleaves₀, hleaves₀⟩, hmember⟩
    intro j pos S hdist hSsub hSfreq
    rw [Finset.inter_eq_left.mpr hSsub, Finset.inter_eq_left.mpr hMsub]
    exact hcard_opt j pos S hdist hSsub hSfreq

/-- **Theorem 1** (`theorem:optimal`, `submission.tex:308-313`), adaptive-threshold version:
when `U ⊆ 𝒯.missingTaxa i` is nonempty and `2 ≤ 𝒯.trees.length`, `selectMCSLeafSet 𝒯 i U`
returns `some M` with `M.Nonempty`, `M ⊆ U`, and local optimality at `selectThreshold 𝒯 i U`. -/
theorem theorem_local_optimality_adaptive [LinearOrder α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {U : Finset α}
    (hU : U ⊆ 𝒯.missingTaxa i) (hUne : U.Nonempty) (h2 : 2 ≤ 𝒯.trees.length) :
    ∃ M, selectMCSLeafSet 𝒯 i U = some M ∧ M.Nonempty ∧ M ⊆ U ∧
      selectThreshold 𝒯 i U ≤ leafSetFreq 𝒯 i M ∧
      (∀ j pos S,
        IsDistinctLeafSubtree 𝒯 i j pos S → S.leaves ⊆ U →
        selectThreshold 𝒯 i U * ((𝒯.sourceIndices i).length : ℝ) ≤
          (cladeSupportCount 𝒯 i S.leaves : ℝ) →
        (S.leaves ∩ U).card ≤ (M ∩ U).card) ∧
      (∃ j pos S, IsMCS 𝒯 i (selectThreshold 𝒯 i U) U j pos S ∧ S.leaves = M) := by
  have hne := filteredLeafSets_selectThreshold_nonempty hU hUne
  rcases selectBestFinset_spec (filteredLeafSets 𝒯 i U (selectThreshold 𝒯 i U)) with
    ⟨hemp, _⟩ | ⟨M, _, hsome, _⟩
  · exact absurd hemp hne.ne_empty
  · have hthm := theorem_local_optimality hU (p := selectThreshold 𝒯 i U) hsome
    have hsrc_pos : (0 : ℝ) < ((𝒯.sourceIndices i).length : ℝ) := by
      let j : Fin 𝒯.trees.length := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne_ji : j ≠ i := by
        intro heq; have hv := congrArg Fin.val heq
        by_cases hi : i.1 = 0 <;> simp [j, hi] at hv; omega
      exact Nat.cast_pos.mpr (List.length_pos_iff_exists_mem.mpr ⟨j,
        mem_sourceIndices_iff.mpr hne_ji⟩)
    have hfreq : selectThreshold 𝒯 i U ≤ leafSetFreq 𝒯 i M :=
      (le_div_iff₀ hsrc_pos).mpr hthm.2.2.1
    exact ⟨M, hsome, hthm.1, hthm.2.1, hfreq, hthm.2.2.2.1, hthm.2.2.2.2.1⟩

/-- Helper performing iterative MCS extraction updating `U ← U \ M` (Equation 2,
`submission.tex:209-213`). -/
@[expose] noncomputable def selectMCSSequenceAux [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (U : Finset α) : List (Finset α) :=
  if U.Nonempty then
    match selectMCSLeafSet 𝒯 i U with
    | none => []
    | some M =>
      if _hlt : (U \ M).card < U.card then M :: selectMCSSequenceAux 𝒯 i (U \ M) else []
  else []
termination_by U.card

/-- The complete sequence of MCS leaf sets extracted for target tree `T_i` starting from
`U₀ = L^⊎(T_i)` (Section 3, `submission.tex:190-213`). -/
@[expose] noncomputable def selectMCSSequence [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) : List (Finset α) :=
  selectMCSSequenceAux 𝒯 i (𝒯.missingTaxa i)

private theorem selectMCSSequenceAux_props [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (U : Finset α)
    (hU : U ⊆ 𝒯.missingTaxa i) :
    (∀ M ∈ selectMCSSequenceAux 𝒯 i U, M.Nonempty ∧ M ⊆ U ∧ 0 < cladeSupportCount 𝒯 i M) ∧
    (selectMCSSequenceAux 𝒯 i U).Pairwise Disjoint ∧
    (selectMCSSequenceAux 𝒯 i U).foldr (· ∪ ·) ∅ = U ∧
    (selectMCSSequenceAux 𝒯 i U).length ≤ U.card := by
  rw [selectMCSSequenceAux]
  by_cases hUne : U.Nonempty
  · simp only [hUne, ↓reduceIte]
    have hne := filteredLeafSets_selectThreshold_nonempty hU hUne
    rcases selectBestFinset_spec (filteredLeafSets 𝒯 i U (selectThreshold 𝒯 i U)) with
      ⟨hemp, _⟩ | ⟨M, hMfilt, hsome, _⟩
    · exact absurd hemp hne.ne_empty
    · have hsel : selectMCSLeafSet 𝒯 i U = some M := hsome
      obtain ⟨hMcand, _⟩ := mem_filteredLeafSets_iff.mp hMfilt
      obtain ⟨hMne, hMsub, j₀, hj₀, hMcl⟩ := mem_mcsCandidateLeafSets_iff.mp hMcand
      have hlt : (U \ M).card < U.card := Finset.card_lt_card (Finset.sdiff_ssubset hMsub hMne)
      rw [hsel]; simp only [hlt, ↓reduceDIte]
      have ih := selectMCSSequenceAux_props 𝒯 i (U \ M) (Finset.sdiff_subset.trans hU)
      refine ⟨fun N hN => ?_, List.pairwise_cons.mpr ⟨fun N hN =>
        Finset.disjoint_sdiff.mono_right (ih.1 N hN).2.1, ih.2.1⟩,
        by simp only [List.foldr_cons, ih.2.2.1, Finset.union_sdiff_of_subset hMsub],
        by simp only [List.length_cons]; have := ih.2.2.2; omega⟩
      rcases List.mem_cons.mp hN with rfl | hN'
      · exact ⟨hMne, hMsub, cladeSupportCount_pos_iff.mpr ⟨j₀, hj₀, hMcl⟩⟩
      · obtain ⟨h1, h2, h3⟩ := ih.1 N hN'; exact ⟨h1, h2.trans Finset.sdiff_subset, h3⟩
  · simp only [hUne, ↓reduceIte]
    have hemp : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne; subst hemp; simp
termination_by U.card

/-- Every leaf set in `selectMCSSequence 𝒯 i` is nonempty, contained in `𝒯.missingTaxa i`, and
supported by at least one source tree. -/
theorem selectMCSSequence_nonempty_mem [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) {M : Finset α}
    (hM : M ∈ selectMCSSequence 𝒯 i) :
    M.Nonempty ∧ M ⊆ 𝒯.missingTaxa i ∧ 0 < cladeSupportCount 𝒯 i M :=
  (selectMCSSequenceAux_props 𝒯 i (𝒯.missingTaxa i) Finset.Subset.rfl).1 M hM

/-- The MCS leaf sets extracted by `selectMCSSequence 𝒯 i` are pairwise disjoint. -/
theorem selectMCSSequence_pairwise_disjoint [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) :
    (selectMCSSequence 𝒯 i).Pairwise Disjoint :=
  (selectMCSSequenceAux_props 𝒯 i (𝒯.missingTaxa i) Finset.Subset.rfl).2.1

/-- The MCS leaf sets extracted by `selectMCSSequence 𝒯 i` partition `𝒯.missingTaxa i`. -/
theorem selectMCSSequence_biUnion [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) :
    (selectMCSSequence 𝒯 i).foldr (· ∪ ·) ∅ = 𝒯.missingTaxa i :=
  (selectMCSSequenceAux_props 𝒯 i (𝒯.missingTaxa i) Finset.Subset.rfl).2.2.1

/-- The number of MCS extraction iterations is at most `|L^⊎(T_i)|` (used in Lemma 1). -/
theorem selectMCSSequence_length_le [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) :
    (selectMCSSequence 𝒯 i).length ≤ (𝒯.missingTaxa i).card :=
  (selectMCSSequenceAux_props 𝒯 i (𝒯.missingTaxa i) Finset.Subset.rfl).2.2.2

private theorem selectMCSSequenceAux_perm_invariant [LinearOrder α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (U : Finset α) :
    selectMCSSequenceAux 𝒯₁ i₁ U = selectMCSSequenceAux 𝒯₂ i₂ U := by
  rw [selectMCSSequenceAux, selectMCSSequenceAux]
  by_cases hUne : U.Nonempty
  · simp only [hUne, ↓reduceIte, selectMCSLeafSet_eq_of_perm hperm htgt U]
    cases selectMCSLeafSet 𝒯₂ i₂ U with
    | none => rfl
    | some M =>
      by_cases hlt : (U \ M).card < U.card
      · simp only [hlt, ↓reduceDIte, selectMCSSequenceAux_perm_invariant hperm htgt (U \ M)]
      · simp [hlt]
  · simp [hUne]
termination_by U.card

/-- Permutation invariance of MCS extraction (used in Theorem 4, `th:unique`). -/
theorem selectMCSSequence_perm_invariant [LinearOrder α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) :
    selectMCSSequence 𝒯₁ i₁ = selectMCSSequence 𝒯₂ i₂ := by
  unfold selectMCSSequence; rw [missingTaxa_eq_of_perm hperm htgt]
  exact selectMCSSequenceAux_perm_invariant hperm htgt _

end MCSSelection

/-! ### Part 3: Weighted Majority-Rule Consensus -/

section WeightedConsensus

variable {α : Type*}

private theorem list_sum_nonneg {β : Type*} :
    ∀ {l : List β} {f : β → ℝ}, (∀ x ∈ l, 0 ≤ f x) → 0 ≤ (l.map f).sum
  | [], _, _ => le_rfl
  | a :: rest, f, hf => by
    simp only [List.map_cons, List.sum_cons]
    linarith [hf a List.mem_cons_self, list_sum_nonneg (l := rest) fun x hx =>
      hf x (List.mem_cons_of_mem a hx)]

private theorem list_sum_pos_of_nonneg_exists {β : Type*} :
    ∀ {l : List β} {f : β → ℝ}, (∀ x ∈ l, 0 ≤ f x) → (∃ x ∈ l, 0 < f x) → 0 < (l.map f).sum
  | [], _, _, ⟨_, h, _⟩ => nomatch h
  | a :: rest, f, hnn, ⟨x, hx, hpos⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith [list_sum_nonneg fun y hy => hnn y (List.mem_cons_of_mem x hy)]
    · linarith [hnn a List.mem_cons_self, list_sum_pos_of_nonneg_exists
        (fun y hy => hnn y (List.mem_cons_of_mem a hy)) ⟨x, hx', hpos⟩]

private theorem list_sum_le_sum {β : Type*} :
    ∀ {l : List β} {f g : β → ℝ}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _, _, _ => le_rfl
  | a :: rest, f, g, hfg => by
    simp only [List.map_cons, List.sum_cons]
    linarith [hfg a List.mem_cons_self, list_sum_le_sum (l := rest) fun x hx =>
      hfg x (List.mem_cons_of_mem a hx)]

private theorem list_sum_add {β : Type*} :
    ∀ (l : List β) (f g : β → ℝ), (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [], _, _ => by simp
  | a :: rest, f, g => by simp only [List.map_cons, List.sum_cons, list_sum_add rest f g]; ring

/-- Contributing source tree indices `ℐ_t = {j ≠ i : A ∈ clades(T_j)}` (`submission.tex:222`). -/
@[expose] def contributingIndices [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) :
    List (Fin 𝒯.trees.length) :=
  (𝒯.sourceIndices i).filter fun j => decide (A ∈ (𝒯.trees[j]).clades)

/-- Membership characterization of `contributingIndices`. -/
theorem mem_contributingIndices_iff [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i j : Fin 𝒯.trees.length} {A : Finset α} :
    j ∈ contributingIndices 𝒯 i A ↔ j ∈ 𝒯.sourceIndices i ∧ A ∈ (𝒯.trees[j]).clades := by
  simp [contributingIndices]

/-- `contributingIndices 𝒯 i A ≠ []` iff `0 < cladeSupportCount 𝒯 i A`. -/
theorem contributingIndices_ne_nil_iff [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A : Finset α} :
    contributingIndices 𝒯 i A ≠ [] ↔ 0 < cladeSupportCount 𝒯 i A := by
  rw [← List.length_pos_iff_ne_nil]; rfl

private theorem contributingTrees_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A : Finset α) :
    ((contributingIndices 𝒯₁ i₁ A).map fun j => 𝒯₁.trees[j]).Perm
      ((contributingIndices 𝒯₂ i₂ A).map fun j => 𝒯₂.trees[j]) := by
  have heq : ∀ {𝒯 : OverlappingTreeSet α} (i : Fin 𝒯.trees.length),
      (contributingIndices 𝒯 i A).map (fun j => 𝒯.trees[j]) =
        (𝒯.sources i).filter (fun T => decide (A ∈ T.clades)) := fun {𝒯} i => by
    change ((𝒯.sourceIndices i).filter fun j => decide (A ∈ (𝒯.trees[j]).clades)).map _ =
      ((𝒯.sourceIndices i).map fun j => 𝒯.trees[j]).filter _
    rw [List.filter_map]; rfl
  rw [heq, heq]; exact (sources_perm_of_perm hperm htgt).filter _

private theorem contributingIndices_sum_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂])
    (A : Finset α) (f : PhyloTree α → ℝ) :
    ((contributingIndices 𝒯₁ i₁ A).map fun j => f (𝒯₁.trees[j])).sum =
      ((contributingIndices 𝒯₂ i₂ A).map fun j => f (𝒯₂.trees[j])).sum := by
  simpa [List.map_map, Function.comp_def] using
    ((contributingTrees_perm hperm htgt A).map f).sum_eq

/-- Overlap weight `w_j = |L(T_j) ∩ L(T_i)| / |L(T_i)|` (Equation 3, `submission.tex:226`). -/
@[expose] noncomputable def sourceWeight [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i j : Fin 𝒯.trees.length) : ℝ :=
  (((𝒯.trees[j]).leaves ∩ (𝒯.target i).leaves).card : ℝ) / ((𝒯.target i).leaves.card : ℝ)

/-- Every source weight `w_j` is strictly positive under `|CL(𝒯)| ≥ 2` (`submission.tex:224`). -/
theorem sourceWeight_pos [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i j : Fin 𝒯.trees.length) :
    0 < sourceWeight 𝒯 i j := by
  have hCL_sub : commonLeaves 𝒯.trees ⊆ (𝒯.trees[j]).leaves ∩ (𝒯.target i).leaves := by
    intro a ha
    have hall := (mem_commonLeaves_iff 𝒯.nonempty).mp ha
    exact Finset.mem_inter.mpr ⟨hall _ (List.getElem_mem j.isLt), hall _ (List.getElem_mem i.isLt)⟩
  have h1 : 0 < ((𝒯.trees[j]).leaves ∩ (𝒯.target i).leaves).card := by
    have := Finset.card_le_card hCL_sub; have := 𝒯.commonLeaves_ge_two; omega
  have h2 : 0 < (𝒯.target i).leaves.card := by
    have := Finset.card_le_card (hCL_sub.trans Finset.inter_subset_right)
    have := 𝒯.commonLeaves_ge_two; omega
  exact div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)

/-- Weighted split frequency `f(sp)` (Equation 4, `submission.tex:232`). -/
@[expose] noncomputable def splitWeightedFreq [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A sp : Finset α) : ℝ :=
  let num := ((contributingIndices 𝒯 i A).map fun j =>
    if sp ∈ (𝒯.trees[j]).clades ∧ 2 ≤ sp.card ∧ sp ⊂ A then sourceWeight 𝒯 i j else 0).sum
  let den := ((contributingIndices 𝒯 i A).map fun j => sourceWeight 𝒯 i j).sum
  num / den

/-- `splitWeightedFreq` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem splitWeightedFreq_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A sp : Finset α) :
    splitWeightedFreq 𝒯₁ i₁ A sp = splitWeightedFreq 𝒯₂ i₂ A sp := by
  let w : PhyloTree α → ℝ := fun T =>
    ((T.leaves ∩ (𝒯₂.target i₂).leaves).card : ℝ) / ((𝒯₂.target i₂).leaves.card : ℝ)
  have ht : 𝒯₁.target i₁ = 𝒯₂.target i₂ := htgt
  unfold splitWeightedFreq
  have hnum := contributingIndices_sum_eq_of_perm hperm htgt A
    (fun T => if sp ∈ T.clades ∧ 2 ≤ sp.card ∧ sp ⊂ A then w T else 0)
  have hden := contributingIndices_sum_eq_of_perm hperm htgt A w
  simp only [sourceWeight, ht]; rw [hnum, hden]

/-- Majority-rule compatibility (`submission.tex:359`): any two splits with weighted frequency
strictly exceeding `1/2` are compatible (disjoint or nested). -/
theorem majorityRule_compatible [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A sp₁ sp₂ : Finset α}
    (hne : contributingIndices 𝒯 i A ≠ [])
    (h₁ : (1 : ℝ) / 2 < splitWeightedFreq 𝒯 i A sp₁)
    (h₂ : (1 : ℝ) / 2 < splitWeightedFreq 𝒯 i A sp₂) :
    Disjoint sp₁ sp₂ ∨ sp₁ ⊆ sp₂ ∨ sp₂ ⊆ sp₁ := by
  set idx := contributingIndices 𝒯 i A
  obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ hne
  set tot := (idx.map fun j => sourceWeight 𝒯 i j).sum
  have htot : 0 < tot := list_sum_pos_of_nonneg_exists
    (fun j _ => le_of_lt (sourceWeight_pos 𝒯 i j)) ⟨j₀, hj₀, sourceWeight_pos 𝒯 i j₀⟩
  let f₁ : Fin 𝒯.trees.length → ℝ := fun j =>
    if sp₁ ∈ (𝒯.trees[j]).clades ∧ 2 ≤ sp₁.card ∧ sp₁ ⊂ A then sourceWeight 𝒯 i j else 0
  let f₂ : Fin 𝒯.trees.length → ℝ := fun j =>
    if sp₂ ∈ (𝒯.trees[j]).clades ∧ 2 ≤ sp₂.card ∧ sp₂ ⊂ A then sourceWeight 𝒯 i j else 0
  have hgt₁ : tot / 2 < (idx.map f₁).sum := by
    unfold splitWeightedFreq at h₁; linarith [(lt_div_iff₀ htot).mp h₁]
  have hgt₂ : tot / 2 < (idx.map f₂).sum := by
    unfold splitWeightedFreq at h₂; linarith [(lt_div_iff₀ htot).mp h₂]
  have hex : ∃ j ∈ idx, sp₁ ∈ (𝒯.trees[j]).clades ∧ sp₂ ∈ (𝒯.trees[j]).clades := by
    by_contra hno; push Not at hno
    have hle : (idx.map fun j => f₁ j + f₂ j).sum ≤ tot := list_sum_le_sum fun j hj => by
      dsimp only [f₁, f₂]; split_ifs with hp₁ hp₂
      · exact absurd hp₂.1 (hno j hj hp₁.1)
      · linarith
      · linarith
      · linarith [sourceWeight_pos 𝒯 i j]
    rw [list_sum_add] at hle; linarith
  obtain ⟨j, _, hsp₁, hsp₂⟩ := hex
  exact PhyloTree.clades_laminar (𝒯.all_unique _ (List.getElem_mem j.isLt)) hsp₁ hsp₂

/-- Branch length of the incoming edge to clade `C` in tree `T` (`0` if absent or root). -/
@[expose] def cladeEdgeLenIn [DecidableEq α] (T : PhyloTree α) (C : Finset α) : ℝ :=
  match T.findCladePos C with | some p => T.edgeLen p | none => 0

private theorem cladeEdgeLenIn_pos [DecidableEq α] {T : PhyloTree α}
    (hpos : T.HasPosBranches) {C : Finset α} (hC : C ∈ T.clades) (hne : C ≠ T.leaves) :
    0 < cladeEdgeLenIn T C := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((PhyloTree.findCladePos_isSome_iff T C).mpr hC)
  obtain ⟨S, hsub, _⟩ := PhyloTree.subtreeAt_findCladePos hp; unfold cladeEdgeLenIn; rw [hp]
  exact PhyloTree.edgeLen_pos_of_subtreeAt hpos hsub
    (PhyloTree.findCladePos_ne_nil_of_ne_leaves hp hne)

/-- Weighted consensus branch length `|e*(sp)|` (Equation 5, `submission.tex:237`). -/
@[expose] noncomputable def consensusEdgeLen [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A sp : Finset α) : ℝ :=
  let num := ((contributingIndices 𝒯 i A).map fun j =>
    if sp ∈ (𝒯.trees[j]).clades then sourceWeight 𝒯 i j * cladeEdgeLenIn (𝒯.trees[j]) sp
    else 0).sum
  let den := ((contributingIndices 𝒯 i A).map fun j =>
    if sp ∈ (𝒯.trees[j]).clades then sourceWeight 𝒯 i j else 0).sum
  num / den

/-- Weighted consensus connecting branch length for clade `A` (`submission.tex:241`). -/
@[expose] noncomputable def consensusConnLen [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : ℝ :=
  consensusEdgeLen 𝒯 i A A

/-- `consensusEdgeLen` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem consensusEdgeLen_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A sp : Finset α) :
    consensusEdgeLen 𝒯₁ i₁ A sp = consensusEdgeLen 𝒯₂ i₂ A sp := by
  let w : PhyloTree α → ℝ := fun T =>
    ((T.leaves ∩ (𝒯₂.target i₂).leaves).card : ℝ) / ((𝒯₂.target i₂).leaves.card : ℝ)
  have ht : 𝒯₁.target i₁ = 𝒯₂.target i₂ := htgt; unfold consensusEdgeLen
  have hnum := contributingIndices_sum_eq_of_perm hperm htgt A
    (fun T => if sp ∈ T.clades then w T * cladeEdgeLenIn T sp else 0)
  have hden := contributingIndices_sum_eq_of_perm hperm htgt A
    (fun T => if sp ∈ T.clades then w T else 0)
  simp only [sourceWeight, ht]; rw [hnum, hden]

/-- `consensusConnLen` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem consensusConnLen_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A : Finset α) :
    consensusConnLen 𝒯₁ i₁ A = consensusConnLen 𝒯₂ i₂ A :=
  consensusEdgeLen_eq_of_perm hperm htgt A A

/-- Positivity of `consensusEdgeLen` whenever at least one contributing source tree contains `sp`
as a proper non-root clade. -/
theorem consensusEdgeLen_pos [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A sp : Finset α}
    (hex : ∃ j ∈ contributingIndices 𝒯 i A, sp ∈ (𝒯.trees[j]).clades)
    (hne_root : ∀ j ∈ contributingIndices 𝒯 i A, sp ∈ (𝒯.trees[j]).clades →
      sp ≠ (𝒯.trees[j]).leaves) : 0 < consensusEdgeLen 𝒯 i A sp := by
  unfold consensusEdgeLen; obtain ⟨j₀, hj₀, hsp₀⟩ := hex
  have hterm : ∀ j ∈ contributingIndices 𝒯 i A, sp ∈ (𝒯.trees[j]).clades →
      0 < sourceWeight 𝒯 i j * cladeEdgeLenIn (𝒯.trees[j]) sp := fun j hj hsp =>
    mul_pos (sourceWeight_pos 𝒯 i j)
      (cladeEdgeLenIn_pos (𝒯.all_pos _ (List.getElem_mem j.isLt)) hsp (hne_root j hj hsp))
  have hnum := list_sum_pos_of_nonneg_exists
    (l := contributingIndices 𝒯 i A)
    (f := fun j => if sp ∈ (𝒯.trees[j]).clades then
      sourceWeight 𝒯 i j * cladeEdgeLenIn (𝒯.trees[j]) sp else 0)
    (fun j hj => by split_ifs with hsp <;> [exact le_of_lt (hterm j hj hsp); exact le_rfl])
    ⟨j₀, hj₀, by simp only [hsp₀, ↓reduceIte]; exact hterm j₀ hj₀ hsp₀⟩
  have hden := list_sum_pos_of_nonneg_exists
    (l := contributingIndices 𝒯 i A)
    (f := fun j => if sp ∈ (𝒯.trees[j]).clades then sourceWeight 𝒯 i j else 0)
    (fun j _ => by split_ifs <;> [exact le_of_lt (sourceWeight_pos 𝒯 i j); exact le_rfl])
    ⟨j₀, hj₀, by simp only [hsp₀, ↓reduceIte]; exact sourceWeight_pos 𝒯 i j₀⟩
  exact div_pos hnum hden

/-- Any majority-rule split (`f(sp) > 1/2`) has strictly positive consensus edge length. -/
theorem consensusEdgeLen_pos_of_majority [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A sp : Finset α}
    (hne : contributingIndices 𝒯 i A ≠ [])
    (hmaj : (1 : ℝ) / 2 < splitWeightedFreq 𝒯 i A sp) : 0 < consensusEdgeLen 𝒯 i A sp := by
  set idx := contributingIndices 𝒯 i A
  obtain ⟨j₁, hj₁⟩ := List.exists_mem_of_ne_nil _ hne
  have htot : 0 < (idx.map fun j => sourceWeight 𝒯 i j).sum := list_sum_pos_of_nonneg_exists
    (fun j _ => le_of_lt (sourceWeight_pos 𝒯 i j)) ⟨j₁, hj₁, sourceWeight_pos 𝒯 i j₁⟩
  have hnum_pos : 0 < (idx.map fun j =>
      if sp ∈ (𝒯.trees[j]).clades ∧ 2 ≤ sp.card ∧ sp ⊂ A then sourceWeight 𝒯 i j else 0).sum := by
    unfold splitWeightedFreq at hmaj; linarith [(lt_div_iff₀ htot).mp hmaj]
  have hex : ∃ j ∈ idx, sp ∈ (𝒯.trees[j]).clades ∧ 2 ≤ sp.card ∧ sp ⊂ A := by
    by_contra hno; push Not at hno
    have hle : (idx.map fun j =>
        if sp ∈ (𝒯.trees[j]).clades ∧ 2 ≤ sp.card ∧ sp ⊂ A then sourceWeight 𝒯 i j else 0).sum
        ≤ (idx.map fun _ => (0 : ℝ)).sum := list_sum_le_sum fun j hj => by
      split_ifs with h
      · exact absurd h.2.2 (hno j hj h.1 h.2.1)
      · exact le_rfl
    simp only [List.map_const', List.sum_replicate, smul_zero] at hle; linarith
  obtain ⟨j₀, hj₀, hsp₀, _, hssub⟩ := hex
  refine consensusEdgeLen_pos ⟨j₀, hj₀, hsp₀⟩ fun j hj _ heq => ?_
  have hlt := Finset.card_lt_card hssub
  have hle := Finset.card_le_card
    (PhyloTree.mem_clades_subset_leaves (mem_contributingIndices_iff.mp hj).2)
  have hc := congrArg Finset.card heq; omega

/-- The consensus connecting branch length is strictly positive whenever `A ⊆ 𝒯.missingTaxa i`
and `contributingIndices 𝒯 i A ≠ []`. -/
theorem consensusConnLen_pos [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A : Finset α}
    (hAsub : A ⊆ 𝒯.missingTaxa i) (hne : contributingIndices 𝒯 i A ≠ []) :
    0 < consensusConnLen 𝒯 i A := by
  obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ hne
  refine consensusEdgeLen_pos ⟨j₀, hj₀, (mem_contributingIndices_iff.mp hj₀).2⟩ fun j _ _ heq => ?_
  obtain ⟨c, hc⟩ := 𝒯.CL_nonempty
  have hall := (mem_commonLeaves_iff 𝒯.nonempty).mp hc
  exact (Finset.mem_sdiff.mp (hAsub (heq ▸ hall _ (List.getElem_mem j.isLt)))).2
    (hall _ (List.getElem_mem i.isLt))

/-- The set of majority-rule internal splits (`f(sp) > 1/2`) on clade `A`. -/
@[expose] noncomputable def majoritySplits [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : Finset (Finset α) :=
  @Finset.filter (Finset α) (fun sp => (1 : ℝ) / 2 < splitWeightedFreq 𝒯 i A sp)
    (Classical.decPred _)
    ((contributingIndices 𝒯 i A).toFinset.biUnion fun j =>
      (𝒯.trees[j]).clades.filter fun C => 2 ≤ C.card ∧ C ⊂ A)

/-- `majoritySplits` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem majoritySplits_eq_of_perm [DecidableEq α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A : Finset α) :
    majoritySplits 𝒯₁ i₁ A = majoritySplits 𝒯₂ i₂ A := by
  have hcp := contributingTrees_perm hperm htgt A
  ext sp; simp only [majoritySplits, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset]
  have h1 : ∀ {𝒯 : OverlappingTreeSet α} (i : Fin 𝒯.trees.length),
      (∃ j ∈ contributingIndices 𝒯 i A, sp ∈ (𝒯.trees[j]).clades ∧ 2 ≤ sp.card ∧ sp ⊂ A) ↔
      ∃ T ∈ (contributingIndices 𝒯 i A).map (fun j => 𝒯.trees[j]),
        sp ∈ T.clades ∧ 2 ≤ sp.card ∧ sp ⊂ A := fun _ => by simp
  rw [h1, h1, splitWeightedFreq_eq_of_perm hperm htgt A sp]
  exact and_congr_left fun _ =>
    ⟨fun ⟨T, hT, hs⟩ => ⟨T, hcp.subset hT, hs⟩, fun ⟨T, hT, hs⟩ => ⟨T, hcp.symm.subset hT, hs⟩⟩

/-- A finite family of finite sets is laminar if any two members are disjoint or nested. -/
@[expose] def IsLaminar (ℱ : Finset (Finset α)) : Prop :=
  ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁

/-- Majority-rule splits form a laminar family. -/
theorem majoritySplits_laminar [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A : Finset α}
    (hne : contributingIndices 𝒯 i A ≠ []) : IsLaminar (majoritySplits 𝒯 i A) := fun _ h₁ _ h₂ =>
  majorityRule_compatible hne (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2

/-- Maximal proper sub-clades of `X` within `ℱ ∪ {{a} | a ∈ X}`. -/
@[expose] def maxSubclades [DecidableEq α] (X : Finset α) (ℱ : Finset (Finset α)) :
    Finset (Finset α) :=
  let 𝒞 := (ℱ.filter fun C => C.Nonempty ∧ C ⊂ X) ∪ X.image fun a => {a}
  𝒞.filter fun C => ∀ D ∈ 𝒞, C ⊆ D → C = D

/-- Deterministic sorting of a `Finset (Finset α)` under `lexLeFinset` (agrees with minimum-element
order on pairwise disjoint nonempty sets). -/
def sortFinsets [LinearOrder α] (S : Finset (Finset α)) : List (Finset α) :=
  @Finset.sort (Finset α) S (fun A B => lexLeFinset A B = true) (fun _ _ => inferInstance)
    ⟨fun _ _ _ => lexLeList_trans⟩ ⟨fun _ _ => lexLeFinset_antisymm⟩
    ⟨fun A B => lexLeList_total (A.sort (· ≤ ·)) (B.sort (· ≤ ·))⟩

private theorem sortFinsets_spec [LinearOrder α] (S : Finset (Finset α)) :
    (∀ C, C ∈ sortFinsets S ↔ C ∈ S) ∧ (sortFinsets S).Nodup ∧ (sortFinsets S).length = S.card := by
  have : IsTrans (Finset α) (fun A B => lexLeFinset A B = true) := ⟨fun _ _ _ => lexLeList_trans⟩
  have : Std.Antisymm (fun A B : Finset α => lexLeFinset A B = true) :=
    ⟨fun _ _ => lexLeFinset_antisymm⟩
  have : Std.Total (fun A B : Finset α => lexLeFinset A B = true) :=
    ⟨fun A B => lexLeList_total (A.sort (· ≤ ·)) (B.sort (· ≤ ·))⟩
  exact ⟨fun _ => Finset.mem_sort _, Finset.sort_nodup S _, Finset.length_sort _⟩

/-- Constructive laminar tree builder (`submission.tex:235-243`): builds the unique rooted
phylogenetic tree on leaf set `X` with internal clades `ℱ` and branch lengths `len`, sorting
sibling sub-clades deterministically. -/
def treeOfLaminar [LinearOrder α] (X : Finset α) (ℱ : Finset (Finset α))
    (len : Finset α → ℝ) : PhyloTree α :=
  if h1 : X.card = 1 then
    .leaf (X.min' (Finset.card_pos.mp (by omega)))
  else if 2 ≤ X.card then
    let children := (sortFinsets (maxSubclades X ℱ)).attach.map fun ⟨C, _⟩ =>
      if _hlt : C.card < X.card then (len C, treeOfLaminar C (ℱ.filter (· ⊂ C)) len)
      else (len C, .node [])
    .node children
  else .node []
termination_by X.card

private theorem maxSubclades_props [DecidableEq α] {X : Finset α} {ℱ : Finset (Finset α)}
    (h2 : 2 ≤ X.card) (hlam : IsLaminar ℱ) :
    (∀ C ∈ maxSubclades X ℱ, C.Nonempty ∧ C ⊂ X ∧ (C ∈ ℱ ∨ C.card = 1)) ∧
    (∀ C₁ ∈ maxSubclades X ℱ, ∀ C₂ ∈ maxSubclades X ℱ, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
    (∀ a ∈ X, ∃ C ∈ maxSubclades X ℱ, a ∈ C) ∧ 2 ≤ (maxSubclades X ℱ).card := by
  let 𝒞 := (ℱ.filter fun C => C.Nonempty ∧ C ⊂ X) ∪ X.image fun a => {a}
  have h𝒞_sub : ∀ C ∈ 𝒞, C.Nonempty ∧ C ⊂ X ∧ (C ∈ ℱ ∨ C.card = 1) := fun C hC => by
    rcases Finset.mem_union.mp hC with hF | hS
    · obtain ⟨hCF, hne, hss⟩ := Finset.mem_filter.mp hF; exact ⟨hne, hss, Or.inl hCF⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨Finset.singleton_nonempty a, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr ha, fun heq => by rw [← heq] at h2; simp at h2⟩,
        Or.inr (Finset.card_singleton a)⟩
  have h𝒞_lam : IsLaminar 𝒞 := fun C₁ h₁ C₂ h₂ => by
    rcases Finset.mem_union.mp h₁ with h₁F | h₁S
    · rcases Finset.mem_union.mp h₂ with h₂F | h₂S
      · exact hlam C₁ (Finset.mem_filter.mp h₁F).1 C₂ (Finset.mem_filter.mp h₂F).1
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₂S
        by_cases ha : a ∈ C₁
        · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr ha))
        · exact Or.inl (Finset.disjoint_singleton_right.mpr ha)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₁S
      by_cases ha : a ∈ C₂
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr ha))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr ha)
  have h1 : ∀ C ∈ maxSubclades X ℱ, C.Nonempty ∧ C ⊂ X ∧ (C ∈ ℱ ∨ C.card = 1) :=
    fun C hC => h𝒞_sub C (Finset.mem_filter.mp hC).1
  have h3 : ∀ a ∈ X, ∃ C ∈ maxSubclades X ℱ, a ∈ C := fun a ha => by
    let 𝒞a := 𝒞.filter fun D => a ∈ D
    obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image 𝒞a Finset.card ⟨{a}, Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩), Finset.mem_singleton_self a⟩⟩
    obtain ⟨hM𝒞, haM⟩ := Finset.mem_filter.mp hM
    exact ⟨M, Finset.mem_filter.mpr ⟨hM𝒞, fun D hD hMD =>
      Finset.eq_of_subset_of_card_le hMD (hMmax D (Finset.mem_filter.mpr ⟨hD, hMD haM⟩))⟩, haM⟩
  refine ⟨h1, fun C₁ hC₁ C₂ hC₂ hne => ?_, h3, ?_⟩
  · obtain ⟨hC₁𝒞, hmax₁⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨hC₂𝒞, hmax₂⟩ := Finset.mem_filter.mp hC₂
    rcases h𝒞_lam C₁ hC₁𝒞 C₂ hC₂𝒞 with hd | hsub | hsub
    · exact hd
    · exact absurd (hmax₁ C₂ hC₂𝒞 hsub) hne
    · exact absurd (hmax₂ C₁ hC₁𝒞 hsub).symm hne
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨C₁, hC₁, _⟩ := h3 a ha
    obtain ⟨b, hbX, hbC₁⟩ := Finset.exists_of_ssubset (h1 C₁ hC₁).2.1
    obtain ⟨C₂, hC₂, hbC₂⟩ := h3 b hbX
    exact Finset.one_lt_card.mpr ⟨C₁, hC₁, C₂, hC₂, fun heq => hbC₁ (heq ▸ hbC₂)⟩

private theorem nodup_leafListAux_of_pairwise [DecidableEq α] :
    ∀ {cs : List (ℝ × PhyloTree α)}, (∀ p ∈ cs, p.2.UniqueLeaves) →
    (cs.Pairwise fun p q => Disjoint p.2.leaves q.2.leaves) → (PhyloTree.leafListAux cs).Nodup
  | [], _, _ => by rw [PhyloTree.leafListAux_nil]; exact List.nodup_nil
  | (w, t) :: rest, hu, hdisj => by
    rw [List.pairwise_cons] at hdisj; rw [PhyloTree.leafListAux_cons, List.nodup_append]
    refine ⟨hu (w, t) List.mem_cons_self, nodup_leafListAux_of_pairwise
      (fun q hq => hu q (List.mem_cons_of_mem _ hq)) hdisj.2, fun a ha b hb hab => ?_⟩
    subst hab; obtain ⟨q, hq, haq⟩ := PhyloTree.mem_leafListAux_iff.mp hb
    exact Finset.disjoint_left.mp (hdisj.1 q hq) (List.mem_toFinset.mpr ha)
      (List.mem_toFinset.mpr haq)

/-- Well-formedness of `treeOfLaminar`: exact leaf set, unique leaves, properness, and strictly
positive branch lengths. -/
theorem treeOfLaminar_spec [LinearOrder α] (X : Finset α) (ℱ : Finset (Finset α))
    (len : Finset α → ℝ) (hX : X.Nonempty) (hlam : IsLaminar ℱ)
    (hlen : ∀ C, C.Nonempty → C ⊂ X → (C ∈ ℱ ∨ C.card = 1) → 0 < len C) :
    (treeOfLaminar X ℱ len).leaves = X ∧ (treeOfLaminar X ℱ len).UniqueLeaves ∧
    (treeOfLaminar X ℱ len).IsProper ∧ (treeOfLaminar X ℱ len).HasPosBranches := by
  rw [treeOfLaminar]
  by_cases h1 : X.card = 1
  · simp only [h1, ↓reduceDIte]
    have hsing : X = {X.min' hX} := by obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simp
    exact ⟨by rw [PhyloTree.leaves_leaf]; exact hsing.symm, PhyloTree.uniqueLeaves_leaf _,
      PhyloTree.isProper_leaf _, PhyloTree.hasPosBranches_leaf _⟩
  · have h2 : 2 ≤ X.card := by have := Finset.card_pos.mpr hX; omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    obtain ⟨hMsub, hMdisj, hMcov, hMcard⟩ := maxSubclades_props h2 hlam
    let L := sortFinsets (maxSubclades X ℱ)
    obtain ⟨hLmem, hLnd, hLlen⟩ := sortFinsets_spec (maxSubclades X ℱ)
    have hchild : ∀ C (hCL : C ∈ L), C.card < X.card ∧ 0 < len C ∧
          (treeOfLaminar C (ℱ.filter (· ⊂ C)) len).leaves = C ∧
          (treeOfLaminar C (ℱ.filter (· ⊂ C)) len).UniqueLeaves ∧
          (treeOfLaminar C (ℱ.filter (· ⊂ C)) len).IsProper ∧
          (treeOfLaminar C (ℱ.filter (· ⊂ C)) len).HasPosBranches := fun C hCL => by
      obtain ⟨hCne, hCss, hCmem⟩ := hMsub C ((hLmem C).mp hCL)
      have ih := treeOfLaminar_spec C (ℱ.filter (· ⊂ C)) len hCne
        (fun D₁ h₁ D₂ h₂ => hlam D₁ (Finset.mem_filter.mp h₁).1 D₂ (Finset.mem_filter.mp h₂).1)
        (fun D hDne hDss hDm => hlen D hDne (hDss.trans hCss)
          (hDm.imp (fun h => (Finset.mem_filter.mp h).1) id))
      exact ⟨Finset.card_lt_card hCss, hlen C hCne hCss hCmem, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩
    let children := L.attach.map fun ⟨C, _⟩ =>
      if _hlt : C.card < X.card then (len C, treeOfLaminar C (ℱ.filter (· ⊂ C)) len)
      else (len C, .node [])
    have hmem_ch : ∀ p ∈ children, ∃ C, ∃ hCL : C ∈ L,
        p = (len C, treeOfLaminar C (ℱ.filter (· ⊂ C)) len) := fun p hp => by
      obtain ⟨⟨C, hCL⟩, _, rfl⟩ := List.mem_map.mp hp; exact ⟨C, hCL, by simp [(hchild C hCL).1]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext a; rw [PhyloTree.mem_leaves_node_iff]
      constructor
      · rintro ⟨p, hp, ha⟩; obtain ⟨C, hCL, rfl⟩ := hmem_ch p hp
        rw [(hchild C hCL).2.2.1] at ha; exact (hMsub C ((hLmem C).mp hCL)).2.1.subset ha
      · intro ha; obtain ⟨C, hCM, haC⟩ := hMcov a ha; have hCL : C ∈ L := (hLmem C).mpr hCM
        exact ⟨(len C, treeOfLaminar C (ℱ.filter (· ⊂ C)) len),
          List.mem_map.mpr ⟨⟨C, hCL⟩, List.mem_attach _ _, by simp [(hchild C hCL).1]⟩,
          by rw [(hchild C hCL).2.2.1]; exact haC⟩
    · refine nodup_leafListAux_of_pairwise
        (fun p hp => by obtain ⟨C, hCL, rfl⟩ := hmem_ch p hp; exact (hchild C hCL).2.2.2.1) ?_
      have hpw : L.attach.Pairwise fun x y => x.1 ≠ y.1 :=
        (List.pairwise_map (R := (· ≠ ·)) (f := Subtype.val) (l := L.attach)).mp
          (by simpa [List.attach_map_val] using (List.nodup_iff_pairwise_ne.mp hLnd))
      refine List.pairwise_map.mpr (hpw.imp fun {x y} hne => ?_)
      rcases x with ⟨C₁, hC₁⟩; rcases y with ⟨C₂, hC₂⟩
      simp only [(hchild C₁ hC₁).1, (hchild C₂ hC₂).1, ↓reduceDIte,
        (hchild C₁ hC₁).2.2.1, (hchild C₂ hC₂).2.2.1]
      exact hMdisj C₁ ((hLmem C₁).mp hC₁) C₂ ((hLmem C₂).mp hC₂) hne
    · rw [PhyloTree.isProper_node_iff]
      exact ⟨by simp only [List.length_map, List.length_attach, hLlen]; exact hMcard,
        fun p hp => by obtain ⟨C, hCL, rfl⟩ := hmem_ch p hp; exact (hchild C hCL).2.2.2.2.1⟩
    · rw [PhyloTree.hasPosBranches_node_iff]
      intro p hp; obtain ⟨C, hCL, rfl⟩ := hmem_ch p hp
      exact ⟨(hchild C hCL).2.1, (hchild C hCL).2.2.2.2.2⟩
termination_by X.card
decreasing_by exact Finset.card_lt_card hCss

/-- The weighted majority-rule consensus subtree `(connLen, S*)` for MCS leaf set `A`
(Section 3, `submission.tex:222-244`). -/
@[expose] noncomputable def buildConsensusSubtree [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : ℝ × PhyloTree α :=
  (consensusConnLen 𝒯 i A, treeOfLaminar A (majoritySplits 𝒯 i A) (consensusEdgeLen 𝒯 i A))

/-- Well-formedness of `buildConsensusSubtree`: exact leaf set `A`, unique leaves, properness,
strictly positive internal and connecting branch lengths. -/
theorem buildConsensusSubtree_spec [LinearOrder α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A : Finset α}
    (hAne : A.Nonempty) (hAsub : A ⊆ 𝒯.missingTaxa i) (hsup : 0 < cladeSupportCount 𝒯 i A) :
    (buildConsensusSubtree 𝒯 i A).2.leaves = A ∧
    (buildConsensusSubtree 𝒯 i A).2.UniqueLeaves ∧
    (buildConsensusSubtree 𝒯 i A).2.IsProper ∧
    (buildConsensusSubtree 𝒯 i A).2.HasPosBranches ∧
    0 < (buildConsensusSubtree 𝒯 i A).1 := by
  have hne : contributingIndices 𝒯 i A ≠ [] := contributingIndices_ne_nil_iff.mpr hsup
  have hconn := consensusConnLen_pos hAsub hne
  have hspec := treeOfLaminar_spec A (majoritySplits 𝒯 i A) (consensusEdgeLen 𝒯 i A) hAne
    (majoritySplits_laminar hne) fun C _ hCss hCm => by
      rcases hCm with hmaj | hcard1
      · exact consensusEdgeLen_pos_of_majority hne (Finset.mem_filter.mp hmaj).2
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
        obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ hne
        have haT : a ∈ (𝒯.trees[j₀]).leaves := PhyloTree.mem_clades_subset_leaves
          (mem_contributingIndices_iff.mp hj₀).2 (Finset.singleton_subset_iff.mp hCss.subset)
        refine consensusEdgeLen_pos
          ⟨j₀, hj₀, PhyloTree.singleton_mem_clades_of_mem_leaves haT⟩ fun j hj _ heq => ?_
        have hlt := Finset.card_lt_card hCss
        have hle := Finset.card_le_card
          (PhyloTree.mem_clades_subset_leaves (mem_contributingIndices_iff.mp hj).2)
        have hc := congrArg Finset.card heq; omega
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, hconn⟩

/-- Permutation invariance of `buildConsensusSubtree` (used in Theorem 4, `th:unique`). -/
theorem buildConsensusSubtree_perm_invariant [LinearOrder α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A : Finset α) :
    buildConsensusSubtree 𝒯₁ i₁ A = buildConsensusSubtree 𝒯₂ i₂ A := by
  unfold buildConsensusSubtree
  have hlen : consensusEdgeLen 𝒯₁ i₁ A = consensusEdgeLen 𝒯₂ i₂ A :=
    funext fun sp => consensusEdgeLen_eq_of_perm hperm htgt A sp
  rw [consensusConnLen_eq_of_perm hperm htgt A, majoritySplits_eq_of_perm hperm htgt A, hlen]

end WeightedConsensus

end Papers.arxiv_2604_23984
