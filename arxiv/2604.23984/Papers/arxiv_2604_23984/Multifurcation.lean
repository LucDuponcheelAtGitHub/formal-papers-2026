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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic Multifurcation Resolution and Normalized Branch Score Distance

This module formalizes two components of Koshkarov and Tahiri, *Polynomial-time completion of
phylogenetic tree sets* (`arXiv:2604.23984`):

1. **Deterministic multifurcation resolution** (Section 4.2, Proposition 2,
   `submission.tex:476-494`): recursively sorting children of multifurcating internal nodes by
   their smallest descendant leaf label and repeatedly pairing the first two children beneath a
   zero-length internal branch produces a uniquely determined bifurcating refinement preserving
   the leaf set, all pairwise leaf-to-leaf distances, and all original clades.
2. **Branch Score Distance and normalized BSD** (Section 5.3, Equation 11,
   `submission.tex:527-537`): well-definedness (positivity of the denominator), `[0, 1]`
   boundedness, scale invariance under uniform positive branch-length rescaling, and invariance
   under multifurcation resolution.

## Main definitions

* `Papers.arxiv_2604_23984.minLeaf`, `childMinLe`, `resolveStep`, `resolveList`,
  `resolveMultifurcations`: deterministic multifurcation resolution procedure.
* `Papers.arxiv_2604_23984.IsZeroBranchRefinement`: zero-branch clade-preserving refinement.
* `Papers.arxiv_2604_23984.orderedLeafPairs`, `bsd`, `bsdDenom`, `bsdNorm`, `scaleBranches`:
  Branch Score Distance, normalized BSD (Equation 11), and uniform branch scaling.

## Main results

* `Papers.arxiv_2604_23984.proposition_multifurcation_resolution`: Proposition 2
  (`prop:multifurc-resolution`).
* `Papers.arxiv_2604_23984.multifurcation_resolution_witness`: unconditional concrete witness
  on a 4-leaf trifurcating tree.
* `Papers.arxiv_2604_23984.bsdDenom_pos`, `bsdNorm_mem_Icc`, `bsdNorm_scale`,
  `bsd_resolveMultifurcations`, `bsdNorm_resolveMultifurcations`: mathematical properties of
  normalized BSD (`submission.tex:537`).
-/

public section

namespace Papers.arxiv_2604_23984

variable {α : Type*}

/-! ### Local Equational Lemmas for `PhyloTree` Operations -/

private theorem leafList_leaf (a : α) : (PhyloTree.leaf a).leafList = [a] := rfl
private theorem leafList_node (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).leafList = PhyloTree.leafListAux cs := rfl
private theorem leafListAux_nil :
    PhyloTree.leafListAux ([] : List (ℝ × PhyloTree α)) = [] := rfl
private theorem leafListAux_cons (w : ℝ) (t : PhyloTree α) (rest : List (ℝ × PhyloTree α)) :
    PhyloTree.leafListAux ((w, t) :: rest) = t.leafList ++ PhyloTree.leafListAux rest := rfl
private theorem leaves_eq_toFinset [DecidableEq α] (T : PhyloTree α) :
    T.leaves = T.leafList.toFinset := rfl
private theorem uniqueLeaves_iff (T : PhyloTree α) : T.UniqueLeaves ↔ T.leafList.Nodup := Iff.rfl

private theorem isBinary_leaf (a : α) : (PhyloTree.leaf a).IsBinary := by
  generalize h : PhyloTree.leaf a = T
  fun_cases PhyloTree.IsBinary T <;> cases h; trivial

private theorem isBinary_node (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).IsBinary ↔ cs.length = 2 ∧ ∀ p ∈ cs, p.2.IsBinary := by
  generalize h : PhyloTree.node cs = T
  fun_cases PhyloTree.IsBinary T <;> cases h; exact Iff.rfl

private theorem atMostBinary_leaf (a : α) : (PhyloTree.leaf a).AtMostBinary := by
  generalize h : PhyloTree.leaf a = T
  fun_cases PhyloTree.AtMostBinary T <;> cases h; trivial

private theorem atMostBinary_node (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).AtMostBinary ↔ cs.length ≤ 2 ∧ ∀ p ∈ cs, p.2.AtMostBinary := by
  generalize h : PhyloTree.node cs = T
  fun_cases PhyloTree.AtMostBinary T <;> cases h; exact Iff.rfl

private theorem isProper_leaf (a : α) : (PhyloTree.leaf a).IsProper := by
  generalize h : PhyloTree.leaf a = T
  fun_cases PhyloTree.IsProper T <;> cases h; trivial

private theorem isProper_node (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).IsProper ↔ 2 ≤ cs.length ∧ ∀ p ∈ cs, p.2.IsProper := by
  generalize h : PhyloTree.node cs = T
  fun_cases PhyloTree.IsProper T <;> cases h; exact Iff.rfl

private theorem hasNonneg_leaf (a : α) : (PhyloTree.leaf a).HasNonnegBranches := by
  generalize h : PhyloTree.leaf a = T
  fun_cases PhyloTree.HasNonnegBranches T <;> cases h; trivial

private theorem hasNonneg_node (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).HasNonnegBranches ↔ ∀ p ∈ cs, 0 ≤ p.1 ∧ p.2.HasNonnegBranches := by
  generalize h : PhyloTree.node cs = T
  fun_cases PhyloTree.HasNonnegBranches T <;> cases h; exact Iff.rfl

private theorem hasPos_leaf (a : α) : (PhyloTree.leaf a).HasPosBranches := by
  generalize h : PhyloTree.leaf a = T
  fun_cases PhyloTree.HasPosBranches T <;> cases h; trivial

private theorem hasPos_node (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).HasPosBranches ↔ ∀ p ∈ cs, 0 < p.1 ∧ p.2.HasPosBranches := by
  generalize h : PhyloTree.node cs = T
  fun_cases PhyloTree.HasPosBranches T <;> cases h; exact Iff.rfl

private theorem clades_leaf [DecidableEq α] (a : α) :
    (PhyloTree.leaf a).clades = {{a}} := rfl
private theorem clades_node [DecidableEq α] (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).clades = insert (PhyloTree.node cs).leaves (PhyloTree.cladesAux cs) := rfl
private theorem cladesAux_nil [DecidableEq α] :
    PhyloTree.cladesAux ([] : List (ℝ × PhyloTree α)) = ∅ := rfl
private theorem cladesAux_cons [DecidableEq α] (w : ℝ) (t : PhyloTree α)
    (rest : List (ℝ × PhyloTree α)) :
    PhyloTree.cladesAux ((w, t) :: rest) = t.clades ∪ PhyloTree.cladesAux rest := rfl

private theorem subtreeAt_nil (T : PhyloTree α) : T.subtreeAt [] = some T := rfl
private theorem subtreeAt_leaf_cons (a : α) (k : ℕ) (r : TreePos) :
    (PhyloTree.leaf a).subtreeAt (k :: r) = none := rfl
private theorem subtreeAt_node_cons (cs : List (ℝ × PhyloTree α)) (k : ℕ) (r : TreePos) :
    (PhyloTree.node cs).subtreeAt (k :: r) =
      match cs[k]? with | none => none | some (_, child) => child.subtreeAt r := rfl

private theorem edgeLen_node_singleton (cs : List (ℝ × PhyloTree α)) (k : ℕ) :
    (PhyloTree.node cs).edgeLen [k] =
      match cs[k]? with | none => 0 | some (w, _) => w := rfl
private theorem edgeLen_node_cons_cons (cs : List (ℝ × PhyloTree α)) (k j : ℕ) (r : TreePos) :
    (PhyloTree.node cs).edgeLen (k :: j :: r) =
      match cs[k]? with | none => 0 | some (_, child) => child.edgeLen (j :: r) := rfl

private theorem rootDistPos_nil (T : PhyloTree α) : T.rootDistPos [] = 0 := rfl
private theorem rootDistPos_leaf_cons (a : α) (k : ℕ) (r : TreePos) :
    (PhyloTree.leaf a).rootDistPos (k :: r) = 0 := rfl
private theorem rootDistPos_node_cons (cs : List (ℝ × PhyloTree α)) (k : ℕ) (r : TreePos) :
    (PhyloTree.node cs).rootDistPos (k :: r) =
      match cs[k]? with | none => 0 | some (w, child) => w + child.rootDistPos r := rfl

private theorem leafPos_node [DecidableEq α] (a : α) (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).leafPos a = PhyloTree.leafPosAux a 0 cs := rfl
private theorem leafPosAux_cons [DecidableEq α] (a : α) (idx : ℕ) (w : ℝ) (t : PhyloTree α)
    (rest : List (ℝ × PhyloTree α)) :
    PhyloTree.leafPosAux a idx ((w, t) :: rest) =
      match t.leafPos a with
      | some p => some (idx :: p)
      | none => PhyloTree.leafPosAux a (idx + 1) rest := rfl

private theorem commonPrefix_cons_cons (a b : ℕ) (as bs : TreePos) :
    PhyloTree.commonPrefix (a :: as) (b :: bs) =
      if a = b then a :: PhyloTree.commonPrefix as bs else [] := rfl
private theorem distPos_eq (T : PhyloTree α) (p q : TreePos) :
    T.distPos p q =
      T.rootDistPos p + T.rootDistPos q - 2 * T.rootDistPos (PhyloTree.commonPrefix p q) := rfl
private theorem leafDist_eq [DecidableEq α] (T : PhyloTree α) (a b : α) :
    T.leafDist a b = match T.leafPos a, T.leafPos b with
      | some p, some q => T.distPos p q | _, _ => 0 := rfl

/-! ### Helper Bounds and Structural Lemmas -/

private theorem sizeOf_snd_lt_node {cs : List (ℝ × PhyloTree α)} {p : ℝ × PhyloTree α}
    (hp : p ∈ cs) : sizeOf p.2 < sizeOf (PhyloTree.node cs) := by
  have h1 : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2 : sizeOf p.2 < sizeOf p := by
    rcases p with ⟨w, t⟩; simp only [Prod.mk.sizeOf_spec]; omega
  simp only [PhyloTree.node.sizeOf_spec]; omega

/-- A tree is binary iff it is both proper and at-most-binary. -/
theorem isBinary_iff_isProper_and_atMostBinary (T : PhyloTree α) :
    T.IsBinary ↔ T.IsProper ∧ T.AtMostBinary := by
  refine ⟨fun h => ⟨h.isProper, h.atMostBinary⟩, fun ⟨hp, ha⟩ => ?_⟩
  match T with
  | .leaf a => exact isBinary_leaf a
  | .node cs =>
    rw [isProper_node] at hp; rw [atMostBinary_node] at ha; rw [isBinary_node]
    exact ⟨by omega, fun p hmem =>
      (isBinary_iff_isProper_and_atMostBinary p.2).mpr ⟨hp.2 p hmem, ha.2 p hmem⟩⟩
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

private theorem leafListAux_perm {cs₁ cs₂ : List (ℝ × PhyloTree α)}
    (h : List.Perm cs₁ cs₂) :
    List.Perm (PhyloTree.leafListAux cs₁) (PhyloTree.leafListAux cs₂) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons p _ ih => rcases p with ⟨_, t⟩; exact List.Perm.append_left t.leafList ih
  | swap p₁ p₂ _ =>
    rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩
    simp only [leafListAux_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem cladesAux_perm [DecidableEq α] {cs₁ cs₂ : List (ℝ × PhyloTree α)}
    (h : List.Perm cs₁ cs₂) :
    PhyloTree.cladesAux cs₁ = PhyloTree.cladesAux cs₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨_, _⟩; simp [cladesAux_cons, ih]
  | swap p₁ p₂ _ =>
    rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩
    exact Finset.union_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mem_cladesAux_of_mem [DecidableEq α] {cs : List (ℝ × PhyloTree α)}
    {p : ℝ × PhyloTree α} (hp : p ∈ cs) : p.2.clades ⊆ PhyloTree.cladesAux cs := by
  induction cs with
  | nil => simp at hp
  | cons c rest ih =>
    rcases c with ⟨_, _⟩; simp only [cladesAux_cons]
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih hrest) Finset.subset_union_right

private theorem leaves_mem_clades [DecidableEq α] (T : PhyloTree α) : T.leaves ∈ T.clades := by
  cases T with
  | leaf a => simp [clades_leaf, leaves_eq_toFinset, leafList_leaf]
  | node cs => simp [clades_node]

/-! ### Deterministic Multifurcation Resolution (Section 4.2) -/

/-- Smallest leaf label in `T` under a linear order, or `none` if `T` has no leaves. -/
@[expose] def minLeaf [LinearOrder α] (T : PhyloTree α) : Option α :=
  match T.leafList with
  | [] => none
  | a :: rest => some (rest.foldl min a)

/-- Comparison predicate on optional minimum leaf labels (`none` sorts before `some`). -/
@[expose] def optMinLe [LinearOrder α] : Option α → Option α → Bool
  | some a, some b => decide (a ≤ b)
  | none, _ => true
  | some _, none => false

/-- Deterministic child comparator ordering weighted subtrees by their smallest leaf label. -/
@[expose] def childMinLe [LinearOrder α] (c₁ c₂ : ℝ × PhyloTree α) : Bool :=
  optMinLe (minLeaf c₁.2) (minLeaf c₂.2)

/-- Insertion step for deterministic child sorting by `childMinLe`. -/
@[expose] def insertChild [LinearOrder α] (x : ℝ × PhyloTree α) :
    List (ℝ × PhyloTree α) → List (ℝ × PhyloTree α)
  | [] => [x]
  | y :: ys => if childMinLe x y then x :: y :: ys else y :: insertChild x ys

/-- Deterministic sorting of a child list by `minLeaf`. -/
@[expose] def sortChildren [LinearOrder α] :
    List (ℝ × PhyloTree α) → List (ℝ × PhyloTree α)
  | [] => []
  | x :: xs => insertChild x (sortChildren xs)

private theorem insertChild_perm [LinearOrder α] (x : ℝ × PhyloTree α)
    (xs : List (ℝ × PhyloTree α)) : List.Perm (insertChild x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertChild]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

/-- `sortChildren cs` is a permutation of `cs`. -/
theorem sortChildren_perm [LinearOrder α] (cs : List (ℝ × PhyloTree α)) :
    List.Perm (sortChildren cs) cs := by
  induction cs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertChild_perm x (sortChildren xs)).trans (List.Perm.cons x ih)

/-- Single local multifurcation resolution step: if `cs.length > 2`, sort `cs` by `minLeaf` and
replace the first two children `c₁, c₂` with `(0, .node [c₁, c₂])`. -/
@[expose] def resolveStep [LinearOrder α] (cs : List (ℝ × PhyloTree α)) :
    List (ℝ × PhyloTree α) :=
  if 2 < cs.length then
    match sortChildren cs with
    | c₁ :: c₂ :: rest => (0, .node [c₁, c₂]) :: rest
    | other => other
  else cs

private theorem resolveStep_eq_of_gt [LinearOrder α] {cs : List (ℝ × PhyloTree α)}
    (h : 2 < cs.length) :
    ∃ c₁ c₂ rest, sortChildren cs = c₁ :: c₂ :: rest ∧
      resolveStep cs = (0, .node [c₁, c₂]) :: rest := by
  have hlen : (sortChildren cs).length = cs.length := (sortChildren_perm cs).length_eq
  cases hsort : sortChildren cs with
  | nil => rw [hsort] at hlen; simp at hlen; omega
  | cons c₁ tl =>
    cases tl with
    | nil => rw [hsort] at hlen; simp at hlen; omega
    | cons c₂ rest =>
      refine ⟨c₁, c₂, rest, rfl, ?_⟩
      unfold resolveStep
      simp [h, hsort]

private theorem resolveStep_length_lt [LinearOrder α] {cs : List (ℝ × PhyloTree α)}
    (h : 2 < cs.length) : (resolveStep cs).length < cs.length := by
  obtain ⟨c₁, c₂, rest, hsort, hstep⟩ := resolveStep_eq_of_gt h
  have hlen : (sortChildren cs).length = cs.length := (sortChildren_perm cs).length_eq
  rw [hsort] at hlen; rw [hstep]; simp only [List.length_cons] at hlen ⊢; omega

/-- Iterated local resolution at an internal node, repeating `resolveStep` until at most two
children remain. -/
@[expose] def resolveList [LinearOrder α] (cs : List (ℝ × PhyloTree α)) :
    List (ℝ × PhyloTree α) :=
  if _h : 2 < cs.length then
    resolveList (resolveStep cs)
  else cs
termination_by cs.length
decreasing_by exact resolveStep_length_lt _h

private theorem resolveList_ind [LinearOrder α] (P : List (ℝ × PhyloTree α) → Prop)
    (hstep : ∀ cs, 2 < cs.length → P cs → P (resolveStep cs))
    {cs : List (ℝ × PhyloTree α)} (h0 : P cs) : P (resolveList cs) := by
  rw [resolveList]
  split_ifs with h
  · exact resolveList_ind P hstep (hstep cs h h0)
  · exact h0
termination_by cs.length
decreasing_by exact resolveStep_length_lt h

private theorem resolveList_of_le_two [LinearOrder α] {cs : List (ℝ × PhyloTree α)}
    (h : cs.length ≤ 2) : resolveList cs = cs := by
  rw [resolveList]
  have hnot : ¬ (2 < cs.length) := by omega
  simp [hnot]

private theorem resolveList_length_le_two [LinearOrder α] (cs : List (ℝ × PhyloTree α)) :
    (resolveList cs).length ≤ 2 := by
  rw [resolveList]
  split_ifs with h
  · exact resolveList_length_le_two (resolveStep cs)
  · omega
termination_by cs.length
decreasing_by exact resolveStep_length_lt h

mutual
/-- Full deterministic multifurcation resolution on a phylogenetic tree
(Section 4.2, Proposition 2, `submission.tex:480-482`). -/
@[expose] def resolveMultifurcations [LinearOrder α] : PhyloTree α → PhyloTree α
  | .leaf a => .leaf a
  | .node cs => .node (resolveList (resolveChildren cs))

/-- Recursive application of `resolveMultifurcations` to each child in a child list. -/
@[expose] def resolveChildren [LinearOrder α] :
    List (ℝ × PhyloTree α) → List (ℝ × PhyloTree α)
  | [] => []
  | (w, t) :: rest => (w, resolveMultifurcations t) :: resolveChildren rest
end

/-- `T'` is a zero-branch refinement of `T`: it has the same leaf set, preserves every clade of
`T`, and every newly introduced non-root internal branch has length `0`. -/
@[expose] def IsZeroBranchRefinement [DecidableEq α] (T T' : PhyloTree α) : Prop :=
  T'.leaves = T.leaves ∧
  T.clades ⊆ T'.clades ∧
  ∀ p, (T'.subtreeAt p).isSome → p ≠ [] → ∀ S, T'.subtreeAt p = some S →
    S.leaves ∉ T.clades → T'.edgeLen p = 0

private theorem mem_resolveChildren_iff [LinearOrder α] {cs : List (ℝ × PhyloTree α)}
    {p : ℝ × PhyloTree α} :
    p ∈ resolveChildren cs ↔ ∃ q ∈ cs, p = (q.1, resolveMultifurcations q.2) := by
  induction cs with
  | nil => simp [resolveChildren]
  | cons c rest ih =>
    rcases c with ⟨w, t⟩
    simp only [resolveChildren, List.mem_cons, ih]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨(w, t), Or.inl rfl, rfl⟩
      · exact ⟨q, Or.inr hq, rfl⟩
    · rintro ⟨q, rfl | hq, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, hq, rfl⟩

private theorem resolveChildren_length [LinearOrder α] (cs : List (ℝ × PhyloTree α)) :
    (resolveChildren cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, _⟩; simp [resolveChildren, ih]

/-! ### Structural Preservation Lemmas -/

private theorem resolveStep_leafListAux_perm [LinearOrder α] {cs : List (ℝ × PhyloTree α)}
    (h : 2 < cs.length) :
    List.Perm (PhyloTree.leafListAux (resolveStep cs)) (PhyloTree.leafListAux cs) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, rest, hsort, hstep⟩ := resolveStep_eq_of_gt h
  have hperm := leafListAux_perm (hsort ▸ sortChildren_perm cs)
  rw [hstep]
  simpa only [leafListAux_cons, leafListAux_nil, leafList_node, List.append_nil,
    List.append_assoc] using hperm

private theorem resolveList_leafListAux_perm [LinearOrder α] (cs : List (ℝ × PhyloTree α)) :
    List.Perm (PhyloTree.leafListAux (resolveList cs)) (PhyloTree.leafListAux cs) :=
  resolveList_ind (fun l => List.Perm (PhyloTree.leafListAux l) (PhyloTree.leafListAux cs))
    (fun _ h ih => (resolveStep_leafListAux_perm h).trans ih) (List.Perm.refl _)

mutual
/-- `resolveMultifurcations T` has a permutation of `T.leafList`. -/
theorem resolveMultifurcations_leafList_perm [LinearOrder α] (T : PhyloTree α) :
    List.Perm (resolveMultifurcations T).leafList T.leafList := by
  match T with
  | .leaf _ => exact List.Perm.refl _
  | .node cs =>
    simp only [resolveMultifurcations, leafList_node]
    exact (resolveList_leafListAux_perm _).trans (resolveChildren_leafListAux_perm cs)

private theorem resolveChildren_leafListAux_perm [LinearOrder α]
    (cs : List (ℝ × PhyloTree α)) :
    List.Perm (PhyloTree.leafListAux (resolveChildren cs)) (PhyloTree.leafListAux cs) := by
  match cs with
  | [] => exact List.Perm.refl _
  | (_, t) :: rest =>
    simp only [resolveChildren, leafListAux_cons]
    exact List.Perm.append (resolveMultifurcations_leafList_perm t)
      (resolveChildren_leafListAux_perm rest)
end

/-- `resolveMultifurcations` preserves the leaf set `L(T)`. -/
theorem resolveMultifurcations_leaves [LinearOrder α] (T : PhyloTree α) :
    (resolveMultifurcations T).leaves = T.leaves := by
  ext a
  simp only [leaves_eq_toFinset, List.mem_toFinset]
  exact (resolveMultifurcations_leafList_perm T).mem_iff

/-- `resolveMultifurcations` preserves uniqueness of leaf labels. -/
theorem resolveMultifurcations_uniqueLeaves [LinearOrder α] {T : PhyloTree α}
    (hu : T.UniqueLeaves) : (resolveMultifurcations T).UniqueLeaves :=
  (resolveMultifurcations_leafList_perm T).nodup_iff.mpr hu

/-- Every internal node of `resolveMultifurcations T` has at most two children. -/
theorem resolveMultifurcations_atMostBinary [LinearOrder α] (T : PhyloTree α) :
    (resolveMultifurcations T).AtMostBinary := by
  match T with
  | .leaf a => exact atMostBinary_leaf a
  | .node cs =>
    simp only [resolveMultifurcations]; rw [atMostBinary_node]
    refine ⟨resolveList_length_le_two _, resolveList_ind (fun l => ∀ p ∈ l, p.2.AtMostBinary)
      (fun l hlen hl => ?_) (fun p hp => ?_)⟩
    · obtain ⟨c₁, c₂, rest, hsort, hstep⟩ := resolveStep_eq_of_gt hlen
      have hmem : ∀ q ∈ c₁ :: c₂ :: rest, q.2.AtMostBinary := fun q hq =>
        hl q ((sortChildren_perm l).mem_iff.mp (hsort ▸ hq))
      rw [hstep]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · rw [atMostBinary_node]
        refine ⟨by simp, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq2
        · exact hmem _ List.mem_cons_self
        · rcases List.mem_cons.mp hq2 with rfl | hq3
          · exact hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · simp at hq3
      · exact hmem p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
    · obtain ⟨q, hq, rfl⟩ := mem_resolveChildren_iff.mp hp
      exact resolveMultifurcations_atMostBinary q.2
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hq

/-- Any at-most-binary tree is a fixed point of `resolveMultifurcations`. -/
theorem resolveMultifurcations_eq_self_of_atMostBinary [LinearOrder α] {T : PhyloTree α}
    (h : T.AtMostBinary) : resolveMultifurcations T = T := by
  match T with
  | .leaf _ => rfl
  | .node cs =>
    rw [atMostBinary_node] at h
    simp only [resolveMultifurcations]
    have hch : ∀ l : List (ℝ × PhyloTree α),
        (∀ p ∈ l, p ∈ cs) → resolveChildren l = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨w, t⟩
        simp only [resolveChildren,
          resolveMultifurcations_eq_self_of_atMostBinary (h.2 (w, t) (hl _ List.mem_cons_self)),
          ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    rw [hch cs (fun _ hp => hp), resolveList_of_le_two h.1]
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node (hl (w, t) List.mem_cons_self)

/-- `resolveMultifurcations` is idempotent. -/
theorem resolveMultifurcations_idempotent [LinearOrder α] (T : PhyloTree α) :
    resolveMultifurcations (resolveMultifurcations T) = resolveMultifurcations T :=
  resolveMultifurcations_eq_self_of_atMostBinary (resolveMultifurcations_atMostBinary T)

/-- `resolveMultifurcations` preserves `IsProper`. -/
theorem resolveMultifurcations_isProper [LinearOrder α] {T : PhyloTree α}
    (h : T.IsProper) : (resolveMultifurcations T).IsProper := by
  match T with
  | .leaf a => exact isProper_leaf a
  | .node cs =>
    rw [isProper_node] at h; simp only [resolveMultifurcations]; rw [isProper_node]
    refine resolveList_ind (fun l => 2 ≤ l.length ∧ ∀ p ∈ l, p.2.IsProper)
      (fun l hgt hl => ?_) ⟨by rw [resolveChildren_length]; exact h.1, fun p hp => ?_⟩
    · obtain ⟨c₁, c₂, rest, hsort, hstep⟩ := resolveStep_eq_of_gt hgt
      have hlen' : (c₁ :: c₂ :: rest).length = l.length := hsort ▸ (sortChildren_perm l).length_eq
      have hmem : ∀ q ∈ c₁ :: c₂ :: rest, q.2.IsProper := fun q hq =>
        hl.2 q ((sortChildren_perm l).mem_iff.mp (hsort ▸ hq))
      rw [hstep]
      refine ⟨by simp only [List.length_cons] at hlen' ⊢; omega, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hrest
      · rw [isProper_node]
        refine ⟨by simp, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq2
        · exact hmem _ List.mem_cons_self
        · rcases List.mem_cons.mp hq2 with rfl | hq3
          · exact hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · simp at hq3
      · exact hmem p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
    · obtain ⟨q, hq, rfl⟩ := mem_resolveChildren_iff.mp hp
      exact resolveMultifurcations_isProper (h.2 q hq)
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hq

/-- `resolveMultifurcations` turns any proper tree into a strictly binary tree. -/
theorem resolveMultifurcations_isBinary [LinearOrder α] {T : PhyloTree α}
    (h : T.IsProper) : (resolveMultifurcations T).IsBinary :=
  (isBinary_iff_isProper_and_atMostBinary _).mpr
    ⟨resolveMultifurcations_isProper h, resolveMultifurcations_atMostBinary T⟩

/-- `resolveMultifurcations` preserves nonnegative branch lengths. -/
theorem resolveMultifurcations_hasNonnegBranches [LinearOrder α] {T : PhyloTree α}
    (h : T.HasNonnegBranches) : (resolveMultifurcations T).HasNonnegBranches := by
  match T with
  | .leaf a => exact hasNonneg_leaf a
  | .node cs =>
    rw [hasNonneg_node] at h; simp only [resolveMultifurcations]; rw [hasNonneg_node]
    refine resolveList_ind (fun l => ∀ p ∈ l, 0 ≤ p.1 ∧ p.2.HasNonnegBranches)
      (fun l hgt hl => ?_) (fun p hp => ?_)
    · obtain ⟨c₁, c₂, rest, hsort, hstep⟩ := resolveStep_eq_of_gt hgt
      have hmem : ∀ q ∈ c₁ :: c₂ :: rest, 0 ≤ q.1 ∧ q.2.HasNonnegBranches := fun q hq =>
        hl q ((sortChildren_perm l).mem_iff.mp (hsort ▸ hq))
      rw [hstep]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · refine ⟨le_rfl, ?_⟩; rw [hasNonneg_node]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq2
        · exact hmem _ List.mem_cons_self
        · rcases List.mem_cons.mp hq2 with rfl | hq3
          · exact hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · simp at hq3
      · exact hmem p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
    · obtain ⟨q, hq, rfl⟩ := mem_resolveChildren_iff.mp hp
      exact ⟨(h q hq).1, resolveMultifurcations_hasNonnegBranches (h q hq).2⟩
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hq

/-! ### Preservation of Pairwise Leaf Distances -/

/-- Distance from the root of `T` to leaf `a` (or `0` if `a ∉ L(T)`). -/
@[expose] def rootDistLeaf [DecidableEq α] (T : PhyloTree α) (a : α) : ℝ :=
  match T.leafPos a with
  | some p => T.rootDistPos p
  | none => 0

private theorem leafPosAux_eq_some_of_getElem [DecidableEq α]
    {cs : List (ℝ × PhyloTree α)} (hnd : (PhyloTree.leafListAux cs).Nodup)
    (idx : ℕ) {k : ℕ} (hk : k < cs.length) {a : α} {p : TreePos}
    (hp : cs[k].2.leafPos a = some p) :
    PhyloTree.leafPosAux a idx cs = some ((idx + k) :: p) := by
  induction cs generalizing idx k with
  | nil => simp at hk
  | cons c rest ih =>
    rcases c with ⟨_, t⟩
    simp only [leafListAux_cons, List.nodup_append] at hnd
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      simp [leafPosAux_cons, hp]
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      simp only [List.getElem_cons_succ] at hp
      have ha_rest : a ∈ PhyloTree.leafListAux rest :=
        PhyloTree.mem_leafListAux_iff.mpr
          ⟨rest[k']'hk', List.getElem_mem hk', (PhyloTree.leafPos_isSome_iff a _).mp (by simp [hp])⟩
      have hnone : t.leafPos a = none := by
        cases hlp : t.leafPos a with
        | none => rfl
        | some _ =>
          have hat : a ∈ t.leafList := (PhyloTree.leafPos_isSome_iff a t).mp (by simp [hlp])
          exact absurd rfl (hnd.2.2 a hat a ha_rest)
      simp only [leafPosAux_cons, hnone]
      rw [ih hnd.2.1 (idx + 1) hk' hp]
      congr 2; omega

private theorem leafPos_node_of_getElem [DecidableEq α]
    {cs : List (ℝ × PhyloTree α)} (hu : (PhyloTree.node cs).UniqueLeaves)
    {k : ℕ} (hk : k < cs.length) {a : α} {p : TreePos}
    (hp : cs[k].2.leafPos a = some p) :
    (PhyloTree.node cs).leafPos a = some (k :: p) := by
  simpa [leafPos_node] using leafPosAux_eq_some_of_getElem hu 0 hk hp

private theorem rootDistLeaf_node_of_mem [DecidableEq α]
    {cs : List (ℝ × PhyloTree α)} (hu : (PhyloTree.node cs).UniqueLeaves)
    {w : ℝ} {t : PhyloTree α} (hmem : (w, t) ∈ cs) {a : α} (ha : a ∈ t.leafList) :
    rootDistLeaf (.node cs) a = w + rootDistLeaf t a := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((PhyloTree.leafPos_isSome_iff a t).mpr ha)
  have hnode := leafPos_node_of_getElem hu hk (by rw [hget]; exact hp)
  simp only [rootDistLeaf, hnode, hp, rootDistPos_node_cons, List.getElem?_eq_getElem hk, hget]

private theorem leafDist_node_same [DecidableEq α]
    {cs : List (ℝ × PhyloTree α)} (hu : (PhyloTree.node cs).UniqueLeaves)
    {w : ℝ} {t : PhyloTree α} (hmem : (w, t) ∈ cs)
    {a b : α} (ha : a ∈ t.leafList) (hb : b ∈ t.leafList) :
    (PhyloTree.node cs).leafDist a b = t.leafDist a b := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.mp ((PhyloTree.leafPos_isSome_iff a t).mpr ha)
  obtain ⟨pb, hpb⟩ := Option.isSome_iff_exists.mp ((PhyloTree.leafPos_isSome_iff b t).mpr hb)
  have hna := leafPos_node_of_getElem hu hk (by rw [hget]; exact hpa)
  have hnb := leafPos_node_of_getElem hu hk (by rw [hget]; exact hpb)
  simp only [leafDist_eq, hna, hnb, hpa, hpb, distPos_eq,
    commonPrefix_cons_cons, ↓reduceIte, rootDistPos_node_cons,
    List.getElem?_eq_getElem hk, hget]
  ring

private theorem leafDist_node_diff [DecidableEq α]
    {cs : List (ℝ × PhyloTree α)} (hu : (PhyloTree.node cs).UniqueLeaves)
    {w₁ w₂ : ℝ} {t₁ t₂ : PhyloTree α}
    (hmem₁ : (w₁, t₁) ∈ cs) (hmem₂ : (w₂, t₂) ∈ cs)
    {a b : α} (ha : a ∈ t₁.leafList) (hb : b ∈ t₂.leafList) (hb₁ : b ∉ t₁.leafList) :
    (PhyloTree.node cs).leafDist a b =
      (w₁ + rootDistLeaf t₁ a) + (w₂ + rootDistLeaf t₂ b) := by
  obtain ⟨i, hi, hgeti⟩ := List.mem_iff_getElem.mp hmem₁
  obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hmem₂
  have hij : i ≠ j := by
    rintro rfl; rw [hgeti] at hgetj; injection hgetj with _ ht; subst ht; exact hb₁ hb
  obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.mp ((PhyloTree.leafPos_isSome_iff a t₁).mpr ha)
  obtain ⟨pb, hpb⟩ := Option.isSome_iff_exists.mp ((PhyloTree.leafPos_isSome_iff b t₂).mpr hb)
  have hna := leafPos_node_of_getElem hu hi (by rw [hgeti]; exact hpa)
  have hnb := leafPos_node_of_getElem hu hj (by rw [hgetj]; exact hpb)
  simp only [leafDist_eq, rootDistLeaf, hna, hnb, hpa, hpb, distPos_eq,
    commonPrefix_cons_cons, hij, ↓reduceIte, rootDistPos_node_cons, rootDistPos_nil,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hgeti, hgetj]
  ring

private theorem rootDistLeaf_node_perm [DecidableEq α]
    {cs₁ cs₂ : List (ℝ × PhyloTree α)} (hperm : List.Perm cs₁ cs₂)
    (hu : (PhyloTree.node cs₂).UniqueLeaves) {a : α} (ha : a ∈ (PhyloTree.node cs₂).leafList) :
    rootDistLeaf (.node cs₁) a = rootDistLeaf (.node cs₂) a := by
  have hu₁ : (PhyloTree.node cs₁).UniqueLeaves := (leafListAux_perm hperm).nodup_iff.mpr hu
  obtain ⟨⟨w, t⟩, hmem, hat⟩ := PhyloTree.mem_leafListAux_iff.mp ha
  rw [rootDistLeaf_node_of_mem hu₁ (hperm.mem_iff.mpr hmem) hat,
    rootDistLeaf_node_of_mem hu hmem hat]

private theorem leafDist_node_perm [DecidableEq α]
    {cs₁ cs₂ : List (ℝ × PhyloTree α)} (hperm : List.Perm cs₁ cs₂)
    (hu : (PhyloTree.node cs₂).UniqueLeaves)
    {a b : α} (ha : a ∈ (PhyloTree.node cs₂).leafList) (hb : b ∈ (PhyloTree.node cs₂).leafList) :
    (PhyloTree.node cs₁).leafDist a b = (PhyloTree.node cs₂).leafDist a b := by
  have hu₁ : (PhyloTree.node cs₁).UniqueLeaves := (leafListAux_perm hperm).nodup_iff.mpr hu
  obtain ⟨⟨w₁, t₁⟩, hmem₁, hat₁⟩ := PhyloTree.mem_leafListAux_iff.mp ha
  by_cases hbt₁ : b ∈ t₁.leafList
  · rw [leafDist_node_same hu₁ (hperm.mem_iff.mpr hmem₁) hat₁ hbt₁,
      leafDist_node_same hu hmem₁ hat₁ hbt₁]
  · obtain ⟨⟨w₂, t₂⟩, hmem₂, hbt₂⟩ := PhyloTree.mem_leafListAux_iff.mp hb
    rw [leafDist_node_diff hu₁ (hperm.mem_iff.mpr hmem₁) (hperm.mem_iff.mpr hmem₂) hat₁ hbt₂ hbt₁,
      leafDist_node_diff hu hmem₁ hmem₂ hat₁ hbt₂ hbt₁]

private theorem uniqueLeaves_group_pair {w₁ w₂ : ℝ} {t₁ t₂ : PhyloTree α}
    {rest : List (ℝ × PhyloTree α)}
    (hu : (PhyloTree.node ((w₁, t₁) :: (w₂, t₂) :: rest)).UniqueLeaves) :
    (PhyloTree.node ((0, .node [(w₁, t₁), (w₂, t₂)]) :: rest)).UniqueLeaves := by
  simpa only [uniqueLeaves_iff, leafList_node, leafListAux_cons, leafListAux_nil,
    List.append_nil, List.append_assoc] using hu

private theorem uniqueLeaves_pair_of_cons {w₁ w₂ : ℝ} {t₁ t₂ : PhyloTree α}
    {rest : List (ℝ × PhyloTree α)}
    (hu : (PhyloTree.node ((w₁, t₁) :: (w₂, t₂) :: rest)).UniqueLeaves) :
    (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).UniqueLeaves := by
  simp only [uniqueLeaves_iff, leafList_node, leafListAux_cons, leafListAux_nil,
    List.append_nil, List.nodup_append] at hu ⊢
  exact ⟨hu.1, hu.2.1.1, fun x hx y hy => hu.2.2 x hx y (List.mem_append_left _ hy)⟩

private theorem rootDistLeaf_group_pair [DecidableEq α]
    {c₁ c₂ : ℝ × PhyloTree α} {rest : List (ℝ × PhyloTree α)}
    (hu : (PhyloTree.node (c₁ :: c₂ :: rest)).UniqueLeaves)
    {a : α} (ha : a ∈ (PhyloTree.node (c₁ :: c₂ :: rest)).leafList) :
    rootDistLeaf (.node ((0, .node [c₁, c₂]) :: rest)) a =
      rootDistLeaf (.node (c₁ :: c₂ :: rest)) a := by
  rcases c₁ with ⟨w₁, t₁⟩; rcases c₂ with ⟨w₂, t₂⟩
  have hu' := uniqueLeaves_group_pair hu
  have huN := uniqueLeaves_pair_of_cons hu
  have h1N : (w₁, t₁) ∈ [(w₁, t₁), (w₂, t₂)] := List.mem_cons_self
  have h2N : (w₂, t₂) ∈ [(w₁, t₁), (w₂, t₂)] := List.mem_cons_of_mem _ List.mem_cons_self
  have h1C : (w₁, t₁) ∈ (w₁, t₁) :: (w₂, t₂) :: rest := List.mem_cons_self
  have h2C : (w₂, t₂) ∈ (w₁, t₁) :: (w₂, t₂) :: rest := List.mem_cons_of_mem _ List.mem_cons_self
  simp only [leafList_node, leafListAux_cons, List.mem_append] at ha
  rcases ha with ha₁ | ha₂ | harest
  · have haN : a ∈ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList := by
      simp [leafList_node, leafListAux_cons, leafListAux_nil, ha₁]
    rw [rootDistLeaf_node_of_mem hu' List.mem_cons_self haN,
      rootDistLeaf_node_of_mem huN h1N ha₁, rootDistLeaf_node_of_mem hu h1C ha₁]; ring
  · have haN : a ∈ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList := by
      simp [leafList_node, leafListAux_cons, leafListAux_nil, ha₂]
    rw [rootDistLeaf_node_of_mem hu' List.mem_cons_self haN,
      rootDistLeaf_node_of_mem huN h2N ha₂, rootDistLeaf_node_of_mem hu h2C ha₂]; ring
  · obtain ⟨⟨w, t⟩, hmem, hat⟩ := PhyloTree.mem_leafListAux_iff.mp harest
    rw [rootDistLeaf_node_of_mem hu' (List.mem_cons_of_mem _ hmem) hat,
      rootDistLeaf_node_of_mem hu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)) hat]

private theorem leafDist_group_pair_cross [DecidableEq α]
    {w₁ w₂ : ℝ} {t₁ t₂ : PhyloTree α} {rest : List (ℝ × PhyloTree α)}
    (hu : (PhyloTree.node ((w₁, t₁) :: (w₂, t₂) :: rest)).UniqueLeaves)
    {a b : α} (haN : a ∈ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList)
    (hbN : b ∉ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList)
    (hbr : b ∈ PhyloTree.leafListAux rest) :
    (PhyloTree.node ((0, .node [(w₁, t₁), (w₂, t₂)]) :: rest)).leafDist a b =
      (PhyloTree.node ((w₁, t₁) :: (w₂, t₂) :: rest)).leafDist a b := by
  have hu' := uniqueLeaves_group_pair hu
  have huN := uniqueLeaves_pair_of_cons hu
  obtain ⟨⟨w, t⟩, hmem, hbt⟩ := PhyloTree.mem_leafListAux_iff.mp hbr
  rw [leafDist_node_diff hu' List.mem_cons_self (List.mem_cons_of_mem _ hmem) haN hbt hbN]
  have h1N : (w₁, t₁) ∈ [(w₁, t₁), (w₂, t₂)] := List.mem_cons_self
  have h2N : (w₂, t₂) ∈ [(w₁, t₁), (w₂, t₂)] := List.mem_cons_of_mem _ List.mem_cons_self
  have h1C : (w₁, t₁) ∈ (w₁, t₁) :: (w₂, t₂) :: rest := List.mem_cons_self
  have h2C : (w₂, t₂) ∈ (w₁, t₁) :: (w₂, t₂) :: rest := List.mem_cons_of_mem _ List.mem_cons_self
  have hmC := List.mem_cons_of_mem (w₁, t₁) (List.mem_cons_of_mem (w₂, t₂) hmem)
  simp only [leafList_node, leafListAux_cons, leafListAux_nil, List.append_nil,
    List.mem_append] at haN hbN
  rcases haN with ha₁ | ha₂
  · rw [rootDistLeaf_node_of_mem huN h1N ha₁,
      leafDist_node_diff hu h1C hmC ha₁ hbt (fun h => hbN (Or.inl h))]; ring
  · rw [rootDistLeaf_node_of_mem huN h2N ha₂,
      leafDist_node_diff hu h2C hmC ha₂ hbt (fun h => hbN (Or.inr h))]; ring

private theorem leafDist_group_pair [DecidableEq α]
    {c₁ c₂ : ℝ × PhyloTree α} {rest : List (ℝ × PhyloTree α)}
    (hu : (PhyloTree.node (c₁ :: c₂ :: rest)).UniqueLeaves)
    {a b : α}
    (ha : a ∈ (PhyloTree.node (c₁ :: c₂ :: rest)).leafList)
    (hb : b ∈ (PhyloTree.node (c₁ :: c₂ :: rest)).leafList) :
    (PhyloTree.node ((0, .node [c₁, c₂]) :: rest)).leafDist a b =
      (PhyloTree.node (c₁ :: c₂ :: rest)).leafDist a b := by
  rcases c₁ with ⟨w₁, t₁⟩; rcases c₂ with ⟨w₂, t₂⟩
  have hu' := uniqueLeaves_group_pair hu
  have huN := uniqueLeaves_pair_of_cons hu
  have h1N : (w₁, t₁) ∈ [(w₁, t₁), (w₂, t₂)] := List.mem_cons_self
  have h2N : (w₂, t₂) ∈ [(w₁, t₁), (w₂, t₂)] := List.mem_cons_of_mem _ List.mem_cons_self
  have h1C : (w₁, t₁) ∈ (w₁, t₁) :: (w₂, t₂) :: rest := List.mem_cons_self
  have h2C : (w₂, t₂) ∈ (w₁, t₁) :: (w₂, t₂) :: rest := List.mem_cons_of_mem _ List.mem_cons_self
  have hdisj₁₂ : ∀ x ∈ t₁.leafList, x ∉ t₂.leafList := by
    simp only [uniqueLeaves_iff, leafList_node, leafListAux_cons, List.nodup_append] at hu
    exact fun x hx₁ hx₂ => hu.2.2 x hx₁ x (List.mem_append_left _ hx₂) rfl
  have hmemN : ∀ x, x ∈ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList ↔
      x ∈ t₁.leafList ∨ x ∈ t₂.leafList := fun x => by
    simp [leafList_node, leafListAux_cons, leafListAux_nil]
  have to_rest : ∀ x, x ∈ (PhyloTree.node ((w₁, t₁) :: (w₂, t₂) :: rest)).leafList →
      x ∉ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList → x ∈ PhyloTree.leafListAux rest := by
    intro x hx hxN
    simp only [leafList_node, leafListAux_cons, List.mem_append] at hx
    rcases hx with hx₁ | hx₂ | hxr
    · exact absurd ((hmemN x).mpr (Or.inl hx₁)) hxN
    · exact absurd ((hmemN x).mpr (Or.inr hx₂)) hxN
    · exact hxr
  by_cases haN : a ∈ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList
  · by_cases hbN : b ∈ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList
    · rw [leafDist_node_same hu' List.mem_cons_self haN hbN]
      rcases (hmemN a).mp haN with ha₁ | ha₂ <;> rcases (hmemN b).mp hbN with hb₁ | hb₂
      · rw [leafDist_node_same huN h1N ha₁ hb₁, leafDist_node_same hu h1C ha₁ hb₁]
      · have hbn : b ∉ t₁.leafList := fun h => hdisj₁₂ b h hb₂
        rw [leafDist_node_diff huN h1N h2N ha₁ hb₂ hbn, leafDist_node_diff hu h1C h2C ha₁ hb₂ hbn]
      · have hbn : b ∉ t₂.leafList := fun h => hdisj₁₂ b hb₁ h
        rw [leafDist_node_diff huN h2N h1N ha₂ hb₁ hbn, leafDist_node_diff hu h2C h1C ha₂ hb₁ hbn]
      · rw [leafDist_node_same huN h2N ha₂ hb₂, leafDist_node_same hu h2C ha₂ hb₂]
    · exact leafDist_group_pair_cross hu haN hbN (to_rest b hb hbN)
  · by_cases hbN : b ∈ (PhyloTree.node [(w₁, t₁), (w₂, t₂)]).leafList
    · rw [PhyloTree.leafDist_symm, PhyloTree.leafDist_symm (PhyloTree.node (_ :: _ :: _))]
      exact leafDist_group_pair_cross hu hbN haN (to_rest a ha haN)
    · obtain ⟨⟨wa, ta⟩, hmema, hat⟩ := PhyloTree.mem_leafListAux_iff.mp (to_rest a ha haN)
      by_cases hbt : b ∈ ta.leafList
      · rw [leafDist_node_same hu' (List.mem_cons_of_mem _ hmema) hat hbt,
          leafDist_node_same hu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmema)) hat hbt]
      · obtain ⟨⟨wb, tb⟩, hmemb, hbtb⟩ := PhyloTree.mem_leafListAux_iff.mp (to_rest b hb hbN)
        rw [leafDist_node_diff hu' (List.mem_cons_of_mem _ hmema) (List.mem_cons_of_mem _ hmemb)
            hat hbtb hbt,
          leafDist_node_diff hu
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmema))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmemb)) hat hbtb hbt]

private theorem resolveList_rootDistLeaf [LinearOrder α] {cs : List (ℝ × PhyloTree α)}
    (hu : (PhyloTree.node cs).UniqueLeaves) {a : α} (ha : a ∈ (PhyloTree.node cs).leafList) :
    rootDistLeaf (.node (resolveList cs)) a = rootDistLeaf (.node cs) a := by
  refine (resolveList_ind
    (fun l => (PhyloTree.node l).UniqueLeaves ∧ a ∈ (PhyloTree.node l).leafList ∧
      rootDistLeaf (.node l) a = rootDistLeaf (.node cs) a)
    (fun l h ⟨hul, hal, heq⟩ => ?_) ⟨hu, ha, rfl⟩).2.2
  have hp := resolveStep_leafListAux_perm h
  obtain ⟨c₁, c₂, rest, hsort, hstep⟩ := resolveStep_eq_of_gt h
  have hps := sortChildren_perm l
  have huS : (PhyloTree.node (c₁ :: c₂ :: rest)).UniqueLeaves :=
    (leafListAux_perm (hsort ▸ hps)).nodup_iff.mpr hul
  have haS : a ∈ (PhyloTree.node (c₁ :: c₂ :: rest)).leafList :=
    (leafListAux_perm (hsort ▸ hps)).mem_iff.mpr hal
  refine ⟨hp.nodup_iff.mpr hul, hp.mem_iff.mpr hal, ?_⟩
  rw [hstep, rootDistLeaf_group_pair huS haS, ← hsort, rootDistLeaf_node_perm hps hul hal, heq]

private theorem resolveList_leafDist [LinearOrder α] {cs : List (ℝ × PhyloTree α)}
    (hu : (PhyloTree.node cs).UniqueLeaves)
    {a b : α} (ha : a ∈ (PhyloTree.node cs).leafList) (hb : b ∈ (PhyloTree.node cs).leafList) :
    (PhyloTree.node (resolveList cs)).leafDist a b = (PhyloTree.node cs).leafDist a b := by
  refine (resolveList_ind
    (fun l => (PhyloTree.node l).UniqueLeaves ∧
      a ∈ (PhyloTree.node l).leafList ∧ b ∈ (PhyloTree.node l).leafList ∧
      (PhyloTree.node l).leafDist a b = (PhyloTree.node cs).leafDist a b)
    (fun l h ⟨hul, hal, hbl, heq⟩ => ?_) ⟨hu, ha, hb, rfl⟩).2.2.2
  have hp := resolveStep_leafListAux_perm h
  obtain ⟨c₁, c₂, rest, hsort, hstep⟩ := resolveStep_eq_of_gt h
  have hps := sortChildren_perm l
  have huS : (PhyloTree.node (c₁ :: c₂ :: rest)).UniqueLeaves :=
    (leafListAux_perm (hsort ▸ hps)).nodup_iff.mpr hul
  have haS : a ∈ (PhyloTree.node (c₁ :: c₂ :: rest)).leafList :=
    (leafListAux_perm (hsort ▸ hps)).mem_iff.mpr hal
  have hbS : b ∈ (PhyloTree.node (c₁ :: c₂ :: rest)).leafList :=
    (leafListAux_perm (hsort ▸ hps)).mem_iff.mpr hbl
  refine ⟨hp.nodup_iff.mpr hul, hp.mem_iff.mpr hal, hp.mem_iff.mpr hbl, ?_⟩
  rw [hstep, leafDist_group_pair huS haS hbS, ← hsort, leafDist_node_perm hps hul hal hbl, heq]

private theorem uniqueLeaves_of_mem_children {cs : List (ℝ × PhyloTree α)}
    (hu : (PhyloTree.node cs).UniqueLeaves) {p : ℝ × PhyloTree α} (hp : p ∈ cs) :
    p.2.UniqueLeaves := by
  induction cs with
  | nil => simp at hp
  | cons c rest ih =>
    rcases c with ⟨_, _⟩
    simp only [uniqueLeaves_iff, leafList_node, leafListAux_cons, List.nodup_append] at hu
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact hu.1
    · exact ih hu.2.1 hrest

/-- `resolveMultifurcations` preserves root-to-leaf distances on unique-leaf trees. -/
theorem rootDistLeaf_resolveMultifurcations [LinearOrder α] {T : PhyloTree α}
    (hu : T.UniqueLeaves) {a : α} (ha : a ∈ T.leafList) :
    rootDistLeaf (resolveMultifurcations T) a = rootDistLeaf T a := by
  match T with
  | .leaf _ => rfl
  | .node cs =>
    simp only [resolveMultifurcations]
    have hperm := resolveChildren_leafListAux_perm cs
    have huC : (PhyloTree.node (resolveChildren cs)).UniqueLeaves := hperm.nodup_iff.mpr hu
    have haC : a ∈ (PhyloTree.node (resolveChildren cs)).leafList := hperm.mem_iff.mpr ha
    rw [resolveList_rootDistLeaf huC haC]
    obtain ⟨⟨w, t⟩, hmem, hat⟩ := PhyloTree.mem_leafListAux_iff.mp ha
    have hat' : a ∈ (resolveMultifurcations t).leafList :=
      (resolveMultifurcations_leafList_perm t).mem_iff.mpr hat
    have hmem' : (w, resolveMultifurcations t) ∈ resolveChildren cs :=
      mem_resolveChildren_iff.mpr ⟨(w, t), hmem, rfl⟩
    rw [rootDistLeaf_node_of_mem huC hmem' hat', rootDistLeaf_node_of_mem hu hmem hat,
      rootDistLeaf_resolveMultifurcations (uniqueLeaves_of_mem_children hu hmem) hat]
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

private theorem leafPos_eq_none_of_not_mem [DecidableEq α] {T : PhyloTree α} {a : α}
    (ha : a ∉ T.leafList) : T.leafPos a = none := by
  cases hlp : T.leafPos a with
  | none => rfl
  | some _ => exact absurd ((PhyloTree.leafPos_isSome_iff a T).mp (by simp [hlp])) ha

/-- `resolveMultifurcations` preserves all pairwise leaf distances on unique-leaf trees
(Proposition 2(i), `submission.tex:481`). -/
theorem leafDist_resolveMultifurcations [LinearOrder α] {T : PhyloTree α}
    (hu : T.UniqueLeaves) (a b : α) :
    (resolveMultifurcations T).leafDist a b = T.leafDist a b := by
  by_cases ha : a ∈ T.leafList
  · by_cases hb : b ∈ T.leafList
    · match T with
      | .leaf _ => rfl
      | .node cs =>
        simp only [resolveMultifurcations]
        have hperm := resolveChildren_leafListAux_perm cs
        have huC : (PhyloTree.node (resolveChildren cs)).UniqueLeaves := hperm.nodup_iff.mpr hu
        have haC : a ∈ (PhyloTree.node (resolveChildren cs)).leafList := hperm.mem_iff.mpr ha
        have hbC : b ∈ (PhyloTree.node (resolveChildren cs)).leafList := hperm.mem_iff.mpr hb
        rw [resolveList_leafDist huC haC hbC]
        obtain ⟨⟨w₁, t₁⟩, hmem₁, hat₁⟩ := PhyloTree.mem_leafListAux_iff.mp ha
        have hat₁' : a ∈ (resolveMultifurcations t₁).leafList :=
          (resolveMultifurcations_leafList_perm t₁).mem_iff.mpr hat₁
        have hm₁' : (w₁, resolveMultifurcations t₁) ∈ resolveChildren cs :=
          mem_resolveChildren_iff.mpr ⟨(w₁, t₁), hmem₁, rfl⟩
        by_cases hbt₁ : b ∈ t₁.leafList
        · have hbt₁' : b ∈ (resolveMultifurcations t₁).leafList :=
            (resolveMultifurcations_leafList_perm t₁).mem_iff.mpr hbt₁
          rw [leafDist_node_same huC hm₁' hat₁' hbt₁', leafDist_node_same hu hmem₁ hat₁ hbt₁,
            leafDist_resolveMultifurcations (uniqueLeaves_of_mem_children hu hmem₁) a b]
        · have hbt₁' : b ∉ (resolveMultifurcations t₁).leafList := fun h =>
            hbt₁ ((resolveMultifurcations_leafList_perm t₁).mem_iff.mp h)
          obtain ⟨⟨w₂, t₂⟩, hmem₂, hbt₂⟩ := PhyloTree.mem_leafListAux_iff.mp hb
          have hbt₂' : b ∈ (resolveMultifurcations t₂).leafList :=
            (resolveMultifurcations_leafList_perm t₂).mem_iff.mpr hbt₂
          have hm₂' : (w₂, resolveMultifurcations t₂) ∈ resolveChildren cs :=
            mem_resolveChildren_iff.mpr ⟨(w₂, t₂), hmem₂, rfl⟩
          rw [leafDist_node_diff huC hm₁' hm₂' hat₁' hbt₂' hbt₁',
            leafDist_node_diff hu hmem₁ hmem₂ hat₁ hbt₂ hbt₁,
            rootDistLeaf_resolveMultifurcations (uniqueLeaves_of_mem_children hu hmem₁) hat₁,
            rootDistLeaf_resolveMultifurcations (uniqueLeaves_of_mem_children hu hmem₂) hbt₂]
    · have hb' : b ∉ (resolveMultifurcations T).leafList := fun h =>
        hb ((resolveMultifurcations_leafList_perm T).mem_iff.mp h)
      simp [leafDist_eq, leafPos_eq_none_of_not_mem hb, leafPos_eq_none_of_not_mem hb']
  · have ha' : a ∉ (resolveMultifurcations T).leafList := fun h =>
      ha ((resolveMultifurcations_leafList_perm T).mem_iff.mp h)
    simp [leafDist_eq, leafPos_eq_none_of_not_mem ha, leafPos_eq_none_of_not_mem ha']
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem₁

/-! ### Clade Preservation and Zero-Branch Refinement -/

private def ChildrenZeroOutside [DecidableEq α] (C : Finset (Finset α))
    (cs : List (ℝ × PhyloTree α)) : Prop :=
  ∀ p ∈ cs,
    (p.2.leaves ∉ C → p.1 = 0) ∧
    (∀ q S, q ≠ [] → p.2.subtreeAt q = some S → S.leaves ∉ C → p.2.edgeLen q = 0)

private theorem resolveList_cladesAux [LinearOrder α] (cs : List (ℝ × PhyloTree α)) :
    PhyloTree.cladesAux cs ⊆ PhyloTree.cladesAux (resolveList cs) :=
  resolveList_ind (fun l => PhyloTree.cladesAux cs ⊆ PhyloTree.cladesAux l) (fun l h ih => by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, rest, hsort, hstep⟩ := resolveStep_eq_of_gt h
    have hperm := cladesAux_perm (hsort ▸ sortChildren_perm l)
    refine Finset.Subset.trans ih ?_
    rw [← hperm, hstep]
    intro X hX
    simp only [cladesAux_cons, cladesAux_nil, clades_node, Finset.mem_union,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hX ⊢
    tauto) Finset.Subset.rfl

private theorem resolveList_childrenZeroOutside [LinearOrder α] {C : Finset (Finset α)}
    {cs : List (ℝ × PhyloTree α)} (h0 : ChildrenZeroOutside C cs) :
    ChildrenZeroOutside C (resolveList cs) :=
  resolveList_ind (ChildrenZeroOutside C) (fun l hgt hl => by
    obtain ⟨c₁, c₂, rest, hsort, hstep⟩ := resolveStep_eq_of_gt hgt
    have hS : ChildrenZeroOutside C (c₁ :: c₂ :: rest) := fun p hp =>
      hl p ((sortChildren_perm l).mem_iff.mp (hsort ▸ hp))
    have hc₁ := hS c₁ List.mem_cons_self
    have hc₂ := hS c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hstep]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · refine ⟨fun _ => rfl, fun q S hq hsub hnotC => ?_⟩
      match q with
      | [] => exact absurd rfl hq
      | [0] =>
        simp only [subtreeAt_node_cons, List.getElem?_cons_zero, subtreeAt_nil,
          Option.some.injEq] at hsub
        subst hsub; exact hc₁.1 hnotC
      | [1] =>
        simp only [subtreeAt_node_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
          subtreeAt_nil, Option.some.injEq] at hsub
        subst hsub; exact hc₂.1 hnotC
      | 0 :: j :: r =>
        simp only [subtreeAt_node_cons, List.getElem?_cons_zero] at hsub
        exact hc₁.2 (j :: r) S (List.cons_ne_nil _ _) hsub hnotC
      | 1 :: j :: r =>
        simp only [subtreeAt_node_cons, List.getElem?_cons_succ, List.getElem?_cons_zero] at hsub
        exact hc₂.2 (j :: r) S (List.cons_ne_nil _ _) hsub hnotC
      | (k + 2) :: _ => simp [subtreeAt_node_cons] at hsub
    · exact hS p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))) h0

/-- `resolveMultifurcations T` is a zero-branch refinement of `T`
(Proposition 2(iii), `submission.tex:481-482`). -/
theorem resolveMultifurcations_isZeroBranchRefinement [LinearOrder α] (T : PhyloTree α) :
    IsZeroBranchRefinement T (resolveMultifurcations T) := by
  match T with
  | .leaf _ =>
    refine ⟨rfl, Finset.Subset.rfl, fun p _ hp S hsub _ => ?_⟩
    cases p with
    | nil => exact absurd rfl hp
    | cons _ _ => simp [resolveMultifurcations, subtreeAt_leaf_cons] at hsub
  | .node cs =>
    have hleaves := resolveMultifurcations_leaves (.node cs)
    have hih : ∀ p ∈ cs, IsZeroBranchRefinement p.2 (resolveMultifurcations p.2) := fun p hp =>
      resolveMultifurcations_isZeroBranchRefinement p.2
    have hclades_ch : PhyloTree.cladesAux cs ⊆ PhyloTree.cladesAux (resolveChildren cs) := by
      have rec_cl : ∀ l : List (ℝ × PhyloTree α),
          (∀ q ∈ l, q.2.clades ⊆ (resolveMultifurcations q.2).clades) →
          PhyloTree.cladesAux l ⊆ PhyloTree.cladesAux (resolveChildren l) := by
        intro l hl
        induction l with
        | nil => exact Finset.Subset.rfl
        | cons c rest ih =>
          rcases c with ⟨_, _⟩; simp only [resolveChildren, cladesAux_cons]
          exact Finset.union_subset_union (hl _ List.mem_cons_self)
            (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact rec_cl cs (fun q hq => (hih q hq).2.1)
    have hclades : (PhyloTree.node cs).clades ⊆ (resolveMultifurcations (.node cs)).clades := by
      simp only [resolveMultifurcations, clades_node]
      rw [show (PhyloTree.node (resolveList (resolveChildren cs))).leaves =
        (PhyloTree.node cs).leaves from hleaves]
      exact Finset.insert_subset_insert _ (hclades_ch.trans (resolveList_cladesAux _))
    have hzero_ch : ChildrenZeroOutside (PhyloTree.node cs).clades (resolveChildren cs) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_resolveChildren_iff.mp hp
      have href := hih q hq
      have hsubC : q.2.clades ⊆ (PhyloTree.node cs).clades :=
        (mem_cladesAux_of_mem hq).trans (Finset.subset_insert _ _)
      refine ⟨fun hnotC => ?_, fun r S hr hsub hnotC =>
        href.2.2 r (by simp [hsub]) hr S hsub (fun hS => hnotC (hsubC hS))⟩
      exfalso; rw [href.1] at hnotC; exact hnotC (hsubC (leaves_mem_clades q.2))
    have hzero := resolveList_childrenZeroOutside hzero_ch
    refine ⟨hleaves, hclades, fun p _ hp S hsub hnotC => ?_⟩
    simp only [resolveMultifurcations] at hsub ⊢
    match p with
    | [] => exact absurd rfl hp
    | [k] =>
      cases hget : (resolveList (resolveChildren cs))[k]? with
      | none => simp [subtreeAt_node_cons, hget] at hsub
      | some pair =>
        rcases pair with ⟨w, t⟩
        simp only [subtreeAt_node_cons, hget, subtreeAt_nil, Option.some.injEq] at hsub
        subst hsub
        simp only [edgeLen_node_singleton, hget]
        exact (hzero (w, t) (List.mem_of_getElem? hget)).1 hnotC
    | k :: j :: r =>
      cases hget : (resolveList (resolveChildren cs))[k]? with
      | none => simp [subtreeAt_node_cons, hget] at hsub
      | some pair =>
        rcases pair with ⟨w, t⟩
        simp only [subtreeAt_node_cons, hget] at hsub
        simp only [edgeLen_node_cons_cons, hget]
        exact (hzero (w, t) (List.mem_of_getElem? hget)).2 (j :: r) S (List.cons_ne_nil _ _)
          hsub hnotC
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hp

/-! ### Proposition 2 (`prop:multifurc-resolution`) -/

/-- **Proposition 2 (Multifurcation resolution, `submission.tex:480-482`)**:
For any proper phylogenetic tree `T` with unique leaf labels and nonnegative branch lengths,
`T' := resolveMultifurcations T` is a strictly binary (hence at-most-binary) phylogenetic tree
with unique leaves and nonnegative branch lengths satisfying:
- **(i)** all pairwise leaf distances are preserved: `T'.leafDist a b = T.leafDist a b`,
- **(ii)** the leaf set is preserved: `T'.leaves = T.leaves`,
- **(iii)** `resolveMultifurcations` is idempotent (`resolveMultifurcations T' = T'`), and `T'` is
  a zero-branch refinement of `T`. -/
theorem proposition_multifurcation_resolution [LinearOrder α] {T : PhyloTree α}
    (hu : T.UniqueLeaves) (hprop : T.IsProper) (hnn : T.HasNonnegBranches) :
    let T' := resolveMultifurcations T
    T'.AtMostBinary ∧
    T'.IsBinary ∧
    T'.UniqueLeaves ∧
    T'.HasNonnegBranches ∧
    (∀ a b, a ∈ T.leaves → b ∈ T.leaves → T'.leafDist a b = T.leafDist a b) ∧
    T'.leaves = T.leaves ∧
    resolveMultifurcations T' = T' ∧
    IsZeroBranchRefinement T T' :=
  ⟨resolveMultifurcations_atMostBinary T,
   resolveMultifurcations_isBinary hprop,
   resolveMultifurcations_uniqueLeaves hu,
   resolveMultifurcations_hasNonnegBranches hnn,
   fun a b _ _ => leafDist_resolveMultifurcations hu a b,
   resolveMultifurcations_leaves T,
   resolveMultifurcations_idempotent T,
   resolveMultifurcations_isZeroBranchRefinement T⟩

/-! ### Concrete Non-Degenerate Witness on a 4-Leaf Trifurcating Tree -/

/-- Concrete 4-leaf trifurcating tree with unsorted children and strictly positive branch lengths
for verifying non-vacuity and non-trivial multifurcation resolution. -/
@[expose] def trifurcatingWitnessTree : PhyloTree ℕ :=
  .node [(1, .leaf 2), (2, .node [(1, .leaf 0), (3, .leaf 3)]), (4, .leaf 1)]

/-- Unconditional non-degenerate witness: `trifurcatingWitnessTree` has 4 unique leaves, is proper
with positive branches, is strictly multifurcating (`¬ IsBinary`), and `resolveMultifurcations`
resolves it to a strictly binary tree preserving all pairwise leaf distances and clades. -/
theorem multifurcation_resolution_witness :
    let T := trifurcatingWitnessTree
    let T' := resolveMultifurcations T
    T.leaves = {0, 1, 2, 3} ∧
    T.UniqueLeaves ∧
    T.IsProper ∧
    T.HasPosBranches ∧
    ¬ T.IsBinary ∧
    T'.IsBinary ∧
    T'.leaves = T.leaves ∧
    (∀ a b, a ∈ T.leaves → b ∈ T.leaves → T'.leafDist a b = T.leafDist a b) ∧
    T.clades ⊆ T'.clades ∧
    IsZeroBranchRefinement T T' := by
  have hleaves : trifurcatingWitnessTree.leaves = {0, 1, 2, 3} := by decide
  have hu : trifurcatingWitnessTree.UniqueLeaves := by
    simp [trifurcatingWitnessTree, uniqueLeaves_iff, leafList_node, leafList_leaf,
      leafListAux_cons, leafListAux_nil]
  have hprop : trifurcatingWitnessTree.IsProper := by
    simp [trifurcatingWitnessTree, isProper_node, isProper_leaf]
  have hpos : trifurcatingWitnessTree.HasPosBranches := by
    simp only [trifurcatingWitnessTree, hasPos_node, hasPos_leaf, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by norm_num, trivial⟩,
      ⟨by norm_num, ⟨by norm_num, trivial⟩, ⟨by norm_num, trivial⟩⟩,
      ⟨by norm_num, trivial⟩⟩
  have hnotbin : ¬ trifurcatingWitnessTree.IsBinary := by
    simp [trifurcatingWitnessTree, isBinary_node]
  have hres := proposition_multifurcation_resolution hu hprop hpos.hasNonnegBranches
  exact ⟨hleaves, hu, hprop, hpos, hnotbin, hres.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

/-! ### Branch Score Distance and Normalized BSD (Section 5.3, Equation 11) -/

/-- Ordered pairs `(a, b)` of distinct leaves in `L` with `a < b`, indexing unordered leaf pairs
`{{l_a, l_b} : l_a, l_b ∈ L, a < b}` (`submission.tex:527`). -/
@[expose] def orderedLeafPairs [LinearOrder α] (L : Finset α) : Finset (α × α) :=
  (L ×ˢ L).filter fun p => p.1 < p.2

/-- Branch Score Distance `BSD(T₁, T₂) = ‖d₁ - d₂‖₂` over leaf set `L`
(`submission.tex:527`). -/
@[expose] noncomputable def bsd [LinearOrder α] (T₁ T₂ : PhyloTree α) (L : Finset α) : ℝ :=
  Real.sqrt (∑ p ∈ orderedLeafPairs L, (T₁.leafDist p.1 p.2 - T₂.leafDist p.1 p.2) ^ 2)

/-- Normalization denominator `‖max(d₁, d₂)‖₂` for normalized BSD (`submission.tex:529-535`). -/
@[expose] noncomputable def bsdDenom [LinearOrder α] (T₁ T₂ : PhyloTree α) (L : Finset α) : ℝ :=
  Real.sqrt (∑ p ∈ orderedLeafPairs L, (max (T₁.leafDist p.1 p.2) (T₂.leafDist p.1 p.2)) ^ 2)

/-- Normalized Branch Score Distance `BSD_norm(T₁, T₂) = ‖d₁ - d₂‖₂ / ‖max(d₁, d₂)‖₂`
(Equation 11, `submission.tex:531-535`). -/
@[expose] noncomputable def bsdNorm [LinearOrder α] (T₁ T₂ : PhyloTree α) (L : Finset α) : ℝ :=
  bsd T₁ T₂ L / bsdDenom T₁ T₂ L

mutual
/-- Uniformly multiply every branch length in `T` by scalar `c : ℝ`. -/
@[expose] def scaleBranches (c : ℝ) : PhyloTree α → PhyloTree α
  | .leaf a => .leaf a
  | .node cs => .node (scaleChildren c cs)

/-- Helper scaling branch lengths across a list of weighted children. -/
@[expose] def scaleChildren (c : ℝ) : List (ℝ × PhyloTree α) → List (ℝ × PhyloTree α)
  | [] => []
  | (w, t) :: rest => (c * w, scaleBranches c t) :: scaleChildren c rest
end

private theorem getElem?_scaleChildren (c : ℝ) (cs : List (ℝ × PhyloTree α)) (k : ℕ) :
    (scaleChildren c cs)[k]? = (cs[k]?).map fun p => (c * p.1, scaleBranches c p.2) := by
  induction cs generalizing k with
  | nil => simp [scaleChildren]
  | cons p rest ih =>
    rcases p with ⟨_, _⟩
    cases k with
    | zero => simp [scaleChildren]
    | succ k' => simp [scaleChildren, ih]

mutual
private theorem leafPos_scaleBranches [DecidableEq α] (c : ℝ) (a : α) (T : PhyloTree α) :
    (scaleBranches c T).leafPos a = T.leafPos a := by
  match T with
  | .leaf _ => rfl
  | .node cs => exact leafPosAux_scaleChildren c a 0 cs

private theorem leafPosAux_scaleChildren [DecidableEq α] (c : ℝ) (a : α) (idx : ℕ)
    (cs : List (ℝ × PhyloTree α)) :
    PhyloTree.leafPosAux a idx (scaleChildren c cs) = PhyloTree.leafPosAux a idx cs := by
  match cs with
  | [] => rfl
  | (_, t) :: rest =>
    simp only [scaleChildren, leafPosAux_cons, leafPos_scaleBranches c a t,
      leafPosAux_scaleChildren c a (idx + 1) rest]
end

private theorem rootDistPos_scaleBranches (c : ℝ) (T : PhyloTree α) (p : TreePos) :
    (scaleBranches c T).rootDistPos p = c * T.rootDistPos p := by
  match T, p with
  | .leaf _, [] => simp [rootDistPos_nil]
  | .leaf _, _ :: _ => simp [scaleBranches, rootDistPos_leaf_cons]
  | .node _, [] => simp [rootDistPos_nil]
  | .node cs, k :: rest =>
    simp only [scaleBranches, rootDistPos_node_cons, getElem?_scaleChildren]
    cases hget : cs[k]? with
    | none => simp
    | some pair =>
      rcases pair with ⟨w, child⟩
      have hmem : (w, child) ∈ cs := List.mem_of_getElem? hget
      simp only [Option.map_some]
      rw [rootDistPos_scaleBranches c child rest]; ring
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

/-- Scaling all branch lengths by `c` scales every pairwise leaf distance by `c`. -/
theorem leafDist_scaleBranches [DecidableEq α] (c : ℝ) (T : PhyloTree α) (a b : α) :
    (scaleBranches c T).leafDist a b = c * T.leafDist a b := by
  simp only [leafDist_eq, leafPos_scaleBranches]
  cases T.leafPos a with
  | none => simp
  | some p =>
    cases T.leafPos b with
    | none => simp
    | some q =>
      simp only [distPos_eq, rootDistPos_scaleBranches]; ring

/-- **Well-definedness of normalized BSD (`submission.tex:537`)**: if `|L| ≥ 2` and `T₁` has
strictly positive branch lengths on `L ⊆ L(T₁)`, then `bsdDenom T₁ T₂ L > 0`. -/
theorem bsdDenom_pos [LinearOrder α] {T₁ T₂ : PhyloTree α} {L : Finset α}
    (hL : 2 ≤ L.card) (hpos : T₁.HasPosBranches) (hsub : L ⊆ T₁.leaves) :
    0 < bsdDenom T₁ T₂ L := by
  unfold bsdDenom
  apply Real.sqrt_pos.mpr
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  have hex : ∃ p ∈ orderedLeafPairs L,
      0 < (max (T₁.leafDist p.1 p.2) (T₂.leafDist p.1 p.2)) ^ 2 := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, ?_⟩
      have hd : 0 < T₁.leafDist a b :=
        PhyloTree.leafDist_pos_of_ne hpos (hsub ha) (hsub hb) hne
      exact sq_pos_of_pos (lt_of_lt_of_le hd (le_max_left _ _))
    · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩, ?_⟩
      have hd : 0 < T₁.leafDist b a :=
        PhyloTree.leafDist_pos_of_ne hpos (hsub hb) (hsub ha) (Ne.symm hne)
      exact sq_pos_of_pos (lt_of_lt_of_le hd (le_max_left _ _))
  obtain ⟨p₀, hp₀, hpos₀⟩ := hex
  exact lt_of_lt_of_le hpos₀
    (Finset.single_le_sum
      (f := fun p => (max (T₁.leafDist p.1 p.2) (T₂.leafDist p.1 p.2)) ^ 2)
      (fun p _ => sq_nonneg _) hp₀)

/-- **Boundedness of normalized BSD (`submission.tex:537`)**: for trees with nonnegative branch
lengths, `0 ≤ bsdNorm T₁ T₂ L ≤ 1`. -/
theorem bsdNorm_mem_Icc [LinearOrder α] {T₁ T₂ : PhyloTree α}
    (h₁ : T₁.HasNonnegBranches) (h₂ : T₂.HasNonnegBranches) (L : Finset α) :
    0 ≤ bsdNorm T₁ T₂ L ∧ bsdNorm T₁ T₂ L ≤ 1 := by
  unfold bsdNorm
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)⟩
  unfold bsd bsdDenom
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro p _
  have hx : 0 ≤ T₁.leafDist p.1 p.2 := PhyloTree.leafDist_nonneg h₁ p.1 p.2
  have hy : 0 ≤ T₂.leafDist p.1 p.2 := PhyloTree.leafDist_nonneg h₂ p.1 p.2
  rcases le_total (T₁.leafDist p.1 p.2) (T₂.leafDist p.1 p.2) with hle | hle
  · rw [max_eq_right hle]; nlinarith
  · rw [max_eq_left hle]; nlinarith

/-- **Scale invariance of normalized BSD (`submission.tex:537`)**: multiplying all branch lengths
in both trees by any `c > 0` leaves `bsdNorm` unchanged. -/
theorem bsdNorm_scale [LinearOrder α] {c : ℝ} (hc : 0 < c)
    (T₁ T₂ : PhyloTree α) (L : Finset α) :
    bsdNorm (scaleBranches c T₁) (scaleBranches c T₂) L = bsdNorm T₁ T₂ L := by
  have hnum : bsd (scaleBranches c T₁) (scaleBranches c T₂) L = c * bsd T₁ T₂ L := by
    unfold bsd
    have hsum :
        ∑ p ∈ orderedLeafPairs L,
          ((scaleBranches c T₁).leafDist p.1 p.2 - (scaleBranches c T₂).leafDist p.1 p.2) ^ 2 =
        c ^ 2 * ∑ p ∈ orderedLeafPairs L,
          (T₁.leafDist p.1 p.2 - T₂.leafDist p.1 p.2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [leafDist_scaleBranches, leafDist_scaleBranches]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hden : bsdDenom (scaleBranches c T₁) (scaleBranches c T₂) L = c * bsdDenom T₁ T₂ L := by
    unfold bsdDenom
    have hsum :
        ∑ p ∈ orderedLeafPairs L,
          (max ((scaleBranches c T₁).leafDist p.1 p.2)
               ((scaleBranches c T₂).leafDist p.1 p.2)) ^ 2 =
        c ^ 2 * ∑ p ∈ orderedLeafPairs L,
          (max (T₁.leafDist p.1 p.2) (T₂.leafDist p.1 p.2)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [leafDist_scaleBranches, leafDist_scaleBranches, ← mul_max_of_nonneg _ _ hc.le]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  unfold bsdNorm
  rw [hnum, hden, mul_div_mul_left _ _ hc.ne']

/-- **Invariance of BSD under multifurcation resolution (`submission.tex:537`)**. -/
theorem bsd_resolveMultifurcations [LinearOrder α] {T₁ T₂ : PhyloTree α}
    (hu₁ : T₁.UniqueLeaves) (hu₂ : T₂.UniqueLeaves) (L : Finset α) :
    bsd (resolveMultifurcations T₁) (resolveMultifurcations T₂) L = bsd T₁ T₂ L := by
  unfold bsd
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [leafDist_resolveMultifurcations hu₁, leafDist_resolveMultifurcations hu₂]

/-- **Invariance of normalized BSD under multifurcation resolution (`submission.tex:537`)**. -/
theorem bsdNorm_resolveMultifurcations [LinearOrder α] {T₁ T₂ : PhyloTree α}
    (hu₁ : T₁.UniqueLeaves) (hu₂ : T₂.UniqueLeaves) (L : Finset α) :
    bsdNorm (resolveMultifurcations T₁) (resolveMultifurcations T₂) L = bsdNorm T₁ T₂ L := by
  unfold bsdNorm
  rw [bsd_resolveMultifurcations hu₁ hu₂]
  congr 1
  unfold bsdDenom
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [leafDist_resolveMultifurcations hu₁, leafDist_resolveMultifurcations hu₂]

end Papers.arxiv_2604_23984
