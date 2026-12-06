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
public import Papers.arxiv_2604_23984.Consensus
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branch Length Scaling, Subtree Insertion, Counterexample, and Theorems 3–4

Formalizes branch-length scaling, the quadratic insertion objective (Section 3, Equations 6–10,
`submission.tex:245-303`), the Case-1 counterexample on literal half-open `x ∈ [0, 1)`, the sharp
closed-interval `[0, 1]` repair and deterministic subtree insertion, Theorem 3 (`th:correctness`,
`submission.tex:381-408`), Theorem 4 (`th:unique`, `submission.tex:410-417`), and a non-degenerate
joint-hypothesis witness, on standard Lean axioms.

## Main definitions

* `Papers.arxiv_2604_23984.contributingTrees`, `commonLeavesFor`, `meanSourceDist`,
  `branchAdjRate`, `scaleTree`, `leafAdjRate`, `meanSourceAttDist`, `targetDist`, `edgeSign`,
  `insertionObj`, `halfOpenCounterexample`, `edgeMinimizer`, `optInsertionPoint`,
  `insertOnOriginalEdges`, `completeTree`, `completeTreeSet`.

## Main results

* `Papers.arxiv_2604_23984.branchAdjRate_pos`, `leafAdjRate_pos`,
  `counterexample_half_open_no_minimizer`, `edgeMinimizer_le`, `optInsertionPoint_spec`,
  `theorem_correctness`, `completeTree_perm_invariant`, `theorem_order_invariance`,
  `overlappingTreeSet_witness`.
-/

public section

namespace Papers.arxiv_2604_23984

section LocalEq
open PhyloTree
variable {α : Type*}
private abbrev Cs (α : Type*) := List (ℝ × PhyloTree α)
private theorem leaves_eq [DecidableEq α] (T : PhyloTree α) : T.leaves = T.leafList.toFinset := rfl
private theorem leafList_leaf (a : α) : (leaf a).leafList = [a] := rfl
private theorem leafList_node (cs : Cs α) : (node cs).leafList = leafListAux cs := rfl
private theorem leafListAux_nil : leafListAux ([] : Cs α) = [] := rfl
private theorem leafListAux_cons (p : ℝ × PhyloTree α) (r) :
    leafListAux (p :: r) = p.2.leafList ++ leafListAux r := rfl
private theorem leaves_leaf [DecidableEq α] (a : α) : (leaf a).leaves = {a} := by
  rw [leaves_eq, leafList_leaf]; simp
private theorem uniqueLeaves_eq (T : PhyloTree α) : T.UniqueLeaves = T.leafList.Nodup := rfl
private theorem restrict_eq [DecidableEq α] (T : PhyloTree α) (A) :
    T.restrict A = (T.restrictAux A).map Prod.snd := rfl
private theorem restrictAux_leaf [DecidableEq α] (A) (a : α) :
    (leaf a).restrictAux A = if a ∈ A then some (0, .leaf a) else none := rfl
private theorem restrictAux_node [DecidableEq α] (A) (cs : Cs α) :
    (node cs).restrictAux A = let kept := restrictList A cs
      match kept with | [] => none | [(w, t)] => some (w, t) | _ => some (0, .node kept) := rfl
private theorem restrictList_nil [DecidableEq α] (A : Finset α) : restrictList A ([] : Cs α) = [] :=
  rfl
private theorem restrictList_cons [DecidableEq α] (A) (p : ℝ × PhyloTree α) (r) :
    restrictList A (p :: r) = match p.2.restrictAux A with
      | none => restrictList A r | some (e, t') => (p.1 + e, t') :: restrictList A r := rfl
private theorem leafPos_leaf [DecidableEq α] (a b : α) :
    (leaf b).leafPos a = if b = a then some [] else none := rfl
private theorem leafPos_node [DecidableEq α] (a : α) (cs : Cs α) :
    (node cs).leafPos a = leafPosAux a 0 cs := rfl
private theorem leafPosAux_cons [DecidableEq α] (a : α) (idx p r) :
    leafPosAux a idx (p :: r) = match p.2.leafPos a with
      | some q => some (idx :: q) | none => leafPosAux a (idx + 1) r := rfl
private theorem rootDistPos_nil (T : PhyloTree α) : T.rootDistPos [] = 0 := rfl
private theorem rootDistPos_node_cons (cs : Cs α) (k r) : (node cs).rootDistPos (k :: r) =
    match cs[k]? with | none => 0 | some (w, c) => w + c.rootDistPos r := rfl
private theorem commonPrefix_nil_l (q) : commonPrefix [] q = [] := rfl
private theorem commonPrefix_nil_r (p) : commonPrefix p [] = [] := by cases p <;> rfl
private theorem commonPrefix_cons (x y p q) :
    commonPrefix (x :: p) (y :: q) = if x = y then x :: commonPrefix p q else [] := rfl
private theorem distPos_eq (T : PhyloTree α) (p q) :
    T.distPos p q = T.rootDistPos p + T.rootDistPos q - 2 * T.rootDistPos (commonPrefix p q) := rfl
private theorem leafDist_eq [DecidableEq α] (T : PhyloTree α) (a b : α) :
    T.leafDist a b = match T.leafPos a, T.leafPos b with
      | some p, some q => T.distPos p q | _, _ => 0 := rfl
private theorem edgeLen_node_sing (cs : Cs α) (k) :
    (node cs).edgeLen [k] = match cs[k]? with | none => 0 | some (w, _) => w := rfl
private theorem edgeLen_node_cons₂ (cs : Cs α) (k j r) : (node cs).edgeLen (k :: j :: r) =
    match cs[k]? with | none => 0 | some (_, c) => c.edgeLen (j :: r) := rfl
private theorem dfsPositions_leaf (a : α) : (leaf a).dfsPositions = [[]] := rfl
private theorem dfsPositions_node (cs : Cs α) :
    (node cs).dfsPositions = [] :: dfsPositionsAux 0 cs := rfl
private theorem dfsPositionsAux_nil (idx) : dfsPositionsAux idx ([] : Cs α) = [] := rfl
private theorem dfsPositionsAux_cons (idx) (p : ℝ × PhyloTree α) (r) :
    dfsPositionsAux idx (p :: r) =
      p.2.dfsPositions.map (idx :: ·) ++ dfsPositionsAux (idx + 1) r := rfl
private theorem dfsEdges_leaf (a : α) : (leaf a).dfsEdges = [] := rfl
private theorem dfsEdges_node (cs : Cs α) : (node cs).dfsEdges = dfsPositionsAux 0 cs := rfl
private theorem subtreeAt_node_cons (cs : Cs α) (k r) : (node cs).subtreeAt (k :: r) =
    match cs[k]? with | none => none | some (_, c) => c.subtreeAt r := rfl
private theorem clades_leaf [DecidableEq α] (a : α) : (leaf a).clades = {{a}} := rfl
private theorem clades_node [DecidableEq α] (cs : Cs α) :
    (node cs).clades = insert (node cs).leaves (cladesAux cs) := rfl
private theorem cladesAux_cons [DecidableEq α] (p : ℝ × PhyloTree α) (r) :
    cladesAux (p :: r) = p.2.clades ∪ cladesAux r := rfl
private theorem findCladePos_leaf [DecidableEq α] (a : α) (A) :
    (leaf a).findCladePos A = if ({a} : Finset α) = A then some [] else none := rfl
private theorem findCladePos_node [DecidableEq α] (cs : Cs α) (A) : (node cs).findCladePos A =
    if (node cs).leaves = A then some [] else findCladePosAux cs A 0 := rfl
private theorem findCladePosAux_cons [DecidableEq α] (p : ℝ × PhyloTree α) (r A idx) :
    findCladePosAux (p :: r) A idx = match p.2.findCladePos A with
      | some q => some (idx :: q) | none => findCladePosAux r A (idx + 1) := rfl
private theorem attPos_eq (p : TreePos) : attPos p = p.dropLast := rfl
end LocalEq

/-! ### Part 1: Branch Length Scaling & Quadratic Insertion Objective (Equations 6–10) -/

section ScalingAndObjective

variable {α : Type*}

private theorem sizeOf_snd_lt_node {cs : List (ℝ × PhyloTree α)} {p : ℝ × PhyloTree α}
    (hp : p ∈ cs) : sizeOf p.2 < sizeOf (PhyloTree.node cs) := by
  have h1 := List.sizeOf_lt_of_mem hp; rcases p with ⟨_, _⟩
  simp only [Prod.mk.sizeOf_spec, PhyloTree.node.sizeOf_spec] at h1 ⊢; omega

private theorem list_sum_nonneg {β : Type*} :
    ∀ {l : List β} {f : β → ℝ}, (∀ x ∈ l, 0 ≤ f x) → 0 ≤ (l.map f).sum
  | [], _, _ => le_rfl
  | a :: rest, _, hf => by
    simp only [List.map_cons, List.sum_cons]
    linarith [hf a List.mem_cons_self,
      list_sum_nonneg (l := rest) fun x hx => hf x (List.mem_cons_of_mem a hx)]

private theorem list_sum_pos_of_nonneg_exists {β : Type*} :
    ∀ {l : List β} {f : β → ℝ}, (∀ x ∈ l, 0 ≤ f x) → (∃ x ∈ l, 0 < f x) → 0 < (l.map f).sum
  | [], _, _, ⟨_, h, _⟩ => nomatch h
  | a :: _, _, hnn, ⟨x, hx, hpos⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith [list_sum_nonneg fun y hy => hnn y (List.mem_cons_of_mem x hy)]
    · linarith [hnn a List.mem_cons_self, list_sum_pos_of_nonneg_exists
        (fun y hy => hnn y (List.mem_cons_of_mem a hy)) ⟨x, hx', hpos⟩]

/-- Contributing source trees `𝒯^{S*}` containing clade `A` (`submission.tex:249`). -/
@[expose] def contributingTrees [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : List (PhyloTree α) :=
  (contributingIndices 𝒯 i A).map fun j => 𝒯.trees[j]

/-- Common leaves `CL(T_i, 𝒯^{S*})` (`submission.tex:251`). -/
@[expose] def commonLeavesFor [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : Finset α :=
  commonLeavesWith (𝒯.target i) (contributingTrees 𝒯 i A)

/-- At least two common leaves exist in `commonLeavesFor 𝒯 i A`. -/
theorem two_le_card_commonLeavesFor [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) :
    2 ≤ (commonLeavesFor 𝒯 i A).card :=
  𝒯.two_le_card_commonLeavesWith i fun _ hS => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hS; exact List.getElem_mem j.isLt

/-- Mean pairwise leaf distance `d̄^(𝒯^{S*})(a, b)` (`submission.tex:257`). -/
@[expose] noncomputable def meanSourceDist [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) (a b : α) : ℝ :=
  ((contributingIndices 𝒯 i A).map fun j => (𝒯.trees[j]).leafDist a b).sum /
    ((contributingIndices 𝒯 i A).length : ℝ)

/-- `meanSourceDist` is always nonnegative. -/
theorem meanSourceDist_nonneg [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) (a b : α) :
    0 ≤ meanSourceDist 𝒯 i A a b :=
  div_nonneg (list_sum_nonneg fun j _ => PhyloTree.leafDist_nonneg
    (𝒯.all_pos _ (List.getElem_mem j.isLt)).hasNonnegBranches a b) (Nat.cast_nonneg _)

/-- `meanSourceDist` between distinct common leaves is strictly positive when contributing trees
exist. -/
theorem meanSourceDist_pos_of_ne [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A : Finset α}
    (hne : contributingIndices 𝒯 i A ≠ [])
    {a b : α} (ha : a ∈ commonLeavesFor 𝒯 i A) (hb : b ∈ commonLeavesFor 𝒯 i A) (hab : a ≠ b) :
    0 < meanSourceDist 𝒯 i A a b := by
  unfold meanSourceDist; obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ hne
  exact div_pos (list_sum_pos_of_nonneg_exists
    (fun j _ => PhyloTree.leafDist_nonneg
      (𝒯.all_pos _ (List.getElem_mem j.isLt)).hasNonnegBranches a b)
    ⟨j₀, hj₀, PhyloTree.leafDist_pos_of_ne (𝒯.all_pos _ (List.getElem_mem j₀.isLt))
      ((mem_commonLeavesWith_iff.mp ha).2 _ (List.mem_map.mpr ⟨j₀, hj₀, rfl⟩))
      ((mem_commonLeavesWith_iff.mp hb).2 _ (List.mem_map.mpr ⟨j₀, hj₀, rfl⟩)) hab⟩)
    (Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hne))

/-- Branch adjustment rate `τ(T_i, 𝒯^{S*})` (Equation 6, `submission.tex:254`). -/
@[expose] noncomputable def branchAdjRate [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : ℝ :=
  let CL := commonLeavesFor 𝒯 i A
  (∑ a ∈ CL, ∑ b ∈ CL.erase a, (𝒯.target i).leafDist a b) /
    (∑ a ∈ CL, ∑ b ∈ CL.erase a, meanSourceDist 𝒯 i A a b)

/-- `branchAdjRate` is strictly positive whenever contributing trees exist. -/
theorem branchAdjRate_pos [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A : Finset α}
    (hne : contributingIndices 𝒯 i A ≠ []) : 0 < branchAdjRate 𝒯 i A := by
  unfold branchAdjRate; set CL := commonLeavesFor 𝒯 i A
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp
    (lt_of_lt_of_le (by norm_num) (two_le_card_commonLeavesFor 𝒯 i A))
  have hb₀_er : b₀ ∈ CL.erase a₀ := Finset.mem_erase.mpr ⟨hab₀.symm, hb₀⟩
  have hpi := 𝒯.all_pos _ (List.getElem_mem i.isLt)
  exact div_pos
    (Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ =>
      PhyloTree.leafDist_nonneg hpi.hasNonnegBranches a b)
      ⟨a₀, ha₀, Finset.sum_pos' (fun b _ => PhyloTree.leafDist_nonneg hpi.hasNonnegBranches a₀ b)
        ⟨b₀, hb₀_er, PhyloTree.leafDist_pos_of_ne hpi (mem_commonLeavesWith_iff.mp ha₀).1
          (mem_commonLeavesWith_iff.mp hb₀).1 hab₀⟩⟩)
    (Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => meanSourceDist_nonneg 𝒯 i A a b)
      ⟨a₀, ha₀, Finset.sum_pos' (fun b _ => meanSourceDist_nonneg 𝒯 i A a₀ b)
        ⟨b₀, hb₀_er, meanSourceDist_pos_of_ne hne ha₀ hb₀ hab₀⟩⟩)

mutual
/-- Scale every branch length in a phylogenetic tree by `c` (Equation 7, `submission.tex:261`). -/
@[expose] def scaleTree (c : ℝ) : PhyloTree α → PhyloTree α
  | .leaf a => .leaf a
  | .node cs => .node (scaleTreeAux c cs)

/-- Helper scaling a list of weighted child subtrees by `c`. -/
@[expose] def scaleTreeAux (c : ℝ) : List (ℝ × PhyloTree α) → List (ℝ × PhyloTree α)
  | [] => []
  | (w, t) :: rest => (c * w, scaleTree c t) :: scaleTreeAux c rest
end

private theorem scaleTreeAux_length (c : ℝ) :
    ∀ cs : List (ℝ × PhyloTree α), (scaleTreeAux c cs).length = cs.length
  | [] => rfl | _ :: rest => by simp [scaleTreeAux, scaleTreeAux_length c rest]

private theorem mem_scaleTreeAux_iff {c : ℝ} {q : ℝ × PhyloTree α} :
    ∀ {cs : List (ℝ × PhyloTree α)},
      q ∈ scaleTreeAux c cs ↔ ∃ p ∈ cs, q = (c * p.1, scaleTree c p.2)
  | [] => by simp [scaleTreeAux] | _ :: _ => by simp [scaleTreeAux, mem_scaleTreeAux_iff]

mutual
/-- Scaling branch lengths does not change `leafList`. -/
theorem scaleTree_leafList (c : ℝ) : ∀ T : PhyloTree α, (scaleTree c T).leafList = T.leafList
  | .leaf _ => rfl | .node cs => scaleTreeAux_leafList c cs

private theorem scaleTreeAux_leafList (c : ℝ) :
    ∀ cs : List (ℝ × PhyloTree α),
      PhyloTree.leafListAux (scaleTreeAux c cs) = PhyloTree.leafListAux cs
  | [] => rfl
  | (_, t) :: rest => by
    rw [scaleTreeAux, leafListAux_cons, leafListAux_cons, scaleTree_leafList c t,
      scaleTreeAux_leafList c rest]
end

/-- Scaling preserves `leaves`. -/
theorem scaleTree_leaves [DecidableEq α] (c : ℝ) (T : PhyloTree α) :
    (scaleTree c T).leaves = T.leaves := by rw [leaves_eq, leaves_eq, scaleTree_leafList]

/-- Scaling preserves `UniqueLeaves`. -/
theorem scaleTree_uniqueLeaves (c : ℝ) {T : PhyloTree α} (h : T.UniqueLeaves) :
    (scaleTree c T).UniqueLeaves := by rwa [uniqueLeaves_eq, scaleTree_leafList]

/-- Scaling preserves `IsProper`. -/
theorem scaleTree_isProper (c : ℝ) {T : PhyloTree α} (h : T.IsProper) :
    (scaleTree c T).IsProper := by
  match T with
  | .leaf a => exact PhyloTree.isProper_leaf a
  | .node cs =>
    rw [scaleTree, PhyloTree.isProper_node_iff]; rw [PhyloTree.isProper_node_iff] at h
    refine ⟨by rw [scaleTreeAux_length]; exact h.1, fun q hq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_scaleTreeAux_iff.mp hq; exact scaleTree_isProper c (h.2 p hp)
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hp

/-- Scaling by a strictly positive factor preserves `HasPosBranches`. -/
theorem scaleTree_hasPosBranches {c : ℝ} (hc : 0 < c) {T : PhyloTree α} (h : T.HasPosBranches) :
    (scaleTree c T).HasPosBranches := by
  match T with
  | .leaf a => exact PhyloTree.hasPosBranches_leaf a
  | .node cs =>
    rw [scaleTree, PhyloTree.hasPosBranches_node_iff]; rw [PhyloTree.hasPosBranches_node_iff] at h
    intro q hq; obtain ⟨p, hp, rfl⟩ := mem_scaleTreeAux_iff.mp hq
    exact ⟨mul_pos hc (h p hp).1, scaleTree_hasPosBranches hc (h p hp).2⟩
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hp

/-- Leaf-based adjustment rate `τ^(l_c)(T_i, 𝒯^{S*})` (Equation 8, `submission.tex:269`). -/
@[expose] noncomputable def leafAdjRate [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) (lc : α) : ℝ :=
  let CL := commonLeavesFor 𝒯 i A
  (∑ la ∈ CL.erase lc, (𝒯.target i).leafDist lc la) /
    (∑ la ∈ CL.erase lc, meanSourceDist 𝒯 i A lc la)

/-- `leafAdjRate` is strictly positive for every common leaf `lc` when contributing trees exist. -/
theorem leafAdjRate_pos [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i : Fin 𝒯.trees.length} {A : Finset α}
    (hne : contributingIndices 𝒯 i A ≠ []) {lc : α} (hlc : lc ∈ commonLeavesFor 𝒯 i A) :
    0 < leafAdjRate 𝒯 i A lc := by
  unfold leafAdjRate; set CL := commonLeavesFor 𝒯 i A
  have hcard : 1 < CL.card := lt_of_lt_of_le (by norm_num) (two_le_card_commonLeavesFor 𝒯 i A)
  obtain ⟨la₀, hla₀⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hlc]; omega)
  obtain ⟨hne_la, hla_m⟩ := Finset.mem_erase.mp hla₀
  have hpi := 𝒯.all_pos _ (List.getElem_mem i.isLt)
  exact div_pos
    (Finset.sum_pos' (fun la _ => PhyloTree.leafDist_nonneg hpi.hasNonnegBranches lc la)
      ⟨la₀, hla₀, PhyloTree.leafDist_pos_of_ne hpi (mem_commonLeavesWith_iff.mp hlc).1
        (mem_commonLeavesWith_iff.mp hla_m).1 hne_la.symm⟩)
    (Finset.sum_pos' (fun la _ => meanSourceDist_nonneg 𝒯 i A lc la)
      ⟨la₀, hla₀, meanSourceDist_pos_of_ne hne hlc hla_m hne_la.symm⟩)

/-- Distance `d^(T)(l_c, att(S))` from leaf `l_c` to attachment node `att(S)` of clade `A`. -/
@[expose] def leafAttDistIn [DecidableEq α] (T : PhyloTree α) (A : Finset α) (lc : α) : ℝ :=
  match T.leafPos lc, T.findCladePos A with | some p, some q => T.distPos p (attPos q) | _, _ => 0

/-- Mean distance `d̄^(𝒯^{S*})(l_c, att(S*))` (`submission.tex:281`). -/
@[expose] noncomputable def meanSourceAttDist [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) (lc : α) : ℝ :=
  ((contributingIndices 𝒯 i A).map fun j => leafAttDistIn (𝒯.trees[j]) A lc).sum /
    ((contributingIndices 𝒯 i A).length : ℝ)

/-- Target distance `d^(𝒯^{S*})(l_c, S*)` (Equation 9, `submission.tex:277`). -/
@[expose] noncomputable def targetDist [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) (lc : α) : ℝ :=
  meanSourceAttDist 𝒯 i A lc * leafAdjRate 𝒯 i A lc

/-- Sign `ε_{c, e}` (`-1` if `lc` lies inside the subtree rooted at `e`, `+1` otherwise). -/
@[expose] def edgeSign [DecidableEq α] (T : PhyloTree α) (e : TreePos) (lc : α) : ℝ :=
  match T.leafPos lc with | some p => if e.isPrefixOf p then -1 else 1 | none => 1

/-- `(edgeSign T e lc) ^ 2 = 1`. -/
theorem edgeSign_sq [DecidableEq α] (T : PhyloTree α) (e : TreePos) (lc : α) :
    edgeSign T e lc ^ 2 = 1 := by
  unfold edgeSign
  cases T.leafPos lc with | none => norm_num | some _ => dsimp only; split_ifs <;> norm_num

/-- Quadratic insertion objective function `f_e(x)` (Equation 10, `submission.tex:289`). -/
@[expose] noncomputable def insertionObj [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α)
    (e : TreePos) (x : ℝ) : ℝ :=
  ∑ lc ∈ commonLeavesFor 𝒯 i A,
    ((𝒯.target i).distPos ((𝒯.target i).leafPos lc |>.getD []) (attPos e) +
      edgeSign (𝒯.target i) e lc * x * (𝒯.target i).edgeLen e - targetDist 𝒯 i A lc) ^ 2

end ScalingAndObjective

/-! ### Part 2: Case 1 Counterexample for Literal Half-Open `[0, 1)` -/

section HalfOpenCounterexample

/-- Explicit 2-tree binary overlapping phylogenetic tree set refuting minimizer attainment on the
literal half-open interval `x ∈ [0, 1)` (`submission.tex:285,293-295,382`). -/
@[expose] def halfOpenCounterexample : OverlappingTreeSet ℕ where
  trees :=
    [.node [(1, .leaf 0), (1, .node [(1, .leaf 1), (1, .leaf 2)])],
     .node [(10, .node [(1, .leaf 0), (1, .leaf 3)]),
            (10, .node [(1, .leaf 1), (1, .leaf 2)])]]
  nonempty := by simp
  all_binary := fun _ hT => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;> simp only [PhyloTree.isBinary_node_iff, PhyloTree.isBinary_leaf,
      List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, and_self]
  all_unique := fun _ hT => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;> (rw [uniqueLeaves_eq]; decide)
  all_pos := fun _ hT => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;>
      (simp only [PhyloTree.hasPosBranches_node_iff, PhyloTree.hasPosBranches_leaf,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)
  commonLeaves_ge_two := by
    have hcl : commonLeaves
        [.node [(1, .leaf 0), (1, .node [(1, .leaf 1), (1, .leaf 2)])],
         .node [(10, .node [(1, .leaf 0), (1, .leaf 3)]),
                (10, .node [(1, .leaf 1), (1, .leaf 2)])]] = {0, 1, 2} := by
      ext a; rw [mem_commonLeaves_iff (by simp)]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        leaves_eq, leafList_node, leafList_leaf, leafListAux_cons, leafListAux_nil,
        List.mem_toFinset, List.mem_append, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hcl]; decide

private theorem hc_obj_vals (x : ℝ) :
    insertionObj halfOpenCounterexample ⟨0, by decide⟩ {3} [0] x =
      (19 / 22 - x) ^ 2 + 2 * (x - 19 / 8) ^ 2 ∧
    insertionObj halfOpenCounterexample ⟨0, by decide⟩ {3} [1] x =
      (19 / 22 + x) ^ 2 + 2 * (19 / 8 + x) ^ 2 ∧
    insertionObj halfOpenCounterexample ⟨0, by decide⟩ {3} [1, 0] x =
      (41 / 22 + x) ^ 2 + (27 / 8 + x) ^ 2 + (x - 27 / 8) ^ 2 ∧
    insertionObj halfOpenCounterexample ⟨0, by decide⟩ {3} [1, 1] x =
      (41 / 22 + x) ^ 2 + (x - 27 / 8) ^ 2 + (27 / 8 + x) ^ 2 := by
  let t0 : PhyloTree ℕ := .node [(1, .leaf 0), (1, .node [(1, .leaf 1), (1, .leaf 2)])]
  let t1 : PhyloTree ℕ := .node [(10, .node [(1, .leaf 0), (1, .leaf 3)]),
    (10, .node [(1, .leaf 1), (1, .leaf 2)])]
  have ht0 : halfOpenCounterexample.target ⟨0, by decide⟩ = t0 := rfl
  have ht1 : halfOpenCounterexample.trees[
      (⟨1, by decide⟩ : Fin halfOpenCounterexample.trees.length)] = t1 := rfl
  have hcontrib :
      contributingIndices halfOpenCounterexample ⟨0, by decide⟩ {3} = [⟨1, by decide⟩] := by
    have h1 : ({3} : Finset ℕ) ∈ t1.clades := by
      simp only [t1, clades_node, cladesAux_cons, clades_leaf, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, true_or, or_true]
    have hsi : halfOpenCounterexample.sourceIndices ⟨0, by decide⟩ = [⟨1, by decide⟩] := by decide
    change (halfOpenCounterexample.sourceIndices ⟨0, by decide⟩).filter
      (fun j => decide ({3} ∈ (halfOpenCounterexample.trees[j]).clades)) = [⟨1, by decide⟩]
    rw [hsi, List.filter_cons, ht1, decide_eq_true h1]; rfl
  have hcl : commonLeavesFor halfOpenCounterexample ⟨0, by decide⟩ {3} = {0, 1, 2} := by
    unfold commonLeavesFor contributingTrees; rw [hcontrib]; ext a; rw [mem_commonLeavesWith_iff]
    simp only [List.map_cons, List.map_nil, forall_eq, ht0, ht1, leaves_eq, t0, t1, leafList_node,
      leafList_leaf, leafListAux_cons, leafListAux_nil, List.mem_toFinset, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]; omega
  have hp : t0.leafPos 0 = some [0] ∧ t0.leafPos 1 = some [1, 0] ∧ t0.leafPos 2 = some [1, 1] ∧
      t1.leafPos 0 = some [0, 0] ∧ t1.leafPos 1 = some [1, 0] ∧ t1.leafPos 2 = some [1, 1] :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfc : t1.findCladePos {3} = some [0, 1] := by
    have hl : t1.leaves = {0, 1, 2, 3} ∧
        (PhyloTree.node [(1, .leaf 0), (1, .leaf 3)]).leaves = {0, 3} :=
      ⟨by rw [leaves_eq]; decide, by rw [leaves_eq]; decide⟩
    have hne : ({0, 1, 2, 3} : Finset ℕ) ≠ {3} ∧ ({0, 3} : Finset ℕ) ≠ {3} ∧
        ({0} : Finset ℕ) ≠ {3} := by decide
    simp only [t1, findCladePos_node, findCladePosAux_cons, findCladePos_leaf, hl.1, hl.2,
      hne.1, hne.2.1, hne.2.2, ↓reduceIte]
  have htd : targetDist halfOpenCounterexample ⟨0, by decide⟩ {3} 0 = 3 / 22 ∧
      targetDist halfOpenCounterexample ⟨0, by decide⟩ {3} 1 = 35 / 8 ∧
      targetDist halfOpenCounterexample ⟨0, by decide⟩ {3} 2 = 35 / 8 := by
    have he : ({0, 1, 2} : Finset ℕ).erase 0 = {1, 2} ∧ ({0, 1, 2} : Finset ℕ).erase 1 = {0, 2} ∧
        ({0, 1, 2} : Finset ℕ).erase 2 = {0, 1} := by decide
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [targetDist, meanSourceAttDist, leafAdjRate, meanSourceDist, hcontrib, hcl,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
        List.length_nil]
       first | simp only [he.1, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
             | simp only [he.2.1, Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)]
             | simp only [he.2.2, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
       simp only [ht0, ht1, leafAttDistIn, leafDist_eq, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
         hp.2.2.2.2.1, hp.2.2.2.2.2, hfc, attPos_eq, List.dropLast, distPos_eq]
       norm_num [t0, t1, commonPrefix_cons, commonPrefix_nil_l, commonPrefix_nil_r,
         rootDistPos_node_cons, rootDistPos_nil, List.getElem?_cons_zero, List.getElem?_cons_succ])
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold insertionObj
     rw [hcl, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
       Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), htd.1, htd.2.1, htd.2.2]
     simp only [ht0, edgeSign, hp.1, hp.2.1, hp.2.2.1, attPos_eq, List.dropLast, Option.getD,
       List.isPrefixOf, distPos_eq]
     norm_num [t0, commonPrefix_cons, commonPrefix_nil_l, commonPrefix_nil_r,
       rootDistPos_node_cons, rootDistPos_nil, edgeLen_node_sing, edgeLen_node_cons₂,
       List.getElem?_cons_zero, List.getElem?_cons_succ]; ring)

/-- **Case 1 Counterexample** (`submission.tex:285,293-295,382`): on `halfOpenCounterexample`, the
quadratic insertion objective has no global minimizer over `e ∈ E(T₁)` and half-open `x ∈ [0, 1)`,
because the infimum is uniquely approached at the pendant leaf endpoint `e = [0]`, `x → 1⁻`. -/
theorem counterexample_half_open_no_minimizer :
    ¬ ∃ e ∈ (halfOpenCounterexample.target ⟨0, by decide⟩).dfsEdges,
      ∃ x ∈ Set.Ico (0 : ℝ) 1,
        ∀ e' ∈ (halfOpenCounterexample.target ⟨0, by decide⟩).dfsEdges,
          ∀ x' ∈ Set.Ico (0 : ℝ) 1,
            insertionObj halfOpenCounterexample ⟨0, by decide⟩ {3} e x ≤
              insertionObj halfOpenCounterexample ⟨0, by decide⟩ {3} e' x' := by
  rintro ⟨e, he, x, ⟨hx0, hx1⟩, hmin⟩
  have he0 : [0] ∈ (halfOpenCounterexample.target ⟨0, by decide⟩).dfsEdges := List.mem_cons_self
  change e ∈ [[0], [1], [1, 0], [1, 1]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · have h := hmin [0] he0 ((x + 1) / 2) ⟨by linarith, by linarith⟩
    rw [(hc_obj_vals x).1, (hc_obj_vals ((x + 1) / 2)).1] at h; nlinarith
  all_goals
    have h := hmin [0] he0 (99 / 100) ⟨by norm_num, by norm_num⟩
    rw [(hc_obj_vals (99 / 100)).1] at h
    first | rw [(hc_obj_vals x).2.1] at h | rw [(hc_obj_vals x).2.2.1] at h
          | rw [(hc_obj_vals x).2.2.2] at h
    nlinarith

end HalfOpenCounterexample

/-! ### Part 3: Closed-Interval `[0, 1]` Minimizer & Optimal Insertion Point -/

section ClosedIntervalMinimizer

variable {α : Type*}

private theorem dfsPositions_eq_nil_cons (T : PhyloTree α) : T.dfsPositions = [] :: T.dfsEdges := by
  cases T <;> rfl

mutual
private theorem mem_dfsPositions_subtreeAt :
    ∀ (T : PhyloTree α) {p : TreePos}, p ∈ T.dfsPositions → ∃ S, T.subtreeAt p = some S
  | .leaf a, _, hp => by
    rw [dfsPositions_leaf, List.mem_singleton] at hp; subst hp; exact ⟨.leaf a, rfl⟩
  | .node cs, _, hp => by
    rw [dfsPositions_node, List.mem_cons] at hp; rcases hp with rfl | hp'
    · exact ⟨.node cs, rfl⟩
    · obtain ⟨_, _, rfl, _, _, hget, S, hsub⟩ := mem_dfsPositionsAux_subtreeAt 0 cs hp'
      exact ⟨S, by rw [subtreeAt_node_cons, Nat.zero_add, hget]; exact hsub⟩

private theorem mem_dfsPositionsAux_subtreeAt (idx : ℕ) :
    ∀ (cs : List (ℝ × PhyloTree α)) {p : TreePos}, p ∈ PhyloTree.dfsPositionsAux idx cs →
      ∃ k rest, p = (idx + k) :: rest ∧
        ∃ w child, cs[k]? = some (w, child) ∧ ∃ S, child.subtreeAt rest = some S
  | [], _, hp => by rw [dfsPositionsAux_nil] at hp; exact nomatch hp
  | (w, t) :: rest, _, hp => by
    rw [dfsPositionsAux_cons, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | hp'
    · obtain ⟨S, hsub⟩ := mem_dfsPositions_subtreeAt t hq; exact ⟨0, q, by simp, w, t, rfl, S, hsub⟩
    · obtain ⟨k, r, rfl, w', c', hget, S, hsub⟩ := mem_dfsPositionsAux_subtreeAt (idx + 1) rest hp'
      exact ⟨k + 1, r, by congr 1; omega, w', c', by simpa using hget, S, hsub⟩
end

private theorem mem_dfsPositionsAux_head_ge {idx : ℕ} {cs : List (ℝ × PhyloTree α)} {p : TreePos}
    (hp : p ∈ PhyloTree.dfsPositionsAux idx cs) : ∃ j rest, p = j :: rest ∧ idx ≤ j := by
  obtain ⟨k, rest, rfl, _⟩ := mem_dfsPositionsAux_subtreeAt idx cs hp; exact ⟨_, _, rfl, by omega⟩

/-- Every position in `T.dfsEdges` is non-root and corresponds to a valid subtree of `T`. -/
theorem mem_dfsEdges_valid {T : PhyloTree α} {e : TreePos} (he : e ∈ T.dfsEdges) :
    e ≠ [] ∧ ∃ S, T.subtreeAt e = some S := by
  refine ⟨?_, mem_dfsPositions_subtreeAt T
    (by rw [dfsPositions_eq_nil_cons]; exact List.mem_cons_of_mem _ he)⟩
  cases T with
  | leaf _ => rw [dfsEdges_leaf] at he; exact nomatch he
  | node cs => obtain ⟨j, rest, rfl, _⟩ := mem_dfsPositionsAux_head_ge (cs := cs) he; simp

/-- Every target tree in an `OverlappingTreeSet` has at least one edge. -/
theorem target_dfsEdges_nonempty [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) : (𝒯.target i).dfsEdges ≠ [] := by
  have hm := List.getElem_mem i.isLt
  have hcard : 2 ≤ (𝒯.target i).leaves.card := le_trans 𝒯.commonLeaves_ge_two
    (Finset.card_le_card fun _ ha => (mem_commonLeaves_iff 𝒯.nonempty).mp ha _ hm)
  have hlen : (𝒯.target i).dfsEdges.length = 2 * (𝒯.target i).leaves.card - 2 := by
    rw [PhyloTree.dfsEdges_length]; exact (𝒯.all_binary _ hm).edgeCount_eq (𝒯.all_unique _ hm)
  exact List.length_pos_iff_ne_nil.mp (by omega)

/-- Closed-form closed-interval `[0, 1]` minimizer `x_e*` of `insertionObj 𝒯 i A e`. -/
@[expose] noncomputable def edgeMinimizer [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) (e : TreePos) : ℝ :=
  let CL := commonLeavesFor 𝒯 i A; let len := (𝒯.target i).edgeLen e
  let aCoef : ℝ := (CL.card : ℝ) * len ^ 2
  let bCoef : ℝ := ∑ lc ∈ CL, ((𝒯.target i).distPos ((𝒯.target i).leafPos lc |>.getD [])
    (attPos e) - targetDist 𝒯 i A lc) * (edgeSign (𝒯.target i) e lc * len)
  max 0 (min 1 (-bCoef / aCoef))

/-- `edgeMinimizer` always lies in `[0, 1]`. -/
theorem edgeMinimizer_mem_Icc [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) (e : TreePos) :
    edgeMinimizer 𝒯 i A e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `edgeMinimizer 𝒯 i A e` minimizes `insertionObj 𝒯 i A e` over `[0, 1]` for every valid edge. -/
theorem edgeMinimizer_le [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α)
    {e : TreePos} (he : e ∈ (𝒯.target i).dfsEdges) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    insertionObj 𝒯 i A e (edgeMinimizer 𝒯 i A e) ≤ insertionObj 𝒯 i A e x := by
  obtain ⟨hne, _, hsub⟩ := mem_dfsEdges_valid he
  have hlen := PhyloTree.edgeLen_pos_of_subtreeAt (𝒯.all_pos _ (List.getElem_mem i.isLt)) hsub hne
  set CL := commonLeavesFor 𝒯 i A; set len := (𝒯.target i).edgeLen e
  let d : α → ℝ := fun lc =>
    (𝒯.target i).distPos ((𝒯.target i).leafPos lc |>.getD []) (attPos e) - targetDist 𝒯 i A lc
  set a : ℝ := (CL.card : ℝ) * len ^ 2
  set b : ℝ := ∑ lc ∈ CL, d lc * (edgeSign (𝒯.target i) e lc * len)
  set c : ℝ := ∑ lc ∈ CL, d lc ^ 2
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega)
    (two_le_card_commonLeavesFor 𝒯 i A))) (sq_pos_of_pos hlen)
  have hexpand : ∀ t : ℝ, insertionObj 𝒯 i A e t = a * t ^ 2 + 2 * b * t + c := fun t => by
    unfold insertionObj
    have ht : ∀ lc ∈ CL, ((𝒯.target i).distPos ((𝒯.target i).leafPos lc |>.getD []) (attPos e) +
        edgeSign (𝒯.target i) e lc * t * len - targetDist 𝒯 i A lc) ^ 2 =
        len ^ 2 * t ^ 2 + 2 * (d lc * (edgeSign (𝒯.target i) e lc * len)) * t + d lc ^ 2 := by
      intro lc _; have h1 : ((𝒯.target i).distPos ((𝒯.target i).leafPos lc |>.getD []) (attPos e) +
          edgeSign (𝒯.target i) e lc * t * len - targetDist 𝒯 i A lc) ^ 2 =
          edgeSign (𝒯.target i) e lc ^ 2 * (len ^ 2 * t ^ 2) +
          2 * (d lc * (edgeSign (𝒯.target i) e lc * len)) * t + d lc ^ 2 := by dsimp only [d]; ring
      rw [h1, edgeSign_sq]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [a, b, c]; ring
  set u : ℝ := -b / a; set s : ℝ := max 0 (min 1 u)
  change insertionObj 𝒯 i A e s ≤ insertionObj 𝒯 i A e x
  rw [hexpand s, hexpand x, show b = -a * u by
    dsimp only [u]; rw [neg_mul, mul_div_cancel₀ _ (ne_of_gt ha), neg_neg]]
  have hsq : (s - u) ^ 2 ≤ (x - u) ^ 2 := by
    rcases hx with ⟨hx0, hx1⟩; dsimp only [s]
    by_cases h0 : u < 0
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
    · push Not at h0; by_cases h1 : u ≤ 1
      · rw [min_eq_right h1, max_eq_right h0]; nlinarith
      · push Not at h1; rw [min_eq_left (le_of_lt h1), max_eq_right (by norm_num)]; nlinarith
  nlinarith

private noncomputable def candidateBetter [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) (e₁ e₂ : TreePos) : Prop :=
  let x₁ := edgeMinimizer 𝒯 i A e₁; let x₂ := edgeMinimizer 𝒯 i A e₂
  let f₁ := insertionObj 𝒯 i A e₁ x₁; let f₂ := insertionObj 𝒯 i A e₂ x₂
  f₁ < f₂ ∨ (f₁ = f₂ ∧ (𝒯.target i).rootDistPos (attPos e₁) + x₁ * (𝒯.target i).edgeLen e₁ <
    (𝒯.target i).rootDistPos (attPos e₂) + x₂ * (𝒯.target i).edgeLen e₂)

private noncomputable def pickBestEdge [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) :
    TreePos → List TreePos → TreePos
  | best, [] => best
  | best, e :: rest =>
    let _ : Decidable (candidateBetter 𝒯 i A e best) := Classical.propDecidable _
    if candidateBetter 𝒯 i A e best then pickBestEdge 𝒯 i A e rest
    else pickBestEdge 𝒯 i A best rest

private theorem pickBestEdge_spec [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) :
    ∀ (best : TreePos) (rest : List TreePos), pickBestEdge 𝒯 i A best rest ∈ best :: rest ∧
      ∀ e ∈ best :: rest,
        insertionObj 𝒯 i A (pickBestEdge 𝒯 i A best rest)
          (edgeMinimizer 𝒯 i A (pickBestEdge 𝒯 i A best rest)) ≤
        insertionObj 𝒯 i A e (edgeMinimizer 𝒯 i A e)
  | best, [] => ⟨List.mem_cons_self, fun _ he => by rw [List.mem_singleton.mp he]; exact le_rfl⟩
  | best, e :: rest => by
    unfold pickBestEdge; split_ifs with h
    · have ih := pickBestEdge_spec 𝒯 i A e rest
      refine ⟨List.mem_cons_of_mem best ih.1, fun e' he' => ?_⟩
      rcases List.mem_cons.mp he' with heq | he''
      · rw [heq]; exact le_trans (ih.2 e List.mem_cons_self)
          (h.elim le_of_lt fun h' => le_of_eq h'.1)
      · exact ih.2 e' he''
    · have ih := pickBestEdge_spec 𝒯 i A best rest
      have hle : insertionObj 𝒯 i A best (edgeMinimizer 𝒯 i A best) ≤
          insertionObj 𝒯 i A e (edgeMinimizer 𝒯 i A e) := by
        dsimp only [candidateBetter] at h; push Not at h; exact h.1
      refine ⟨(List.mem_cons.mp ih.1).elim (fun h => by rw [h]; exact List.mem_cons_self)
        (fun h => List.mem_cons_of_mem best (List.mem_cons_of_mem e h)), fun e' he' => ?_⟩
      rcases List.mem_cons.mp he' with heq | he''
      · rw [heq]; exact ih.2 best List.mem_cons_self
      · rcases List.mem_cons.mp he'' with heq | he'''
        · rw [heq]; exact le_trans (ih.2 best List.mem_cons_self) hle
        · exact ih.2 e' (List.mem_cons_of_mem best he''')

/-- Deterministic optimal closed-interval insertion point `(e*, x_e*)` for MCS `A`
(`submission.tex:295-296`, sharp `[0, 1]` repair). -/
noncomputable def optInsertionPoint [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : TreePos × ℝ :=
  match (𝒯.target i).dfsEdges with
  | [] => ([], 0)
  | e₀ :: rest => let eStar := pickBestEdge 𝒯 i A e₀ rest; (eStar, edgeMinimizer 𝒯 i A eStar)

/-- `optInsertionPoint` globally minimizes `insertionObj 𝒯 i A` over `E(T_i) × [0, 1]`. -/
theorem optInsertionPoint_spec [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) :
    (optInsertionPoint 𝒯 i A).1 ∈ (𝒯.target i).dfsEdges ∧
    (optInsertionPoint 𝒯 i A).2 ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ e ∈ (𝒯.target i).dfsEdges, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      insertionObj 𝒯 i A (optInsertionPoint 𝒯 i A).1 (optInsertionPoint 𝒯 i A).2 ≤
        insertionObj 𝒯 i A e x := by
  have hne := target_dfsEdges_nonempty 𝒯 i; unfold optInsertionPoint
  cases h : (𝒯.target i).dfsEdges with
  | nil => exact absurd h hne
  | cons e₀ rest =>
    dsimp only; obtain ⟨hmem, hopt⟩ := pickBestEdge_spec 𝒯 i A e₀ rest
    exact ⟨hmem, edgeMinimizer_mem_Icc 𝒯 i A _, fun e he x hx =>
      le_trans (hopt e he) (edgeMinimizer_le 𝒯 i A (h ▸ he) hx)⟩

section PermInvariance

variable [DecidableEq α]
  {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}

private theorem perm_invariance_aux (hperm : 𝒯₁.trees.Perm 𝒯₂.trees)
    (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A : Finset α) :
    branchAdjRate 𝒯₁ i₁ A = branchAdjRate 𝒯₂ i₂ A ∧
    optInsertionPoint 𝒯₁ i₁ A = optInsertionPoint 𝒯₂ i₂ A := by
  have ht : 𝒯₁.target i₁ = 𝒯₂.target i₂ := htgt
  have hcp : (contributingTrees 𝒯₁ i₁ A).Perm (contributingTrees 𝒯₂ i₂ A) := by
    have heq : ∀ {𝒯 : OverlappingTreeSet α} (i : Fin 𝒯.trees.length),
        contributingTrees 𝒯 i A = (𝒯.sources i).filter (fun T => decide (A ∈ T.clades)) :=
      fun {𝒯} i => by
        change ((𝒯.sourceIndices i).filter fun j => decide (A ∈ (𝒯.trees[j]).clades)).map _ =
          ((𝒯.sourceIndices i).map fun j => 𝒯.trees[j]).filter _; rw [List.filter_map]; rfl
    rw [heq, heq]; exact (sources_perm_of_perm hperm htgt).filter _
  have hmean : ∀ f : PhyloTree α → ℝ,
      ((contributingIndices 𝒯₁ i₁ A).map fun j => f (𝒯₁.trees[j])).sum /
        ((contributingIndices 𝒯₁ i₁ A).length : ℝ) =
      ((contributingIndices 𝒯₂ i₂ A).map fun j => f (𝒯₂.trees[j])).sum /
        ((contributingIndices 𝒯₂ i₂ A).length : ℝ) := fun f => by
    rw [show ((contributingIndices 𝒯₁ i₁ A).map fun j => f (𝒯₁.trees[j])).sum =
          ((contributingIndices 𝒯₂ i₂ A).map fun j => f (𝒯₂.trees[j])).sum by
        simpa [contributingTrees, List.map_map, Function.comp_def] using (hcp.map f).sum_eq,
      show (contributingIndices 𝒯₁ i₁ A).length = (contributingIndices 𝒯₂ i₂ A).length by
        simpa [contributingTrees] using hcp.length_eq]
  have hcl : commonLeavesFor 𝒯₁ i₁ A = commonLeavesFor 𝒯₂ i₂ A := by
    ext a; simp only [commonLeavesFor, mem_commonLeavesWith_iff]
    change a ∈ (𝒯₁.trees[i₁]).leaves ∧ _ ↔ a ∈ (𝒯₂.trees[i₂]).leaves ∧ _; rw [htgt]
    exact and_congr_right fun _ =>
      ⟨fun h S hS => h S (hcp.symm.subset hS), fun h S hS => h S (hcp.subset hS)⟩
  have hms : meanSourceDist 𝒯₁ i₁ A = meanSourceDist 𝒯₂ i₂ A :=
    funext fun a => funext fun b => hmean fun T => T.leafDist a b
  have htd : targetDist 𝒯₁ i₁ A = targetDist 𝒯₂ i₂ A := funext fun lc => by
    unfold targetDist meanSourceAttDist leafAdjRate; dsimp only
    rw [hcl, ht, hms, hmean fun T => leafAttDistIn T A lc]
  have hobj : ∀ e x, insertionObj 𝒯₁ i₁ A e x = insertionObj 𝒯₂ i₂ A e x := fun e x => by
    unfold insertionObj; rw [hcl, ht, htd]
  have hemin : ∀ e, edgeMinimizer 𝒯₁ i₁ A e = edgeMinimizer 𝒯₂ i₂ A e := fun e => by
    unfold edgeMinimizer; dsimp only; rw [hcl, ht, htd]
  have hpick : ∀ best rest, pickBestEdge 𝒯₁ i₁ A best rest = pickBestEdge 𝒯₂ i₂ A best rest := by
    intro best rest; induction rest generalizing best with
    | nil => rfl
    | cons e rest ih =>
      unfold pickBestEdge
      have hcb : candidateBetter 𝒯₁ i₁ A e best ↔ candidateBetter 𝒯₂ i₂ A e best := by
        unfold candidateBetter; simp only [hemin, hobj, ht]
      by_cases h : candidateBetter 𝒯₂ i₂ A e best
      · simp only [hcb.mpr h, h, ↓reduceIte]; exact ih e
      · simp only [show ¬ candidateBetter 𝒯₁ i₁ A e best from fun hc => h (hcb.mp hc),
          h, ↓reduceIte]; exact ih best
  refine ⟨by unfold branchAdjRate; dsimp only; rw [hcl, ht, hms], ?_⟩
  unfold optInsertionPoint; rw [ht]
  cases (𝒯₂.target i₂).dfsEdges with
  | nil => rfl | cons e₀ rest => dsimp only; rw [hpick e₀ rest, hemin]

/-- `branchAdjRate` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem branchAdjRate_eq_of_perm (hperm : 𝒯₁.trees.Perm 𝒯₂.trees)
    (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A : Finset α) :
    branchAdjRate 𝒯₁ i₁ A = branchAdjRate 𝒯₂ i₂ A := (perm_invariance_aux hperm htgt A).1

/-- `optInsertionPoint` is invariant under permuting `𝒯.trees` with fixed target. -/
theorem optInsertionPoint_eq_of_perm (hperm : 𝒯₁.trees.Perm 𝒯₂.trees)
    (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) (A : Finset α) :
    optInsertionPoint 𝒯₁ i₁ A = optInsertionPoint 𝒯₂ i₂ A := (perm_invariance_aux hperm htgt A).2

end PermInvariance

end ClosedIntervalMinimizer

/-! ### Part 4: Deterministic Subtree Insertion on Original Edges -/

section SubtreeInsertion

variable {α : Type*}

private abbrev EAtt (α : Type*) := ℝ × ℝ × PhyloTree α
private abbrev Att (α : Type*) := TreePos × ℝ × ℝ × PhyloTree α

private theorem foldr_union_perm [DecidableEq α] {β : Type*} (f : β → Finset α)
    {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    l₁.foldr (fun x acc => f x ∪ acc) ∅ = l₂.foldr (fun x acc => f x ∪ acc) ∅ := by
  induction h with
  | nil => rfl | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap _ _ _ => simp only [List.foldr_cons]; ext; simp only [Finset.mem_union]; tauto
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mem_foldr_union_iff [DecidableEq α] {β : Type*} (f : β → Finset α)
    {l : List β} {a : α} : a ∈ l.foldr (fun x acc => f x ∪ acc) ∅ ↔ ∃ x ∈ l, a ∈ f x := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private theorem disjoint_of_pairwise_of_ne {β : Type*} {R : β → β → Prop}
    (hsym : ∀ x y, R x y → R y x) :
    ∀ {l : List β}, l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y
  | [], _, _, hx, _, _, _ => nomatch hx
  | _ :: _, hpw, x, hx, y, hy, hne => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (List.mem_cons.mp hy).elim (fun h => absurd h.symm hne) (hpw.1 y)
    · exact (List.mem_cons.mp hy).elim (fun h => h ▸ hsym _ _ (hpw.1 x hx'))
        (fun hy' => disjoint_of_pairwise_of_ne hsym hpw.2 x hx' y hy' hne)

private noncomputable def sortByX (l : List (EAtt α)) : List (EAtt α) :=
  l.mergeSort fun u v => decide (u.1 ≤ v.1)

private theorem sortByX_perm (l : List (EAtt α)) : (sortByX l).Perm l := List.mergeSort_perm l _

private theorem sortByX_pairwise (l : List (EAtt α)) : (sortByX l).Pairwise (fun u v => u.1 ≤
    v.1) := by
  unfold sortByX
  exact (List.pairwise_mergeSort (le := fun u v : EAtt α => decide (u.1 ≤ v.1))
    (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.1 b.1) l).imp
    of_decide_eq_true

/-- Subdivide an edge `(w, child)` by sorted attachments `(x, conn, S)` starting at `lo`. -/
noncomputable def subdivideEdge (w : ℝ) (child : PhyloTree α) (lo : ℝ) :
    List (ℝ × ℝ × PhyloTree α) → ℝ × PhyloTree α
  | [] => ((1 - lo) * w, child)
  | (x, conn, S) :: rest => ((x - lo) * w, .node [subdivideEdge w child x rest, (conn, S)])

private theorem subdivideEdge_leaves [DecidableEq α] (w : ℝ) (child : PhyloTree α) :
    ∀ (lo : ℝ) (atts : List (EAtt α)),
      (subdivideEdge w child lo atts).2.leaves =
        child.leaves ∪ atts.foldr (fun a acc => a.2.2.leaves ∪ acc) ∅
  | _, [] => by simp [subdivideEdge]
  | _, (x, _, _) :: rest => by
    simp only [subdivideEdge, List.foldr_cons]; ext; rw [PhyloTree.mem_leaves_node_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      subdivideEdge_leaves w child x rest, Finset.mem_union]; tauto

private theorem subdivideEdge_hasNonnegBranches {w : ℝ} (hw : 0 ≤ w)
    {child : PhyloTree α} (hc : child.HasNonnegBranches) :
    ∀ {lo : ℝ} {atts : List (EAtt α)}, lo ≤ 1 →
      (∀ a ∈ atts, lo ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 ≤ a.2.1 ∧ a.2.2.HasNonnegBranches) →
      atts.Pairwise (fun u v => u.1 ≤ v.1) →
      0 ≤ (subdivideEdge w child lo atts).1 ∧ (subdivideEdge w child lo atts).2.HasNonnegBranches
  | _, [], hlo, _, _ => ⟨mul_nonneg (sub_nonneg.mpr hlo) hw, hc⟩
  | _, (x, conn, S) :: rest, _, hatts, hpw => by
    rw [List.pairwise_cons] at hpw; have hh := hatts (x, conn, S) List.mem_cons_self
    have ih := subdivideEdge_hasNonnegBranches hw hc (lo := x) hh.2.1
      (fun a ha => ⟨hpw.1 a ha, (hatts a (List.mem_cons_of_mem _ ha)).2⟩) hpw.2
    simp only [subdivideEdge, PhyloTree.hasNonnegBranches_node_iff, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨mul_nonneg (sub_nonneg.mpr hh.1) hw, ih, hh.2.2.1, hh.2.2.2⟩

private theorem subdivideEdge_uniqueLeaves [DecidableEq α] (w : ℝ) {child : PhyloTree α}
    (hc : child.UniqueLeaves) :
    ∀ (lo : ℝ) {atts : List (EAtt α)},
      (∀ a ∈ atts, a.2.2.UniqueLeaves ∧ Disjoint child.leaves a.2.2.leaves) →
      atts.Pairwise (fun u v => Disjoint u.2.2.leaves v.2.2.leaves) →
      (subdivideEdge w child lo atts).2.UniqueLeaves
  | _, [], _, _ => hc
  | _, (x, conn, S) :: rest, hatts, hpw => by
    rw [List.pairwise_cons] at hpw; have hh := hatts (x, conn, S) List.mem_cons_self
    simp only [subdivideEdge, uniqueLeaves_eq, leafList_node, leafListAux_cons, leafListAux_nil,
      List.append_nil, List.nodup_append]
    refine ⟨subdivideEdge_uniqueLeaves w hc x
      (fun a ha => hatts a (List.mem_cons_of_mem _ ha)) hpw.2, hh.1, fun a ha b hb hab => ?_⟩
    subst hab; have ha' : a ∈ (subdivideEdge w child x rest).2.leaves := List.mem_toFinset.mpr ha
    rw [subdivideEdge_leaves, Finset.mem_union] at ha'
    rcases ha' with hac | har
    · exact Finset.disjoint_left.mp hh.2 hac (List.mem_toFinset.mpr hb)
    · obtain ⟨u, hu, hau⟩ := (mem_foldr_union_iff (fun u : EAtt α => u.2.2.leaves)).mp har
      exact Finset.disjoint_left.mp (hpw.1 u hu) (List.mem_toFinset.mpr hb) hau

mutual
private theorem restrictAux_none_of_disjoint [DecidableEq α] {A : Finset α} :
    ∀ {S : PhyloTree α}, Disjoint S.leaves A → S.restrictAux A = none
  | .leaf a, hd => by
    have ha : a ∉ A := Finset.disjoint_left.mp hd (by rw [leaves_leaf]; simp)
    rw [restrictAux_leaf]; simp [ha]
  | .node cs, hd => by
    rw [restrictAux_node, restrictList_nil_of_disjoint (A := A) (cs := cs) fun p hp =>
      hd.mono_left (fun _ hx => PhyloTree.mem_leaves_node_iff.mpr ⟨p, hp, hx⟩)]

private theorem restrictList_nil_of_disjoint [DecidableEq α] {A : Finset α} :
    ∀ {cs : List (ℝ × PhyloTree α)},
      (∀ p ∈ cs, Disjoint p.2.leaves A) → PhyloTree.restrictList A cs = []
  | [], _ => rfl
  | (w, t) :: _, hsub => by
    rw [restrictList_cons, restrictAux_none_of_disjoint (hsub (w, t) List.mem_cons_self)]
    exact restrictList_nil_of_disjoint fun q hq => hsub q (List.mem_cons_of_mem _ hq)
end

private theorem subdivideEdge_restrictAux [DecidableEq α] {A : Finset α} (w : ℝ)
    {child orig : PhyloTree α} (hchild : child.restrictAux A = some (0, orig)) :
    ∀ (lo : ℝ) {atts : List (EAtt α)}, (∀ a ∈ atts, Disjoint a.2.2.leaves A) →
      ∃ extra, (subdivideEdge w child lo atts).2.restrictAux A = some (extra, orig) ∧
        (subdivideEdge w child lo atts).1 + extra = (1 - lo) * w
  | _, [], _ => ⟨0, hchild, by simp [subdivideEdge]⟩
  | _, (x, conn, S) :: rest, hatts => by
    obtain ⟨extra, hrest, hsum⟩ := subdivideEdge_restrictAux w hchild x
      (fun a ha => hatts a (List.mem_cons_of_mem _ ha))
    have hS := restrictAux_none_of_disjoint (hatts (x, conn, S) List.mem_cons_self)
    exact ⟨(subdivideEdge w child x rest).1 + extra,
      by simp only [subdivideEdge, restrictAux_node, restrictList_cons, restrictList_nil, hrest,
        hS],
      by simp only [subdivideEdge]; linarith⟩

private theorem subdivideEdge_leafPos [DecidableEq α] (w : ℝ) (child : PhyloTree α)
    {a : α} {p : TreePos} (hp : child.leafPos a = some p) :
    ∀ (lo : ℝ) (atts : List (EAtt α)),
      (subdivideEdge w child lo atts).2.leafPos a = some (List.replicate atts.length 0 ++ p)
  | _, [] => by simp [subdivideEdge, hp]
  | _, (x, _, _) :: rest => by
    simp only [subdivideEdge, leafPos_node, leafPosAux_cons,
      subdivideEdge_leafPos w child hp x rest, List.length_cons, List.replicate_succ,
      List.cons_append]

private theorem subdivideEdge_rootDistPos (w : ℝ) (child : PhyloTree α) (p : TreePos) :
    ∀ (lo : ℝ) (atts : List (EAtt α)),
      (subdivideEdge w child lo atts).1 +
        (subdivideEdge w child lo atts).2.rootDistPos (List.replicate atts.length 0 ++ p) =
      (1 - lo) * w + child.rootDistPos p
  | _, [] => by simp [subdivideEdge]
  | _, (x, _, _) :: rest => by
    have ih := subdivideEdge_rootDistPos w child p x rest
    simp only [subdivideEdge, List.length_cons, List.replicate_succ, List.cons_append,
      rootDistPos_node_cons, List.getElem?_cons_zero]; linarith

mutual
private noncomputable def insertAtAux (pref : TreePos) :
    PhyloTree α → List (Att α) → PhyloTree α
  | .leaf a, _ => .leaf a
  | .node cs, atts => .node (insertAtAuxList pref 0 cs atts)

private noncomputable def insertAtAuxList (pref : TreePos) (idx : ℕ) :
    List (ℝ × PhyloTree α) → List (Att α) → List (ℝ × PhyloTree α)
  | [], _ => []
  | (w, child) :: rest, atts =>
    let e := pref ++ [idx]
    subdivideEdge w (insertAtAux e child atts) 0
      (sortByX ((atts.filter fun a => a.1 == e).map Prod.snd)) ::
      insertAtAuxList pref (idx + 1) rest atts
end

/-- Insert all attachments `(e, x, connLen, S)` on original edges of `T` (`submission.tex:283`). -/
noncomputable def insertOnOriginalEdges (T : PhyloTree α)
    (atts : List (TreePos × ℝ × ℝ × PhyloTree α)) : PhyloTree α := insertAtAux [] T atts

private theorem insertAtAuxList_getElem? (pref : TreePos) (atts : List (Att α)) :
    ∀ (idx : ℕ) (cs : List (ℝ × PhyloTree α)) (k : ℕ),
      (insertAtAuxList pref idx cs atts)[k]? = cs[k]?.map fun p =>
        subdivideEdge p.1 (insertAtAux (pref ++ [idx + k]) p.2 atts) 0
          (sortByX ((atts.filter fun a => a.1 == pref ++ [idx + k]).map Prod.snd))
  | _, [], _ => by simp [insertAtAuxList]
  | _, _ :: _, 0 => by simp [insertAtAuxList]
  | idx, _ :: rest, k + 1 => by
    simp only [insertAtAuxList, List.getElem?_cons_succ]
    rw [insertAtAuxList_getElem? pref atts (idx + 1) rest k,
      show idx + 1 + k = idx + (k + 1) by omega]

private theorem edge_not_mem_child_edges (pref : TreePos) (idx : ℕ) (c : PhyloTree α) :
    pref ++ [idx] ∉ c.dfsEdges.map ((pref ++ [idx]) ++ ·) := fun h => by
  obtain ⟨e, he, heq⟩ := List.mem_map.mp h
  have hlen := congrArg List.length heq; simp only [List.length_append] at hlen
  have hpos := List.length_pos_iff_ne_nil.mpr (mem_dfsEdges_valid he).1; omega

private theorem edge_not_mem_rest_edges (pref : TreePos) (idx : ℕ) (rest : List (ℝ × PhyloTree α)) :
    pref ++ [idx] ∉ (PhyloTree.dfsPositionsAux (idx + 1) rest).map (pref ++ ·) := fun h => by
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp h; obtain ⟨j, _, rfl, hge⟩ :=
    mem_dfsPositionsAux_head_ge hq
  have htail := List.append_cancel_left heq; injection htail; omega

private theorem child_edge_not_mem_rest_edges (pref : TreePos) (idx : ℕ) (c : PhyloTree α)
    (rest : List (ℝ × PhyloTree α)) {e : TreePos}
    (h1 : e ∈ c.dfsEdges.map ((pref ++ [idx]) ++ ·))
    (h2 : e ∈ (PhyloTree.dfsPositionsAux (idx + 1) rest).map (pref ++ ·)) : False := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨q, hq, heq⟩ := List.mem_map.mp h2
  obtain ⟨_, _, rfl, hge⟩ := mem_dfsPositionsAux_head_ge hq; rw [List.append_assoc] at heq
  have htail := List.append_cancel_left heq
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail; omega

mutual
private theorem insertAtAux_leaves [DecidableEq α] (pref : TreePos) (atts : List (Att α)) :
    ∀ T : PhyloTree α, (insertAtAux pref T atts).leaves =
      T.leaves ∪ (atts.filter fun a => decide (a.1 ∈ T.dfsEdges.map (pref ++ ·))).foldr
        (fun a acc => a.2.2.2.leaves ∪ acc) ∅
  | .leaf a => by simp [insertAtAux, dfsEdges_leaf]
  | .node cs => by
    change (PhyloTree.node (insertAtAuxList pref 0 cs atts)).leaves = _
    ext x; rw [PhyloTree.mem_leaves_node_iff, Finset.mem_union, PhyloTree.mem_leaves_node_iff,
      mem_foldr_union_iff, dfsEdges_node]
    exact insertAtAuxList_leaves pref 0 atts cs x

private theorem insertAtAuxList_leaves [DecidableEq α] (pref : TreePos) (idx : ℕ)
    (atts : List (Att α)) : ∀ (cs : List (ℝ × PhyloTree α)) (x : α),
      (∃ p ∈ insertAtAuxList pref idx cs atts, x ∈ p.2.leaves) ↔
        (∃ p ∈ cs, x ∈ p.2.leaves) ∨ ∃ a ∈ atts.filter (fun a =>
          decide (a.1 ∈ (PhyloTree.dfsPositionsAux idx cs).map (pref ++ ·))), x ∈ a.2.2.2.leaves
  | [], _ => by simp [insertAtAuxList, dfsPositionsAux_nil]
  | (_, c) :: rest, x => by
    simp only [insertAtAuxList, List.mem_cons, exists_eq_or_imp, subdivideEdge_leaves,
      Finset.mem_union, insertAtAux_leaves (pref ++ [idx]) atts c,
      insertAtAuxList_leaves pref (idx + 1) atts rest x]
    rw [foldr_union_perm (fun a : EAtt α => a.2.2.leaves) (sortByX_perm _)]
    simp only [mem_foldr_union_iff, List.mem_filter, decide_eq_true_eq]
    have hpos_eq : (c.dfsPositions.map (idx :: ·)).map (pref ++ ·) =
        (pref ++ [idx]) :: c.dfsEdges.map ((pref ++ [idx]) ++ ·) := by
      rw [dfsPositions_eq_nil_cons, List.map_cons, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro e _; simp [List.append_assoc]
    simp only [dfsPositionsAux_cons, List.map_append, List.mem_append, hpos_eq]
    constructor
    · rintro (((hc | ⟨a, ⟨ha, hae⟩, hax⟩) | ⟨u, hu, hux⟩) | (hr | ⟨a, ⟨ha, hae⟩, hax⟩))
      · exact Or.inl (Or.inl hc)
      · exact Or.inr ⟨a, ⟨ha, Or.inl (List.mem_cons_of_mem _ hae)⟩, hax⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu; obtain ⟨hm, hq⟩ := List.mem_filter.mp ha
        rw [beq_iff_eq] at hq; exact Or.inr ⟨a, ⟨hm, Or.inl (hq ▸ List.mem_cons_self)⟩, hux⟩
      · exact Or.inl (Or.inr hr)
      · exact Or.inr ⟨a, ⟨ha, Or.inr hae⟩, hax⟩
    · rintro ((hc | hr) | ⟨a, ⟨ha, hmem⟩, hax⟩)
      · exact Or.inl (Or.inl (Or.inl hc))
      · exact Or.inr (Or.inl hr)
      · rcases hmem with hmem' | hrest
        · rcases List.mem_cons.mp hmem' with hae | hchild
          · exact Or.inl (Or.inr ⟨a.2,
              List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr hae⟩, rfl⟩, hax⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨a, ⟨ha, hchild⟩, hax⟩))
        · exact Or.inr (Or.inr ⟨a, ⟨ha, hrest⟩, hax⟩)
end

mutual
private theorem insertAtAux_hasNonnegBranches (pref : TreePos) {atts : List (Att α)}
    (hatts : ∀ a ∈ atts, a.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ a.2.2.1 ∧ a.2.2.2.HasNonnegBranches) :
    ∀ {T : PhyloTree α}, T.HasNonnegBranches → (insertAtAux pref T atts).HasNonnegBranches
  | .leaf a, _ => PhyloTree.hasNonnegBranches_leaf a
  | .node cs, hnn => (PhyloTree.hasNonnegBranches_node_iff _).mpr
      (insertAtAuxList_hasNonnegBranches pref 0 hatts
        ((PhyloTree.hasNonnegBranches_node_iff cs).mp hnn))

private theorem insertAtAuxList_hasNonnegBranches (pref : TreePos) (idx : ℕ) {atts : List (Att α)}
    (hatts : ∀ a ∈ atts, a.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ a.2.2.1 ∧ a.2.2.2.HasNonnegBranches) :
    ∀ {cs : List (ℝ × PhyloTree α)}, (∀ p ∈ cs, 0 ≤ p.1 ∧ p.2.HasNonnegBranches) →
      ∀ q ∈ insertAtAuxList pref idx cs atts, 0 ≤ q.1 ∧ q.2.HasNonnegBranches
  | [], _, _, h => nomatch h
  | (w, c) :: _, hnn, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq'
    · have hc := hnn (w, c) List.mem_cons_self
      refine subdivideEdge_hasNonnegBranches hc.1 (insertAtAux_hasNonnegBranches (pref ++ [idx])
        hatts hc.2) (by norm_num) (fun a ha => ?_) (sortByX_pairwise _)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ((sortByX_perm _).subset ha)
      have hbh := hatts b (List.mem_filter.mp hb).1; exact ⟨hbh.1.1, hbh.1.2, hbh.2.1, hbh.2.2⟩
    · exact insertAtAuxList_hasNonnegBranches pref (idx + 1) hatts
        (fun p hp => hnn p (List.mem_cons_of_mem _ hp)) q hq'
end

mutual
private theorem insertAtAux_restrictAux [DecidableEq α] {A : Finset α} (pref : TreePos)
    {atts : List (Att α)} (hatts : ∀ a ∈ atts, Disjoint a.2.2.2.leaves A) :
    ∀ {T : PhyloTree α}, T.IsProper → T.leaves ⊆ A →
      (insertAtAux pref T atts).restrictAux A = some (0, T)
  | .leaf a, _, hsub => by
    have ha : a ∈ A :=
      hsub (by rw [leaves_leaf]; simp); rw [insertAtAux, restrictAux_leaf]; simp [ha]
  | .node cs, hprop, hsub => by
    rw [PhyloTree.isProper_node_iff] at hprop
    rw [insertAtAux, restrictAux_node, insertAtAuxList_restrictList pref 0 hatts hprop.2 fun p hp
      _ hx => hsub (PhyloTree.mem_leaves_node_iff.mpr ⟨p, hp, hx⟩)]
    rcases cs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> [simp at hprop; simp at hprop; rfl]

private theorem insertAtAuxList_restrictList [DecidableEq α] {A : Finset α} (pref : TreePos)
    (idx : ℕ) {atts : List (Att α)} (hatts : ∀ a ∈ atts, Disjoint a.2.2.2.leaves A) :
    ∀ {cs : List (ℝ × PhyloTree α)}, (∀ p ∈ cs, p.2.IsProper) → (∀ p ∈ cs, p.2.leaves ⊆ A) →
      PhyloTree.restrictList A (insertAtAuxList pref idx cs atts) = cs
  | [], _, _ => rfl
  | (w, c) :: _, hp, hs => by
    obtain ⟨extra, hres, hsum⟩ := subdivideEdge_restrictAux w (insertAtAux_restrictAux
      (pref ++ [idx]) hatts (hp _ List.mem_cons_self) (hs _ List.mem_cons_self)) 0
      (atts := sortByX ((atts.filter fun a => a.1 == pref ++ [idx]).map Prod.snd)) fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ((sortByX_perm _).subset ha)
        exact hatts b (List.mem_filter.mp hb).1
    rw [insertAtAuxList, restrictList_cons, hres]; dsimp only
    rw [show (subdivideEdge w (insertAtAux (pref ++ [idx]) c atts) 0 _).1 + extra = w by linarith,
      insertAtAuxList_restrictList pref (idx + 1) hatts
        (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (fun q hq => hs q (List.mem_cons_of_mem _ hq))]
end

private theorem uniqueLeaves_of_nodup_leafListAux :
    ∀ {cs : List (ℝ × PhyloTree α)}, (PhyloTree.leafListAux cs).Nodup → ∀ p ∈ cs, p.2.UniqueLeaves
  | [], _, _, h => nomatch h
  | _ :: _, hnd, q, hq => by
    rw [leafListAux_cons, List.nodup_append] at hnd
    exact (List.mem_cons.mp hq).elim (· ▸ hnd.1) (uniqueLeaves_of_nodup_leafListAux hnd.2.1 q)

private theorem mem_subdivide_insertAtAux_leaves [DecidableEq α] (pref : TreePos) (idx : ℕ)
    (w : ℝ) (c : PhyloTree α) (atts : List (Att α)) {x : α}
    (hx : x ∈ (subdivideEdge w (insertAtAux (pref ++ [idx]) c atts) 0
      (sortByX ((atts.filter fun a => a.1 == pref ++ [idx]).map Prod.snd))).2.leaves) :
    x ∈ c.leaves ∨ (∃ a ∈ atts, a.1 ∈ c.dfsEdges.map ((pref ++ [idx]) ++ ·) ∧ x ∈ a.2.2.2.leaves) ∨
    (∃ a ∈ atts, a.1 = pref ++ [idx] ∧ x ∈ a.2.2.2.leaves) := by
  rw [subdivideEdge_leaves, insertAtAux_leaves,
    foldr_union_perm (fun a : EAtt α => a.2.2.leaves) (sortByX_perm _),
    Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hc | ha) | he
  · exact Or.inl hc
  · obtain ⟨a, ha, hxa⟩ := (mem_foldr_union_iff (fun a : Att α => a.2.2.2.leaves)).mp ha
    obtain ⟨hm, hi⟩ := List.mem_filter.mp ha; rw [decide_eq_true_eq] at hi
    exact Or.inr (Or.inl ⟨a, hm, hi, hxa⟩)
  · obtain ⟨u, hu, hxu⟩ := (mem_foldr_union_iff (fun a : EAtt α => a.2.2.leaves)).mp he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu; obtain ⟨hm, hq⟩ := List.mem_filter.mp ha
    rw [beq_iff_eq] at hq; exact Or.inr (Or.inr ⟨a, hm, hq, hxu⟩)

mutual
private theorem insertAtAux_uniqueLeaves [DecidableEq α] (pref : TreePos) {atts : List (Att α)}
    (hatts_u : ∀ a ∈ atts, a.2.2.2.UniqueLeaves)
    (hpw : atts.Pairwise fun a b => Disjoint a.2.2.2.leaves b.2.2.2.leaves) :
    ∀ {T : PhyloTree α}, T.UniqueLeaves →
      (∀ a ∈ atts, Disjoint T.leaves a.2.2.2.leaves) → (insertAtAux pref T atts).UniqueLeaves
  | .leaf a, _, _ => List.nodup_singleton a
  | .node _, hu, hdisj => insertAtAuxList_uniqueLeaves pref 0 hatts_u hpw hu fun a ha p hp =>
      (hdisj a ha).mono_left (fun _ hx => PhyloTree.mem_leaves_node_iff.mpr ⟨p, hp, hx⟩)

private theorem insertAtAuxList_uniqueLeaves [DecidableEq α] (pref : TreePos) (idx : ℕ)
    {atts : List (Att α)} (hatts_u : ∀ a ∈ atts, a.2.2.2.UniqueLeaves)
    (hpw : atts.Pairwise fun a b => Disjoint a.2.2.2.leaves b.2.2.2.leaves) :
    ∀ {cs : List (ℝ × PhyloTree α)}, (PhyloTree.leafListAux cs).Nodup →
      (∀ a ∈ atts, ∀ p ∈ cs, Disjoint p.2.leaves a.2.2.2.leaves) →
      (PhyloTree.leafListAux (insertAtAuxList pref idx cs atts)).Nodup
  | [], _, _ => List.nodup_nil
  | (w, c) :: rest, hnd, hdl => by
    rw [leafListAux_cons, List.nodup_append] at hnd
    rw [insertAtAuxList, leafListAux_cons, List.nodup_append]
    have hdisj_ne : ∀ a ∈ atts, ∀ b ∈ atts, a.1 ≠ b.1 → Disjoint a.2.2.2.leaves b.2.2.2.leaves :=
      fun a ha b hb hne => disjoint_of_pairwise_of_ne (fun _ _ h => h.symm) hpw a ha b hb
        (fun h => hne (congrArg Prod.fst h))
    have hsub_u : (subdivideEdge w (insertAtAux (pref ++ [idx]) c atts) 0
        (sortByX ((atts.filter fun a => a.1 == pref ++ [idx]).map Prod.snd))).2.UniqueLeaves := by
      refine subdivideEdge_uniqueLeaves w (insertAtAux_uniqueLeaves (pref ++ [idx]) hatts_u hpw
        hnd.1 (fun a ha => hdl a ha (w, c) List.mem_cons_self)) 0 (fun u hu => ?_)
        (((sortByX_perm _).pairwise_iff fun h => h.symm).mpr (List.pairwise_map.mpr (hpw.filter _)))
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ((sortByX_perm _).subset hu)
      obtain ⟨hb_m, hb_eq⟩ := List.mem_filter.mp hb; rw [beq_iff_eq] at hb_eq
      refine ⟨hatts_u b hb_m, ?_⟩; rw [insertAtAux_leaves, Finset.disjoint_union_left]
      refine ⟨hdl b hb_m (w, c) List.mem_cons_self, Finset.disjoint_left.mpr fun x hx hxb => ?_⟩
      obtain ⟨d, hd, hxd⟩ := (mem_foldr_union_iff (fun a : Att α => a.2.2.2.leaves)).mp hx
      obtain ⟨hd_m, hd_in⟩ := List.mem_filter.mp hd; rw [decide_eq_true_eq] at hd_in
      exact Finset.disjoint_left.mp (hdisj_ne d hd_m b hb_m fun heq =>
        edge_not_mem_child_edges pref idx c ((heq.trans hb_eq) ▸ hd_in)) hxd hxb
    refine ⟨hsub_u, insertAtAuxList_uniqueLeaves pref (idx + 1) hatts_u hpw hnd.2.1
      (fun a ha q hq => hdl a ha q (List.mem_cons_of_mem _ hq)), fun x hx y hy hxy => ?_⟩
    subst hxy; have hx' :=
      mem_subdivide_insertAtAux_leaves pref idx w c atts (List.mem_toFinset.mpr hx)
    have hy' : ∃ q ∈ insertAtAuxList pref (idx + 1) rest atts, x ∈ q.2.leaves := by
      obtain ⟨q, hq, hxq⟩ :=
        PhyloTree.mem_leafListAux_iff.mp hy; exact ⟨q, hq, List.mem_toFinset.mpr hxq⟩
    rw [insertAtAuxList_leaves] at hy'
    rcases hy' with ⟨q, hq, hxq⟩ | ⟨b, hb, hxb⟩
    · rcases hx' with hxc | ⟨a, ha_m, _, hxa⟩ | ⟨a, ha_m, _, hxa⟩
      · exact hnd.2.2 x (List.mem_toFinset.mp hxc) x
          (PhyloTree.mem_leafListAux_iff.mpr ⟨q, hq, List.mem_toFinset.mp hxq⟩) rfl
      all_goals exact Finset.disjoint_left.mp (hdl a ha_m q (List.mem_cons_of_mem _ hq)) hxq hxa
    · obtain ⟨hb_m, hb_in⟩ := List.mem_filter.mp hb; rw [decide_eq_true_eq] at hb_in
      rcases hx' with hxc | ⟨a, ha_m, ha_in, hxa⟩ | ⟨a, ha_m, ha_eq, hxa⟩
      · exact Finset.disjoint_left.mp (hdl b hb_m (w, c) List.mem_cons_self) hxc hxb
      · exact Finset.disjoint_left.mp (hdisj_ne a ha_m b hb_m fun heq =>
          child_edge_not_mem_rest_edges pref idx c rest ha_in (heq ▸ hb_in)) hxa hxb
      · exact Finset.disjoint_left.mp (hdisj_ne a ha_m b hb_m fun heq =>
          edge_not_mem_rest_edges pref idx rest ((heq.symm.trans ha_eq) ▸ hb_in)) hxa hxb
end

private theorem leafPosAux_of_mem [DecidableEq α] {a : α} :
    ∀ (idx : ℕ) {cs : List (ℝ × PhyloTree α)}, (PhyloTree.leafListAux cs).Nodup →
      ∀ {k : ℕ} {w : ℝ} {c : PhyloTree α} {p : TreePos}, cs[k]? = some (w, c) →
        c.leafPos a = some p → PhyloTree.leafPosAux a idx cs = some ((idx + k) :: p)
  | _, [], _, _, _, _, _, hget, _ => by simp at hget
  | _, (_, _) :: _, _, 0, _, _, _, hget, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
    rcases hget with ⟨_, rfl⟩; rw [leafPosAux_cons, hp]; simp
  | idx, (_, c₀) :: rest, hnd, k + 1, w, c, p, hget, hp => by
    rw [leafListAux_cons, List.nodup_append] at hnd
    have ha_rest : a ∈ PhyloTree.leafListAux rest := PhyloTree.mem_leafListAux_iff.mpr
      ⟨(w, c), List.mem_of_getElem? (by simpa using hget),
        (PhyloTree.leafPos_isSome_iff a c).mp (by simp [hp])⟩
    have hc₀ : c₀.leafPos a = none := by
      cases h : c₀.leafPos a with | none => rfl | some _ =>
        exact absurd rfl (hnd.2.2 a ((PhyloTree.leafPos_isSome_iff a c₀).mp
          (by rw [h]; rfl)) a ha_rest)
    rw [leafPosAux_cons, hc₀, leafPosAux_of_mem (idx + 1) hnd.2.1 (by simpa using hget) hp,
      show idx + 1 + k = idx + (k + 1) by omega]

private theorem leafPosAux_insertAtAuxList [DecidableEq α] (pref : TreePos) {atts : List (Att α)}
    {a : α} : ∀ (idx : ℕ) {cs : List (ℝ × PhyloTree α)}, (PhyloTree.leafListAux cs).Nodup →
      (∀ att ∈ atts, Disjoint (PhyloTree.leafListAux cs).toFinset att.2.2.2.leaves) →
      ∀ {k : ℕ} {w : ℝ} {c : PhyloTree α} {p' : TreePos}, cs[k]? = some (w, c) →
        (insertAtAux (pref ++ [idx + k]) c atts).leafPos a = some p' → a ∈ c.leaves →
        PhyloTree.leafPosAux a idx (insertAtAuxList pref idx cs atts) = some ((idx + k) ::
          (List.replicate ((sortByX ((atts.filter fun b => b.1 == pref ++ [idx + k]).map
            Prod.snd)).length) 0 ++ p'))
  | _, [], _, _, _, _, _, _, hget, _, _ => by simp at hget
  | _, (w₀, _) :: _, _, _, 0, _, _, _, hget, hp', _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
    rcases hget with ⟨_, rfl⟩; simp only [Nat.add_zero] at hp' ⊢
    rw [insertAtAuxList, leafPosAux_cons, subdivideEdge_leafPos w₀ _ hp']
  | idx, (w₀, c₀) :: rest, hnd, hdisj, k + 1, w, c, p', hget, hp', hac => by
    rw [leafListAux_cons, List.nodup_append] at hnd
    have ha_rest : a ∈ PhyloTree.leafListAux rest := PhyloTree.mem_leafListAux_iff.mpr
      ⟨(w, c), List.mem_of_getElem? (by simpa using hget), List.mem_toFinset.mp hac⟩
    have ha_all : a ∈ (PhyloTree.leafListAux ((w₀, c₀) :: rest)).toFinset :=
      List.mem_toFinset.mpr (by rw [leafListAux_cons]; exact List.mem_append_right _ ha_rest)
    set t0 := (subdivideEdge w₀ (insertAtAux (pref ++ [idx]) c₀ atts) 0
      (sortByX ((atts.filter fun b => b.1 == pref ++ [idx]).map Prod.snd))).2
    have hnone : t0.leafPos a = none := by
      cases h : t0.leafPos a with | none => rfl | some _ =>
        rcases mem_subdivide_insertAtAux_leaves pref idx w₀ c₀ atts (List.mem_toFinset.mpr
            ((PhyloTree.leafPos_isSome_iff a _).mp (by rw [h]; rfl))) with
          h1 | ⟨b, hb, _, hab⟩ | ⟨b, hb, _, hab⟩
        · exact absurd rfl (hnd.2.2 a (List.mem_toFinset.mp h1) a ha_rest)
        all_goals exact absurd hab (Finset.disjoint_left.mp (hdisj b hb) ha_all)
    have hidx : idx + 1 + k = idx + (k + 1) := by omega
    have ih := leafPosAux_insertAtAuxList pref (idx + 1) hnd.2.1 (fun att hatt =>
      (hdisj att hatt).mono_left fun _ hx => List.mem_toFinset.mpr (by
        rw [leafListAux_cons]; exact List.mem_append_right _ (List.mem_toFinset.mp hx)))
      (by simpa using hget) (by rwa [hidx]) hac
    rw [insertAtAuxList, leafPosAux_cons]
    change (match t0.leafPos a with | some p => some (idx :: p) | none => _) = _
    rw [hnone, ih, hidx]

private theorem commonPrefix_append_left (r p q : TreePos) :
    PhyloTree.commonPrefix (r ++ p) (r ++ q) = r ++ PhyloTree.commonPrefix p q := by
  induction r with | nil => rfl | cons _ _ ih => simp [commonPrefix_cons, ih]

private theorem insertAtAux_dist [DecidableEq α] (pref : TreePos) {atts : List (Att α)} :
    ∀ {T : PhyloTree α}, T.UniqueLeaves → (∀ att ∈ atts, Disjoint T.leaves att.2.2.2.leaves) →
      (∀ a ∈ T.leaves, ∃ p p', T.leafPos a = some p ∧
        (insertAtAux pref T atts).leafPos a = some p' ∧
        (insertAtAux pref T atts).rootDistPos p' = T.rootDistPos p) ∧
      (∀ a ∈ T.leaves, ∀ b ∈ T.leaves, (insertAtAux pref T atts).leafDist a b = T.leafDist a b)
  | .leaf c, _, _ =>
    ⟨fun a ha => by
      obtain rfl : a = c := by rw [leaves_leaf, Finset.mem_singleton] at ha; exact ha
      exact ⟨[], [], by simp [leafPos_leaf], by simp [insertAtAux, leafPos_leaf], rfl⟩,
     fun a ha b hb => by
      obtain rfl : a = c := by rw [leaves_leaf, Finset.mem_singleton] at ha; exact ha
      obtain rfl : b = a := by rw [leaves_leaf, Finset.mem_singleton] at hb; exact hb
      simp⟩
  | .node cs, hu, hdisj => by
    let ea : ℕ → List (EAtt α) := fun k =>
      sortByX ((atts.filter fun b => b.1 == pref ++ [k]).map Prod.snd)
    have hchild : ∀ a ∈ (PhyloTree.node cs).leaves,
        ∃ k w c p p', cs[k]? = some (w, c) ∧ a ∈ c.leaves ∧ c.leafPos a = some p ∧
          (insertAtAux (pref ++ [k]) c atts).leafPos a = some p' ∧
          (insertAtAux (pref ++ [k]) c atts).rootDistPos p' = c.rootDistPos p ∧
          (∀ b ∈ c.leaves, (insertAtAux (pref ++ [k]) c atts).leafDist a b = c.leafDist a b) ∧
          (PhyloTree.node cs).leafPos a = some (k :: p) ∧
          PhyloTree.leafPosAux a 0 (insertAtAuxList pref 0 cs atts) =
            some (k :: (List.replicate (ea k).length 0 ++ p')) ∧
          (insertAtAuxList pref 0 cs atts)[k]? =
            some (subdivideEdge w (insertAtAux (pref ++ [k]) c atts) 0 (ea k)) := by
      intro a ha; obtain ⟨pair, hmem, ha_p⟩ := PhyloTree.mem_leaves_node_iff.mp ha
      obtain ⟨k, hk, hpair⟩ := List.getElem_of_mem hmem
      rcases hp_eq : cs[k] with ⟨w, c⟩; rw [hp_eq] at hpair; subst hpair
      have hget : cs[k]? = some (w, c) := by rw [List.getElem?_eq_getElem hk, hp_eq]
      have ih := insertAtAux_dist (pref ++ [k]) (uniqueLeaves_of_nodup_leafListAux hu (w, c) hmem)
        (fun att hatt => (hdisj att hatt).mono_left fun _ hx =>
          PhyloTree.mem_leaves_node_iff.mpr ⟨(w, c), hmem, hx⟩)
      obtain ⟨p, p', hp, hp', hdist⟩ := ih.1 a ha_p
      have hget' := insertAtAuxList_getElem? pref atts 0 cs k
      rw [hget, Option.map_some] at hget'; simp only [Nat.zero_add] at hget'
      have hlp' := leafPosAux_insertAtAuxList pref 0 hu hdisj hget (by simpa using hp') ha_p
      simp only [Nat.zero_add] at hlp'
      exact ⟨k, w, c, p, p', hget, ha_p, hp, hp', hdist, fun b hb => ih.2 a ha_p b hb,
        by rw [leafPos_node]; simpa using leafPosAux_of_mem 0 hu hget hp, hlp', hget'⟩
    have hsd : ∀ k w c q, (subdivideEdge w (insertAtAux (pref ++ [k]) c atts) 0 (ea k)).1 +
        (subdivideEdge w (insertAtAux (pref ++ [k]) c atts) 0 (ea k)).2.rootDistPos
          (List.replicate (ea k).length 0 ++ q) =
        w + (insertAtAux (pref ++ [k]) c atts).rootDistPos q := fun k w c q => by
      simpa using subdivideEdge_rootDistPos w (insertAtAux (pref ++ [k]) c atts) q 0 (ea k)
    refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
    · obtain ⟨k, w, c, p, p', hget, _, _, _, hdist, _, hlp, hlp', hget'⟩ := hchild a ha
      exact ⟨k :: p, k :: (List.replicate (ea k).length 0 ++ p'), hlp,
        by rw [insertAtAux, leafPos_node]; exact hlp',
        by rw [insertAtAux, rootDistPos_node_cons, rootDistPos_node_cons, hget, hget']
           dsimp only; rw [hsd k w c p', hdist]⟩
    · obtain ⟨ka, wa, ca, pa, pa', hgeta, _, hpa, hpa', hda, hld, hlp_a, hlp_a', hgeta'⟩ :=
      hchild a ha
      obtain ⟨kb, wb, cb, pb, pb', hgetb, hb_c, hpb, hpb', hdb, _, hlp_b, hlp_b', hgetb'⟩ :=
        hchild b hb
      rw [leafDist_eq, leafDist_eq, hlp_a, hlp_b, insertAtAux, leafPos_node, leafPos_node,
        hlp_a', hlp_b']; dsimp only; rw [distPos_eq, distPos_eq]
      by_cases hkk : ka = kb
      · subst hkk; rw [hgeta] at hgetb; injection hgetb with heqp; injection heqp with hww hcc
        subst hww; subst hcc; have ih := hld b hb_c
        rw [leafDist_eq, leafDist_eq, hpa, hpb, hpa', hpb'] at ih; dsimp only at ih
        rw [distPos_eq, distPos_eq] at ih
        simp only [commonPrefix_cons, ↓reduceIte, commonPrefix_append_left,
          rootDistPos_node_cons, hgeta, hgeta']
        linarith [hsd ka wa ca pa', hsd ka wa ca pb', hsd ka wa ca (PhyloTree.commonPrefix pa' pb')]
      · simp only [commonPrefix_cons, hkk, ↓reduceIte, rootDistPos_node_cons, rootDistPos_nil,
          hgeta, hgetb, hgeta', hgetb']; linarith [hsd ka wa ca pa', hsd kb wb cb pb']
termination_by T => sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

section InsertAPI
variable {T : PhyloTree α} {atts : List (TreePos × ℝ × ℝ × PhyloTree α)}

/-- Leaf set of `insertOnOriginalEdges` when all attachment edges lie in `T.dfsEdges`. -/
theorem insertOnOriginalEdges_leaves [DecidableEq α] (hedges : ∀ a ∈ atts, a.1 ∈ T.dfsEdges) :
    (insertOnOriginalEdges T atts).leaves =
      T.leaves ∪ atts.foldr (fun a acc => a.2.2.2.leaves ∪ acc) ∅ := by
  unfold insertOnOriginalEdges; rw [insertAtAux_leaves]
  rw [List.filter_eq_self.mpr fun a ha => by simp [hedges a ha]]

/-- `insertOnOriginalEdges` preserves `HasNonnegBranches`. -/
theorem insertOnOriginalEdges_hasNonnegBranches (hT : T.HasNonnegBranches)
    (hatts : ∀ a ∈ atts, a.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ a.2.2.1 ∧ a.2.2.2.HasNonnegBranches) :
    (insertOnOriginalEdges T atts).HasNonnegBranches := insertAtAux_hasNonnegBranches [] hatts hT

/-- `insertOnOriginalEdges` preserves `UniqueLeaves` under disjoint attachment leaf sets. -/
theorem insertOnOriginalEdges_uniqueLeaves [DecidableEq α] (hT : T.UniqueLeaves)
    (hatts_u : ∀ a ∈ atts, a.2.2.2.UniqueLeaves)
    (hdisj : ∀ a ∈ atts, Disjoint T.leaves a.2.2.2.leaves)
    (hpw : atts.Pairwise fun a b => Disjoint a.2.2.2.leaves b.2.2.2.leaves) :
    (insertOnOriginalEdges T atts).UniqueLeaves := insertAtAux_uniqueLeaves [] hatts_u hpw hT hdisj

/-- Restricting `insertOnOriginalEdges T atts` to `T.leaves` recovers `some T` identically. -/
theorem insertOnOriginalEdges_restrict [DecidableEq α] (hT : T.IsProper)
    (hdisj : ∀ a ∈ atts, Disjoint a.2.2.2.leaves T.leaves) :
    (insertOnOriginalEdges T atts).restrict T.leaves = some T := by
  rw [restrict_eq]; unfold insertOnOriginalEdges
  rw [insertAtAux_restrictAux [] hdisj hT Finset.Subset.rfl]; rfl

/-- `insertOnOriginalEdges` preserves all pairwise distances between original leaves of `T`. -/
theorem insertOnOriginalEdges_leafDist [DecidableEq α] (hT : T.UniqueLeaves)
    (hdisj : ∀ a ∈ atts, Disjoint T.leaves a.2.2.2.leaves)
    {a b : α} (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) :
    (insertOnOriginalEdges T atts).leafDist a b = T.leafDist a b :=
  (insertAtAux_dist [] hT hdisj).2 a ha b hb

end InsertAPI

/-- Build the scaled consensus attachment `(e*, x*, τ * conn, scaleTree τ S*)` for MCS `A`. -/
noncomputable def makeAttachment [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) :
    TreePos × ℝ × ℝ × PhyloTree α :=
  let cs := buildConsensusSubtree 𝒯 i A; let τ := branchAdjRate 𝒯 i A
  let pt := optInsertionPoint 𝒯 i A; (pt.1, pt.2, τ * cs.1, scaleTree τ cs.2)

/-- Completed tree `T_i^⊎` obtained by completing `T_i` from `𝒯` (`submission.tex:245-303`). -/
noncomputable def completeTree [LinearOrder α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) : PhyloTree α :=
  insertOnOriginalEdges (𝒯.target i) ((selectMCSSequence 𝒯 i).map (makeAttachment 𝒯 i))

/-- Completed phylogenetic tree set `𝒯^⊎ = [T_1^⊎, ..., T_n^⊎]` (`submission.tex:302`). -/
noncomputable def completeTreeSet [LinearOrder α] (𝒯 : OverlappingTreeSet α) : List (PhyloTree α) :=
  (List.finRange 𝒯.trees.length).map (completeTree 𝒯)

end SubtreeInsertion

/-! ### Part 5: Theorem 3 (Correctness, `[0, 1]` Repair) and Theorem 4 (Order Invariance) -/

section MainTheorems

variable {α : Type*}

/-- **Theorem 3** (`th:correctness`, `submission.tex:381-408`, sharp `[0, 1]` repair):
for every `T_i ∈ 𝒯`, `T_comp := completeTree 𝒯 i` satisfies `IsCompletedTree`, exact restriction
`T_comp.restrict (𝒯.target i).leaves = some (𝒯.target i)`, (i) `T_comp.leaves = 𝒯.taxa`,
(ii) pairwise distance preservation on original leaves, and (iii) `[0, 1]` insertion optimality. -/
theorem theorem_correctness [LinearOrder α] (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) :
    let T_comp := completeTree 𝒯 i
    IsCompletedTree 𝒯 i T_comp ∧
    T_comp.restrict (𝒯.target i).leaves = some (𝒯.target i) ∧
    T_comp.leaves = 𝒯.taxa ∧
    (∀ a ∈ (𝒯.target i).leaves, ∀ b ∈ (𝒯.target i).leaves,
      T_comp.leafDist a b = (𝒯.target i).leafDist a b) ∧
    (∀ A ∈ selectMCSSequence 𝒯 i,
      let pt := optInsertionPoint 𝒯 i A
      pt.1 ∈ (𝒯.target i).dfsEdges ∧ pt.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ e ∈ (𝒯.target i).dfsEdges, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        insertionObj 𝒯 i A pt.1 pt.2 ≤ insertionObj 𝒯 i A e x) := by
  set seq := selectMCSSequence 𝒯 i; set atts := seq.map (makeAttachment 𝒯 i)
  have hT_bin := 𝒯.all_binary _ (List.getElem_mem i.isLt)
  have hT_u := 𝒯.all_unique _ (List.getElem_mem i.isLt)
  have hT_pos := 𝒯.all_pos _ (List.getElem_mem i.isLt)
  have hp : ∀ A ∈ seq, let a := makeAttachment 𝒯 i A
      a.1 ∈ (𝒯.target i).dfsEdges ∧ a.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < a.2.2.1 ∧
      a.2.2.2.leaves = A ∧ a.2.2.2.UniqueLeaves ∧ a.2.2.2.HasPosBranches ∧
      Disjoint (𝒯.target i).leaves A := fun A hA => by
    obtain ⟨hAne, hAsub, hsup⟩ := selectMCSSequence_nonempty_mem 𝒯 i hA
    have hτ := branchAdjRate_pos (contributingIndices_ne_nil_iff.mpr hsup)
    obtain ⟨hSl, hSu, _, hSpos, hconn⟩ := buildConsensusSubtree_spec hAne hAsub hsup
    obtain ⟨he_m, hx_m, _⟩ := optInsertionPoint_spec 𝒯 i A
    exact ⟨he_m, hx_m, mul_pos hτ hconn, by simp [makeAttachment, scaleTree_leaves, hSl],
      scaleTree_uniqueLeaves _ hSu, scaleTree_hasPosBranches hτ hSpos,
      Finset.disjoint_left.mpr fun _ hxi hxA => (Finset.mem_sdiff.mp (hAsub hxA)).2 hxi⟩
  have hdisj : ∀ a ∈ atts, Disjoint (𝒯.target i).leaves a.2.2.2.leaves := fun _ ha => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha; have h :=
      hp A hA; rw [h.2.2.2.1]; exact h.2.2.2.2.2.2
  have hu : (completeTree 𝒯 i).UniqueLeaves := insertOnOriginalEdges_uniqueLeaves hT_u
    (fun _ ha => by obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha; exact (hp A hA).2.2.2.2.1)
    hdisj (List.pairwise_map.mpr ((selectMCSSequence_pairwise_disjoint 𝒯 i).imp_of_mem
      fun hA hB hd => by rw [(hp _ hA).2.2.2.1, (hp _ hB).2.2.2.1]; exact hd))
  have hnn : (completeTree 𝒯 i).HasNonnegBranches :=
    insertOnOriginalEdges_hasNonnegBranches hT_pos.hasNonnegBranches fun _ ha => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha; have h := hp A hA
      exact ⟨h.2.1, le_of_lt h.2.2.1, h.2.2.2.2.2.1.hasNonnegBranches⟩
  have hleaves : (completeTree 𝒯 i).leaves = 𝒯.taxa := by
    change (insertOnOriginalEdges (𝒯.target i) atts).leaves = 𝒯.taxa
    rw [insertOnOriginalEdges_leaves fun _ ha => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha; exact (hp A hA).1]
    have hfold : atts.foldr (fun a acc => a.2.2.2.leaves ∪ acc) ∅ = seq.foldr (· ∪ ·) ∅ := by
      ext x; rw [mem_foldr_union_iff (fun a : TreePos × ℝ × ℝ × PhyloTree α => a.2.2.2.leaves),
        mem_foldr_union_iff (fun A : Finset α => A)]; simp only [atts, List.mem_map]
      exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, hx⟩ => ⟨A, hA, (hp A hA).2.2.2.1 ▸ hx⟩,
        fun ⟨A, hA, hx⟩ => ⟨_, ⟨A, hA, rfl⟩, (hp A hA).2.2.2.1.symm ▸ hx⟩⟩
    rw [hfold, selectMCSSequence_biUnion]
    exact Finset.union_sdiff_of_subset fun _ hx =>
      mem_leafUnion_iff.mpr ⟨𝒯.target i, List.getElem_mem i.isLt, hx⟩
  have hrest := insertOnOriginalEdges_restrict hT_bin.isProper (fun a ha => (hdisj a ha).symm)
  exact ⟨⟨hu, hnn, hleaves, 𝒯.target i, hrest, PhyloTree.Isomorphic.refl _⟩, hrest, hleaves,
    fun _ ha _ hb => insertOnOriginalEdges_leafDist hT_u hdisj ha hb,
    fun A _ => optInsertionPoint_spec 𝒯 i A⟩

/-- `completeTree` depends only on the target tree and the multiset of trees in `𝒯`. -/
theorem completeTree_perm_invariant [LinearOrder α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} {i₁ : Fin 𝒯₁.trees.length} {i₂ : Fin 𝒯₂.trees.length}
    (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) (htgt : 𝒯₁.trees[i₁] = 𝒯₂.trees[i₂]) :
    completeTree 𝒯₁ i₁ = completeTree 𝒯₂ i₂ := by
  have ht : 𝒯₁.target i₁ = 𝒯₂.target i₂ := htgt
  unfold completeTree; rw [ht, selectMCSSequence_perm_invariant hperm htgt]
  congr 1; apply List.map_congr_left; intro A _; unfold makeAttachment
  rw [buildConsensusSubtree_perm_invariant hperm htgt A,
    branchAdjRate_eq_of_perm hperm htgt A, optInsertionPoint_eq_of_perm hperm htgt A]

/-- **Theorem 4** (`th:unique`, `submission.tex:410-417`): permuting the input tree set `𝒯` yields
a permutation of the completed tree set `𝒯^⊎`. -/
theorem theorem_order_invariance [LinearOrder α]
    {𝒯₁ 𝒯₂ : OverlappingTreeSet α} (hperm : 𝒯₁.trees.Perm 𝒯₂.trees) :
    (completeTreeSet 𝒯₁).Perm (completeTreeSet 𝒯₂) := by
  classical
  let f : PhyloTree α → PhyloTree α := fun T =>
    if h : ∃ i : Fin 𝒯₁.trees.length, 𝒯₁.trees[i] =
      T then completeTree 𝒯₁ (Classical.choose h) else T
  have h1 : completeTreeSet 𝒯₁ = 𝒯₁.trees.map f := List.ext_getElem (by simp [completeTreeSet])
    fun k hk _ => by
      have hk' : k < 𝒯₁.trees.length := by simpa [completeTreeSet] using hk
      have hex : ∃ j : Fin 𝒯₁.trees.length, 𝒯₁.trees[j] = 𝒯₁.trees[k]'hk' := ⟨⟨k, hk'⟩, rfl⟩
      simp only [completeTreeSet, List.getElem_map, List.getElem_finRange, f, hex, ↓reduceDIte]
      exact completeTree_perm_invariant (List.Perm.refl _) (Classical.choose_spec hex).symm
  have h2 : completeTreeSet 𝒯₂ = 𝒯₂.trees.map f := List.ext_getElem (by simp [completeTreeSet])
    fun k hk _ => by
      have hk' : k < 𝒯₂.trees.length := by simpa [completeTreeSet] using hk
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (hperm.symm.subset (List.getElem_mem hk'))
      have hex : ∃ i : Fin 𝒯₁.trees.length, 𝒯₁.trees[i] = 𝒯₂.trees[k]'hk' := ⟨⟨j, hj⟩, hjeq⟩
      simp only [completeTreeSet, List.getElem_map, List.getElem_finRange, f, hex, ↓reduceDIte]
      exact (completeTree_perm_invariant hperm (Classical.choose_spec hex)).symm
  rw [h1, h2]; exact hperm.map f

end MainTheorems

/-! ### Part 6: Non-Degenerate Joint-Hypothesis Witness -/

section Witness

private def witT₁ : PhyloTree ℕ := .node [(1, .leaf 0), (1, .node [(1, .leaf 1), (1, .leaf 2)])]
private def witT₂ : PhyloTree ℕ :=
  .node [(1, .leaf 0), (1, .node [(1, .leaf 1), (1, .node [(1, .leaf 3), (1, .leaf 4)])])]
private def witT₃ : PhyloTree ℕ :=
  .node [(1, .node [(1, .leaf 0), (1, .leaf 1)]), (1, .node [(1, .leaf 2), (1, .leaf 3)])]

private theorem wit_leaves :
    witT₁.leaves = {0, 1, 2} ∧ witT₂.leaves = {0, 1, 3, 4} ∧ witT₃.leaves = {0, 1, 2, 3} := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [leaves_eq]; decide)

private def witnessSet : OverlappingTreeSet ℕ where
  trees := [witT₁, witT₂, witT₃]
  nonempty := by simp
  all_binary := fun _ hT => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> simp only [witT₁, witT₂, witT₃, PhyloTree.isBinary_node_iff,
      PhyloTree.isBinary_leaf, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, and_self]
  all_unique := fun _ hT => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> (rw [uniqueLeaves_eq]; decide)
  all_pos := fun _ hT => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;>
      (simp only [witT₁, witT₂, witT₃, PhyloTree.hasPosBranches_node_iff,
        PhyloTree.hasPosBranches_leaf, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]; norm_num)
  commonLeaves_ge_two := by
    have hcl : commonLeaves [witT₁, witT₂, witT₃] = {0, 1} := by
      ext a; rw [mem_commonLeaves_iff (by simp)]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        wit_leaves.1, wit_leaves.2.1, wit_leaves.2.2, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hcl]; decide

/-- Unconditional non-degenerate joint-hypothesis witness: constructs a 3-tree binary overlapping
tree set with strictly positive branches, `|CL| = 2`, and missing taxa in every tree, witnessing
both Theorem 3 (`theorem_correctness`) and Theorem 4 (`theorem_order_invariance`). -/
theorem overlappingTreeSet_witness :
    ∃ 𝒯₁ 𝒯₂ : OverlappingTreeSet ℕ,
      𝒯₁.trees.length = 3 ∧ 𝒯₁.trees ≠ 𝒯₂.trees ∧ 𝒯₁.trees.Perm 𝒯₂.trees ∧
      (∀ i : Fin 𝒯₁.trees.length, (𝒯₁.missingTaxa i).Nonempty) ∧
      (∀ i : Fin 𝒯₁.trees.length, IsCompletedTree 𝒯₁ i (completeTree 𝒯₁ i)) ∧
      (completeTreeSet 𝒯₁).Perm (completeTreeSet 𝒯₂) := by
  have hperm : ([witT₁, witT₂, witT₃] : List (PhyloTree ℕ)).Perm [witT₃, witT₂, witT₁] :=
    (List.Perm.swap witT₂ witT₁ [witT₃]).trans
      (((List.Perm.swap witT₃ witT₁ []).cons witT₂).trans (List.Perm.swap witT₃ witT₂ [witT₁]))
  let rev : OverlappingTreeSet ℕ :=
    ⟨[witT₃, witT₂, witT₁], by simp,
      fun T hT => witnessSet.all_binary T (hperm.symm.subset hT),
      fun T hT => witnessSet.all_unique T (hperm.symm.subset hT),
      fun T hT => witnessSet.all_pos T (hperm.symm.subset hT), by
        rw [show commonLeaves [witT₃, witT₂, witT₁] = commonLeaves witnessSet.trees by
          ext; rw [mem_commonLeaves_iff (by simp), mem_commonLeaves_iff witnessSet.nonempty]
          exact ⟨fun h T hT => h T (hperm.subset hT), fun h T hT => h T (hperm.symm.subset hT)⟩]
        exact witnessSet.commonLeaves_ge_two⟩
  have hne : witnessSet.trees ≠ rev.trees := fun h => by
    have hEq : witT₁.leaves = witT₃.leaves := by
      simpa [witnessSet, rev] using congrArg (fun l => l.head?.map PhyloTree.leaves) h
    rw [wit_leaves.1, wit_leaves.2.2] at hEq; exact absurd hEq (by decide)
  have hmiss : ∀ i : Fin witnessSet.trees.length, (witnessSet.missingTaxa i).Nonempty := by
    have htax : witnessSet.taxa = {0, 1, 2, 3, 4} := by
      ext a; change a ∈ leafUnion [witT₁, witT₂, witT₃] ↔ _; rw [mem_leafUnion_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        wit_leaves.1, wit_leaves.2.1, wit_leaves.2.2, Finset.mem_insert, Finset.mem_singleton]
      omega
    rintro ⟨k, hk⟩; change (witnessSet.taxa \ (witnessSet.trees[k]).leaves).Nonempty; rw [htax]
    match k, hk with
    | 0, _ => exact ⟨3, by simp [witnessSet, wit_leaves.1]⟩
    | 1, _ => exact ⟨2, by simp [witnessSet, wit_leaves.2.1]⟩
    | 2, _ => exact ⟨4, by simp [witnessSet, wit_leaves.2.2]⟩
    | _ + 3, hk => simp [witnessSet] at hk
  exact ⟨witnessSet, rev, rfl, hne, hperm, hmiss,
    fun i => (theorem_correctness witnessSet i).1, theorem_order_invariance hperm⟩

end Witness

end Papers.arxiv_2604_23984
