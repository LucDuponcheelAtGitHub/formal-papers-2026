module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12125.TwoSuppression
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branch-Vertex Bound on Finite Trees (Section 4.4 and Theorem 1.5)

Formalizes Section 1 and Section 4.4 of Qing Xia, *Curvature-Distortion Numbers of Graphs:
Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`), under standard Lean axioms:

* **Leaf counts and branch skeleton (`leafCount`, `branchSkeleton`)**: for a finite tree `S`
  without degree-2 vertices, `branchSkeleton S := S.induce S.branchVertexSet` is a tree when
  `S.branchVertexSet.Nonempty`, and vertex degrees and complementary loads decompose into leaf
  contributions plus branch-neighbor sums.
* **Branch transition probabilities and side sizes (`branchProb`, `branchReachCard`)**:
  `p(u, v) := w_{uv}^\star / s_u` satisfies `p(u, v) + p(v, u) = 1` and
  characterizes the orientation and tie edges of `branchSkeleton S`.
* **Lemma 4.5**:
  `strong_rooted_load`, proving `2 * m(u | v) ≤ A_{u | v}` whenever `1 / 2 ≤ p(u, v)`, together
  with `A_{u | v} < w_{uv}^\star` when `1 / 2 < p(u, v)` and `w_{uv}^\star = A_{u | v}` when
  `p(u, v) = 1 / 2`.
* **Lemma 4.6**: `terminal_configuration`, classifying the
  maximal-weighted-degree vertices of `branchSkeleton S` into either a unique strict sink or an
  adjacent pair joined by a tie edge.
* **Proposition 4.7, Theorem 1.5, and
  Remark 4.8**: `card_branchVertexSet_le_ceil_llyDistortion_of_no_deg_two`,
  `card_branchVertexSet_le_ceil_llyDistortion`, the strict/non-strict Remark 4.8 terminal bounds,
  and sharpness witnesses on `doubleStar 2 2` and `threeCenterTree 2 1`.

## Source correspondence

Corresponds to Section 1 and Section 4.4
(`\label{subsec:branch-vertices}`, lines 1069–1320) of `arXiv:2609.12125`:

* `leafCount`, `leafCount_def`, `branchSkeleton`, `branchSkeleton_def`, `branchSkeleton_adj`,
  `branchSkeleton_isTree`, `compLoad_eq_leafCount_add_sum_branchSkeleton`.
* `branchProb`, `branchProb_def`, `branchProb_add_symm`,
  `one_half_lt_branchProb_iff`, `branchProb_eq_one_half_iff`, `one_half_le_branchProb_iff`.
* `branchReachCard`, `branchReachCard_def`, `one_le_branchReachCard`, `branchReachCard_add_symm`.
* `\label{lem:strong-rooted-load}`, `\label{eq:strong-rooted-load}`: `strong_rooted_load`.
* `\label{lem:terminal-configuration}`: `terminal_configuration`.
* `\label{prop:branch-reduced}`: `card_branchVertexSet_le_ceil_llyDistortion_of_no_deg_two`,
  `card_branchVertexFinset_le_ceil_llyDistortion_of_no_deg_two`.
* `\label{thm:branch-intro}`: `card_branchVertexSet_le_ceil_llyDistortion`,
  `card_branchVertexFinset_le_ceil_llyDistortion`.
* Remark 4.8: `branchVertexSet_ncard_sub_one_lt_llyDistortion_of_unique_max`,
  `branchVertexSet_ncard_le_llyDistortion_of_tie_edge`, `doubleStar_two_two_branch_sharpness`,
  `threeCenterTree_two_one_branch_sharpness`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. Leaf Counts, Branch Skeleton, and Load Decomposition -/

section LeafCountAndSkeleton

variable {V : Type*}

/-- Number of leaf neighbors `ℓ_T(v) := |N_T(v) ∩ L(T)|` of `v` in a locally finite graph `T`. -/
noncomputable def leafCount (T : SimpleGraph V) [T.LocallyFinite] (v : V) : ℕ :=
  (@Finset.filter V T.IsLeaf (Classical.decPred _) (T.neighborFinset v)).card

lemma leafCount_def (T : SimpleGraph V) [T.LocallyFinite] (v : V) :
    leafCount T v =
      (@Finset.filter V T.IsLeaf (Classical.decPred _) (T.neighborFinset v)).card := by rfl

lemma leafCount_eq_card_filter (T : SimpleGraph V) [T.LocallyFinite] [DecidablePred T.IsLeaf]
    (v : V) : leafCount T v = ((T.neighborFinset v).filter T.IsLeaf).card := by
  rw [leafCount_def]; congr 1; ext z; simp

lemma leafCount_eq_ncard_leafNeighbors (T : SimpleGraph V) [T.LocallyFinite] (v : V) :
    leafCount T v = (T.leafNeighbors v).ncard := by
  classical
  have hcoe :
      ((@Finset.filter V T.IsLeaf (Classical.decPred _) (T.neighborFinset v) : Finset V) :
        Set V) = T.leafNeighbors v := by
    ext z; simp [mem_leafNeighbors_iff]
  rw [leafCount_def, ← Set.ncard_coe_finset, hcoe]

lemma leafCount_eq_ncard (T : SimpleGraph V) [T.LocallyFinite] (v : V) :
    leafCount T v = (T.neighborSet v ∩ T.leafSet).ncard :=
  leafCount_eq_ncard_leafNeighbors T v

/-- The **branch skeleton** `H` of `S`: the subgraph induced on `S.branchVertexSet`. -/
def branchSkeleton (S : SimpleGraph V) : SimpleGraph S.branchVertexSet :=
  S.induce S.branchVertexSet

lemma branchSkeleton_def (S : SimpleGraph V) :
    branchSkeleton S = S.induce S.branchVertexSet := by rfl

@[simp, grind =] lemma branchSkeleton_adj (S : SimpleGraph V) (u v : S.branchVertexSet) :
    (branchSkeleton S).Adj u v ↔ S.Adj u.1 v.1 := Iff.rfl

/-- Local finiteness of `branchSkeleton S` inherited from `S.LocallyFinite`. -/
noncomputable instance instLocallyFiniteBranchSkeleton (S : SimpleGraph V) [S.LocallyFinite] :
    (branchSkeleton S).LocallyFinite := by
  classical
  intro u
  have hsub : (branchSkeleton S).neighborSet u = Subtype.val ⁻¹' (S.neighborSet u.1) :=
    Set.ext fun _ ↦ branchSkeleton_adj S u _
  rw [hsub]
  exact ((Set.toFinite (S.neighborSet u.1)).preimage Subtype.val_injective.injOn).fintype

private lemma isNonLeaf_of_mem_support_of_isPath {S : SimpleGraph V} :
    ∀ {a b : V} (p : S.Walk a b), p.IsPath →
      ∀ {z : V}, z ∈ p.support → z ≠ a → z ≠ b → S.IsNonLeaf z
  | _, _, .nil, _, z, hz, hza, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hz; exact (hza hz).elim
  | a, b, .cons (v := m) ham q, hp, z, hz, hza, hzb => by
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact (hza rfl).elim
    · rcases eq_or_ne z m with rfl | hzm
      · cases q with
        | nil => exact (hzb rfl).elim
        | @cons _ w _ hmw q' =>
          have haw : a ≠ w := by
            have hnd := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
            exact fun heq ↦ hnd.1.2 (heq ▸ Walk.start_mem_support q')
          exact ⟨a, ham.symm, w, hmw, haw⟩
      · exact isNonLeaf_of_mem_support_of_isPath q hp.of_cons hz hzm hzb

private def liftWalkToBranchSkeleton {S : SimpleGraph V} :
    ∀ {a b : V} (p : S.Walk a b), (∀ z ∈ p.support, z ∈ S.branchVertexSet) →
      ∀ ha : a ∈ S.branchVertexSet, ∀ hb : b ∈ S.branchVertexSet,
      (branchSkeleton S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons ham q, hmem, ha, hb =>
    have hm : _ ∈ S.branchVertexSet := hmem _ (by simp)
    Walk.cons ((branchSkeleton_adj S ⟨_, ha⟩ ⟨_, hm⟩).2 ham)
      (liftWalkToBranchSkeleton q (fun z hz ↦ hmem z (by simp [hz])) hm hb)

/-- If `S` is a locally finite tree with no degree-2 vertices and at least one branch vertex,
then `branchSkeleton S` is a tree. -/
theorem branchSkeleton_isTree {S : SimpleGraph V} [S.LocallyFinite] (hS : S.IsTree)
    (hno : ∀ v : V, S.degree v ≠ 2) (hne : S.branchVertexSet.Nonempty) :
    (branchSkeleton S).IsTree := by
  have hconn : (branchSkeleton S).Connected := by
    have : Nonempty S.branchVertexSet := hne.to_subtype
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p, hp⟩ := (hS.connected u.1 v.1).exists_isPath
    have hmem : ∀ z ∈ p.support, z ∈ S.branchVertexSet := by
      intro z hz
      by_cases hzu : z = u.1
      · exact hzu ▸ u.2
      · by_cases hzv : z = v.1
        · exact hzv ▸ v.2
        · have h2 : 2 ≤ S.degree z := isNonLeaf_iff_two_le_degree.1
            (isNonLeaf_of_mem_support_of_isPath p hp hz hzu hzv)
          have hne2 := hno z
          rw [mem_branchVertexSet_iff, isBranchVertex_iff_three_le_degree]; omega
    exact ⟨liftWalkToBranchSkeleton p hmem u.2 v.2⟩
  exact ⟨hconn, hS.isAcyclic.comap (Embedding.induce (G := S) S.branchVertexSet).toHom
    (Embedding.induce (G := S) S.branchVertexSet).injective⟩

private lemma adj_mem_leaf_or_branch {S : SimpleGraph V} [S.LocallyFinite]
    (hno : ∀ w : V, S.degree w ≠ 2) {u z : V} (huz : S.Adj u z) :
    S.IsLeaf z ∨ S.IsBranchVertex z := by
  have hpos : 0 < S.degree z := by
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨u, (S.mem_neighborFinset z u).2 huz.symm⟩
  have hne2 := hno z
  rcases Nat.lt_trichotomy (S.degree z) 2 with hlt | heq | hgt
  · exact Or.inl (isLeaf_iff_degree_eq_one.2 (by omega))
  · exact (hne2 heq).elim
  · exact Or.inr (isBranchVertex_iff_three_le_degree.2 hgt)

private lemma neighborFinset_branchSkeleton_map {S : SimpleGraph V} [S.LocallyFinite]
    [DecidablePred S.IsBranchVertex] (u : S.branchVertexSet) :
    ((branchSkeleton S).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (S.neighborFinset u.1).filter S.IsBranchVertex := by
  ext z
  simp only [Finset.mem_map, mem_neighborFinset, branchSkeleton_adj, Function.Embedding.coeFn_mk,
    Finset.mem_filter]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ ⟨hwz ▸ hw, hwz ▸ w.2⟩, fun ⟨huz, hz⟩ ↦ ⟨⟨z, hz⟩, huz, rfl⟩⟩

private lemma neighborFinset_partition_leaf_branch {S : SimpleGraph V} [S.LocallyFinite]
    [DecidableEq V] [DecidablePred S.IsLeaf] [DecidablePred S.IsBranchVertex]
    (hno : ∀ w : V, S.degree w ≠ 2) (u : V) :
    ((S.neighborFinset u).filter S.IsLeaf ∪
        (S.neighborFinset u).filter S.IsBranchVertex = S.neighborFinset u) ∧
      Disjoint ((S.neighborFinset u).filter S.IsLeaf)
        ((S.neighborFinset u).filter S.IsBranchVertex) := by
  refine ⟨Finset.ext fun z ↦ ?_, Finset.disjoint_left.2 fun z h1 h2 ↦
    (Finset.mem_filter.1 h2).2.not_isLeaf (Finset.mem_filter.1 h1).2⟩
  simp only [Finset.mem_union, Finset.mem_filter]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ ?_⟩
  rcases adj_mem_leaf_or_branch hno ((S.mem_neighborFinset u z).1 hz) with hl | hb
  · exact Or.inl ⟨hz, hl⟩
  · exact Or.inr ⟨hz, hb⟩

/-- Degree decomposition at a branch vertex in a tree without degree-2 vertices:
`d_S(u) = ℓ_S(u) + d_H(u)`. -/
theorem degree_eq_leafCount_add_degree_branchSkeleton {S : SimpleGraph V} [S.LocallyFinite]
    (hno : ∀ w : V, S.degree w ≠ 2) (u : S.branchVertexSet) :
    S.degree u.1 = leafCount S u.1 + (branchSkeleton S).degree u := by
  classical
  obtain ⟨hpart, hdisj⟩ := neighborFinset_partition_leaf_branch hno u.1
  have hcard : S.degree u.1 =
      ((S.neighborFinset u.1).filter S.IsLeaf).card +
        ((S.neighborFinset u.1).filter S.IsBranchVertex).card := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj, hpart]
  rw [hcard, ← leafCount_eq_card_filter, ← neighborFinset_branchSkeleton_map,
    Finset.card_map, card_neighborFinset_eq_degree]

/-- Leaf-sum decomposition of weighted degree at a branch vertex for any edge weight assigning `1`
to pendant edges. -/
theorem edgeWeightedDegree_eq_leafCount_add_sum_branchSkeleton {S : SimpleGraph V}
    [S.LocallyFinite] (hno : ∀ w : V, S.degree w ≠ 2) {w : S.edgeSet → ℝ}
    (hp : ∀ e : S.edgeSet, IsPendantEdge S e → w e = 1) (u : S.branchVertexSet) :
    S.edgeWeightedDegree w u.1 =
      (leafCount S u.1 : ℝ) +
        ∑ z ∈ (branchSkeleton S).neighborFinset u, S.edgeWeightFun w u.1 z.1 := by
  classical
  obtain ⟨hpart, hdisj⟩ := neighborFinset_partition_leaf_branch hno u.1
  rw [edgeWeightedDegree_def, ← hpart, Finset.sum_union hdisj]
  have hleaf : ∑ z ∈ (S.neighborFinset u.1).filter S.IsLeaf, S.edgeWeightFun w u.1 z =
      (leafCount S u.1 : ℝ) := by
    have h1 : ∀ z ∈ (S.neighborFinset u.1).filter S.IsLeaf, S.edgeWeightFun w u.1 z = 1 := by
      intro z hz; rw [Finset.mem_filter, mem_neighborFinset] at hz
      rw [S.edgeWeightFun_of_adj w hz.1]
      exact hp ⟨s(u.1, z), hz.1⟩ ((isPendantEdge_mk_iff S hz.1).2 (Or.inr hz.2))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      leafCount_eq_card_filter]
  have hbr : ∑ z ∈ (S.neighborFinset u.1).filter S.IsBranchVertex, S.edgeWeightFun w u.1 z =
      ∑ z ∈ (branchSkeleton S).neighborFinset u, S.edgeWeightFun w u.1 z.1 := by
    rw [← neighborFinset_branchSkeleton_map, Finset.sum_map]; rfl
  rw [hleaf, hbr]

/-- Leaf-sum decomposition of complementary edge load `A_{u | v}` along a branch edge `u ~ v`. -/
theorem compLoad_eq_leafCount_add_sum_branchSkeleton {S : SimpleGraph V} [S.LocallyFinite]
    [DecidableEq V] (hno : ∀ w : V, S.degree w ≠ 2) {w : S.edgeSet → ℝ}
    (hp : ∀ e : S.edgeSet, IsPendantEdge S e → w e = 1) {u v : S.branchVertexSet}
    (huv : (branchSkeleton S).Adj u v) :
    compLoad S w u.1 v.1 =
      (leafCount S u.1 : ℝ) +
        ∑ z ∈ ((branchSkeleton S).neighborFinset u).erase v, S.edgeWeightFun w u.1 z.1 := by
  rw [compLoad_def, edgeWeightedDegree_eq_leafCount_add_sum_branchSkeleton hno hp u,
    ← Finset.add_sum_erase _ _ (((branchSkeleton S).mem_neighborFinset u v).2 huv)]
  ring

end LeafCountAndSkeleton

/-! ### 2. Branch Transition Probabilities and Side Cardinalities -/

section BranchProbAndReach

variable {V : Type*}

/-- Branch-skeleton transition probability `p(u, v) := w_{uv}^\star / s_u`. -/
noncomputable def branchProb {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (u v : S.branchVertexSet) : ℝ :=
  S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1 /
    S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1

lemma branchProb_def {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (u v : S.branchVertexSet) :
    branchProb hS u v =
      S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1 /
        S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 := by rfl

private lemma edgeWeightedDegree_pos_of_branchVertex {S : SimpleGraph V} [Finite V]
    [S.LocallyFinite] (hS : S.IsTree) (u : S.branchVertexSet) :
    0 < S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 := by
  have hdeg : 0 < S.degree u.1 := by
    have h3 : 3 ≤ S.degree u.1 := isBranchVertex_iff_three_le_degree.1 u.2; omega
  exact S.edgeWeightedDegree_pos_of_degree_pos (isPosEdgeSetWeight_canonicalTreeWeight hS) hdeg

lemma branchProb_eq_div_add_compLoad {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (u v : S.branchVertexSet) :
    branchProb hS u v =
      S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1 /
        (S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1 +
          compLoad S (canonicalTreeWeight S hS) u.1 v.1) := by
  rw [branchProb_def, compLoad_def, add_sub_cancel]

private lemma isNonPendantEdge_of_branchSkeleton_adj {S : SimpleGraph V} {u v : S.branchVertexSet}
    (huv : (branchSkeleton S).Adj u v) : IsNonPendantEdge S ⟨s(u.1, v.1), huv⟩ :=
  (isNonPendantEdge_mk_iff S huv).2 ⟨u.2.not_isLeaf, v.2.not_isLeaf⟩

lemma branchProb_eq_div_sum_weightedDegree {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) {u v : S.branchVertexSet} (huv : (branchSkeleton S).Adj u v) :
    branchProb hS u v =
      S.edgeWeightedDegree (canonicalTreeWeight S hS) v.1 /
        (S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 +
          S.edgeWeightedDegree (canonicalTreeWeight S hS) v.1) := by
  have huv' : S.Adj u.1 v.1 := huv
  have hzero : S.weightedLinLuYau (canonicalTreeWeight S hS) u.1 v.1 = 0 := by
    simpa [S.edgeWeightedLinLuYau_mk (canonicalTreeWeight S hS) huv'] using
      edgeWeightedLinLuYau_canonicalTreeWeight_of_isNonPendantEdge hS
        (isNonPendantEdge_of_branchSkeleton_adj huv)
  have hharm := harmonic_edge_eq_of_zero_curvature (isPosEdgeSetWeight_canonicalTreeWeight hS)
    (S.isTreeLikeEdge_of_isAcyclic hS.isAcyclic huv') hzero
  have hdu := edgeWeightedDegree_pos_of_branchVertex hS u
  have hdv := edgeWeightedDegree_pos_of_branchVertex hS v
  rw [branchProb_def, hharm]; field_simp [hdu.ne', (add_pos hdu hdv).ne']

/-- **Equation `\label{eq:p-sum-one}`**: along any branch edge `u ~ v`,
`p(u, v) + p(v, u) = 1`. -/
theorem branchProb_add_symm {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) {u v : S.branchVertexSet} (huv : (branchSkeleton S).Adj u v) :
    branchProb hS u v + branchProb hS v u = 1 := by
  have hdu := edgeWeightedDegree_pos_of_branchVertex hS u
  have hdv := edgeWeightedDegree_pos_of_branchVertex hS v
  rw [branchProb_eq_div_sum_weightedDegree hS huv,
    branchProb_eq_div_sum_weightedDegree hS huv.symm]
  field_simp [(add_pos hdu hdv).ne', (add_pos hdv hdu).ne']; ring

/-- Branch edge `u ~ v` satisfies `1 / 2 < p(u, v)` iff `s_u < s_v` (oriented toward `v`). -/
theorem one_half_lt_branchProb_iff {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) {u v : S.branchVertexSet} (huv : (branchSkeleton S).Adj u v) :
    1 / 2 < branchProb hS u v ↔
      S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 <
        S.edgeWeightedDegree (canonicalTreeWeight S hS) v.1 := by
  have hdu := edgeWeightedDegree_pos_of_branchVertex hS u
  have hdv := edgeWeightedDegree_pos_of_branchVertex hS v
  rw [branchProb_eq_div_sum_weightedDegree hS huv, div_lt_div_iff₀ two_pos (add_pos hdu hdv)]
  constructor <;> intro h <;> linarith

/-- A branch edge `u ~ v` has `p(u, v) = 1 / 2` iff `s_u = s_v` (tie edge). -/
theorem branchProb_eq_one_half_iff {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) {u v : S.branchVertexSet} (huv : (branchSkeleton S).Adj u v) :
    branchProb hS u v = 1 / 2 ↔
      S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 =
        S.edgeWeightedDegree (canonicalTreeWeight S hS) v.1 := by
  have hdu := edgeWeightedDegree_pos_of_branchVertex hS u
  have hdv := edgeWeightedDegree_pos_of_branchVertex hS v
  rw [branchProb_eq_div_sum_weightedDegree hS huv,
    div_eq_div_iff (add_pos hdu hdv).ne' two_ne_zero]
  constructor <;> intro h <;> linarith

/-- A branch edge `u ~ v` has `1 / 2 ≤ p(u, v)` iff `s_u ≤ s_v`. -/
theorem one_half_le_branchProb_iff {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) {u v : S.branchVertexSet} (huv : (branchSkeleton S).Adj u v) :
    1 / 2 ≤ branchProb hS u v ↔
      S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 ≤
        S.edgeWeightedDegree (canonicalTreeWeight S hS) v.1 := by
  have hdu := edgeWeightedDegree_pos_of_branchVertex hS u
  have hdv := edgeWeightedDegree_pos_of_branchVertex hS v
  rw [branchProb_eq_div_sum_weightedDegree hS huv, div_le_div_iff₀ two_pos (add_pos hdu hdv)]
  constructor <;> intro h <;> linarith

lemma one_half_lt_branchProb_iff_compLoad {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (u v : S.branchVertexSet) :
    1 / 2 < branchProb hS u v ↔
      compLoad S (canonicalTreeWeight S hS) u.1 v.1 <
        S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1 := by
  rw [branchProb_def, lt_div_iff₀ (edgeWeightedDegree_pos_of_branchVertex hS u), compLoad_def]
  constructor <;> intro h <;> linarith

lemma branchProb_eq_one_half_iff_compLoad {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (u v : S.branchVertexSet) :
    branchProb hS u v = 1 / 2 ↔
      S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1 =
        compLoad S (canonicalTreeWeight S hS) u.1 v.1 := by
  rw [branchProb_def, div_eq_iff (edgeWeightedDegree_pos_of_branchVertex hS u).ne', compLoad_def]
  constructor <;> intro h <;> linarith

lemma one_half_le_branchProb_iff_compLoad {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (u v : S.branchVertexSet) :
    1 / 2 ≤ branchProb hS u v ↔
      compLoad S (canonicalTreeWeight S hS) u.1 v.1 ≤
        S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1 := by
  rw [branchProb_def, le_div_iff₀ (edgeWeightedDegree_pos_of_branchVertex hS u), compLoad_def]
  constructor <;> intro h <;> linarith

/-- Number of branch vertices `m(u | v) := |V(H_{u|v})|` on the `u`-side of `u ~ v` in
`branchSkeleton S`. -/
noncomputable def branchReachCard (S : SimpleGraph V) (u v : S.branchVertexSet) : ℕ :=
  ((branchSkeleton S).bridgeReachSet u v).ncard

lemma branchReachCard_def (S : SimpleGraph V) (u v : S.branchVertexSet) :
    branchReachCard S u v = ((branchSkeleton S).bridgeReachSet u v).ncard := by rfl

/-- On a finite graph, every branch-skeleton bridge side contains at least `u` itself, so
`1 ≤ m(u | v)`. -/
theorem one_le_branchReachCard {S : SimpleGraph V} [Finite V] (u v : S.branchVertexSet) :
    1 ≤ branchReachCard S u v := by
  rw [branchReachCard_def]
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨u, (branchSkeleton S).self_mem_bridgeReachSet u v⟩

/-- Along any edge `u ~ v` of `branchSkeleton S`, `m(u | v) + m(v | u) = |B(S)|`. -/
theorem branchReachCard_add_symm {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (hno : ∀ w : V, S.degree w ≠ 2) {u v : S.branchVertexSet}
    (huv : (branchSkeleton S).Adj u v) :
    branchReachCard S u v + branchReachCard S v u = S.branchVertexSet.ncard := by
  have := Fintype.ofFinite S.branchVertexSet
  have hH := branchSkeleton_isTree hS hno ⟨u.1, u.2⟩
  rw [branchReachCard_def, branchReachCard_def, hH.ncard_bridgeReachSet_add_swap huv,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma sum_ncard_bridgeReachSet_branchSkeleton {S : SimpleGraph V} [Finite V]
    [S.LocallyFinite] (hS : S.IsTree) (hno : ∀ w : V, S.degree w ≠ 2)
    (r : S.branchVertexSet) :
    1 + ∑ u ∈ (branchSkeleton S).neighborFinset r, branchReachCard S u r =
      S.branchVertexSet.ncard := by
  let nbr := (branchSkeleton S).neighborFinset r
  have hH := branchSkeleton_isTree hS hno ⟨r.1, r.2⟩
  classical
  let hF : Fintype S.branchVertexSet := Fintype.ofFinite S.branchVertexSet
  let hD : DecidableRel (branchSkeleton S).Adj := Classical.decRel _
  have htot := @IsTree.sum_ncard_bridgeReachSet_neighborFinset
    S.branchVertexSet (branchSkeleton S) hF hD hH r
  rw [← @Nat.card_eq_fintype_card S.branchVertexSet hF, Nat.card_coe_set_eq] at htot
  change 1 + ∑ u ∈ nbr, ((branchSkeleton S).bridgeReachSet u r).ncard = S.branchVertexSet.ncard
  rw [← htot]
  refine congrArg (1 + ·) (Finset.sum_congr (Finset.ext fun u ↦ ?_) fun _ _ ↦ rfl)
  simp only [nbr, mem_neighborFinset, branchSkeleton_adj]

private lemma branchReachCard_eq_one_add_sum {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    [DecidableEq V] (hS : S.IsTree) (hno : ∀ w : V, S.degree w ≠ 2) {u v : S.branchVertexSet}
    (huv : (branchSkeleton S).Adj u v) :
    branchReachCard S u v =
      1 + ∑ z ∈ ((branchSkeleton S).neighborFinset u).erase v, branchReachCard S z u := by
  classical
  have hH := branchSkeleton_isTree hS hno ⟨u.1, u.2⟩
  let H := branchSkeleton S
  let f : S.branchVertexSet → Finset S.branchVertexSet :=
    fun z ↦ (Set.toFinite (H.bridgeReachSet z u)).toFinset
  let fuv : Finset S.branchVertexSet := (Set.toFinite (H.bridgeReachSet u v)).toFinset
  have hdisj : Set.PairwiseDisjoint
      (((H.neighborFinset u).erase v : Finset S.branchVertexSet) : Set S.branchVertexSet) f := by
    intro z₁ hz₁ z₂ hz₂ hne; rw [Function.onFun, ← Finset.disjoint_coe]
    have hz₁' : H.Adj u z₁ := (H.mem_neighborFinset u z₁).1 (Finset.mem_of_mem_erase hz₁)
    have hz₂' : H.Adj u z₂ := (H.mem_neighborFinset u z₂).1 (Finset.mem_of_mem_erase hz₂)
    simpa [f] using hH.pairwise_disjoint_bridgeReachSet_neighborSet u
      (i := ⟨z₁, hz₁'⟩) (j := ⟨z₂, hz₂'⟩) (fun h ↦ hne (congrArg Subtype.val h))
  have hunion :
      (((H.neighborFinset u).erase v).biUnion f : Finset S.branchVertexSet) = fuv.erase u := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset, f, fuv,
      Set.Finite.mem_toFinset]
    have hmem_iff := Set.ext_iff.1 (hH.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff huv) w
    simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet,
      Set.mem_singleton_iff] at hmem_iff
    constructor
    · rintro ⟨z, ⟨hzv, huz⟩, hwz⟩
      exact ⟨fun h ↦ (hH.isBridge_of_adj huz).notMem_bridgeReachSet_swap (h ▸ hwz),
        hmem_iff.2 (Or.inr ⟨z, ⟨huz, hzv⟩, hwz⟩)⟩
    · rintro ⟨hwu, hwuv⟩
      rcases hmem_iff.1 hwuv with rfl | ⟨z, ⟨huz, hzv⟩, hwz⟩
      · exact (hwu rfl).elim
      · exact ⟨z, ⟨hzv, huz⟩, hwz⟩
  have hcard : (H.bridgeReachSet u v).ncard =
      1 + (((H.neighborFinset u).erase v).biUnion f).card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      show (Set.toFinite (H.bridgeReachSet u v)).toFinset = fuv from rfl, hunion,
      ← Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 (H.self_mem_bridgeReachSet u v)),
      add_comm]
  rw [branchReachCard_def, hcard, Finset.card_biUnion hdisj]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [branchReachCard_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

end BranchProbAndReach

/-! ### 3. Strong Rooted Load Estimate (Lemma 4.5) -/

section StrongRootedLoad

variable {V : Type*}

private lemma branchProb_add_lt_one_of_ne {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (u : S.branchVertexSet) {v z : S.branchVertexSet} (huv : (branchSkeleton S).Adj u v)
    (huz : (branchSkeleton S).Adj u z) (hzv : z ≠ v) (hS : S.IsTree) :
    branchProb hS u v + branchProb hS u z < 1 := by
  classical
  set w := canonicalTreeWeight S hS
  have hpos := isPosEdgeSetWeight_canonicalTreeWeight hS
  have hv_ne_z : v.1 ≠ z.1 := fun h ↦ hzv (Subtype.ext h.symm)
  have h3 : 3 ≤ (S.neighborFinset u.1).card := by
    rw [card_neighborFinset_eq_degree]; exact isBranchVertex_iff_three_le_degree.1 u.2
  have h2 : ({v.1, z.1} : Finset V).card = 2 := Finset.card_pair hv_ne_z
  have hsdiff_ne : (S.neighborFinset u.1 \ {v.1, z.1}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp); omega
  obtain ⟨y, hy⟩ := hsdiff_ne
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hy
  have hy_sub : insert y ({v.1, z.1} : Finset V) ⊆ S.neighborFinset u.1 := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with hay | hav | haz
    · rw [hay]; exact (S.mem_neighborFinset u.1 y).2 hy.1
    · rw [hav]; exact (S.mem_neighborFinset u.1 v.1).2 huv
    · rw [haz]; exact (S.mem_neighborFinset u.1 z.1).2 huz
  have htriple_le :
      S.edgeWeightFun w u.1 y + (S.edgeWeightFun w u.1 v.1 + S.edgeWeightFun w u.1 z.1) ≤
        S.edgeWeightedDegree w u.1 := by
    rw [edgeWeightedDegree_def, ← Finset.sum_pair hv_ne_z,
      ← Finset.sum_insert (by simp [hy.2.1, hy.2.2])]
    exact Finset.sum_le_sum_of_subset_of_nonneg hy_sub
      (fun _ _ _ ↦ S.edgeWeightFun_nonneg hpos u.1 _)
  have hy_pos : 0 < S.edgeWeightFun w u.1 y := S.edgeWeightFun_pos hpos hy.1
  rw [branchProb_def, branchProb_def, ← add_div,
    div_lt_one (edgeWeightedDegree_pos_of_branchVertex hS u)]
  linarith

private lemma one_half_lt_branchProb_child {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) {u v z : S.branchVertexSet} (huv : (branchSkeleton S).Adj u v)
    (huz : (branchSkeleton S).Adj u z) (hzv : z ≠ v) (hp : 1 / 2 ≤ branchProb hS u v) :
    1 / 2 < branchProb hS z u := by
  have hsum_lt := branchProb_add_lt_one_of_ne u huv huz hzv hS
  have h1 : branchProb hS u z + branchProb hS z u = 1 := branchProb_add_symm hS huz
  linarith

private lemma strong_rooted_load_aux {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (hno : ∀ w : V, S.degree w ≠ 2) :
    ∀ m : ℕ, ∀ u v : S.branchVertexSet,
      (branchSkeleton S).Adj u v →
      1 / 2 ≤ branchProb hS u v →
      branchReachCard S u v = m →
      2 * (m : ℝ) ≤ compLoad S (canonicalTreeWeight S hS) u.1 v.1 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v huv hp hm
    set w := canonicalTreeWeight S hS
    set W : ℝ := S.edgeWeightFun w u.1 v.1
    set A : ℝ := compLoad S w u.1 v.1
    have hW_ge_A : A ≤ W := (one_half_le_branchProb_iff_compLoad hS u v).1 hp
    have hp_pend : ∀ e : S.edgeSet, IsPendantEdge S e → w e = 1 :=
      fun e he ↦ canonicalTreeWeight_of_isPendantEdge hS he
    have hA_eq := compLoad_eq_leafCount_add_sum_branchSkeleton hno hp_pend huv
    have hm_decomp := branchReachCard_eq_one_add_sum hS hno huv
    rw [hm] at hm_decomp
    let N' := ((branchSkeleton S).neighborFinset u).erase v
    by_cases hN'_empty : N' = ∅
    · have hm1 : m = 1 := by
        have hsum0 : ∑ z ∈ N', branchReachCard S z u = 0 := by rw [hN'_empty, Finset.sum_empty]
        change m = 1 + ∑ z ∈ N', branchReachCard S z u at hm_decomp; omega
      have hdegH : (branchSkeleton S).degree u = 1 := by
        rw [← card_neighborFinset_eq_degree,
          ← Finset.card_erase_add_one (((branchSkeleton S).mem_neighborFinset u v).2 huv)]
        change N'.card + 1 = 1; rw [hN'_empty, Finset.card_empty]
      have hdegS : 3 ≤ S.degree u.1 := isBranchVertex_iff_three_le_degree.1 u.2
      have hdeg_eq := degree_eq_leafCount_add_degree_branchSkeleton hno u
      have hsum0 : ∑ z ∈ N', S.edgeWeightFun w u.1 z.1 = 0 := by rw [hN'_empty, Finset.sum_empty]
      change A = (leafCount S u.1 : ℝ) + ∑ z ∈ N', S.edgeWeightFun w u.1 z.1 at hA_eq
      rw [hA_eq, hsum0, add_zero, hm1]
      exact_mod_cast (by omega : 2 * 1 ≤ leafCount S u.1)
    · have hN'_ne : N'.Nonempty := Finset.nonempty_iff_ne_empty.2 hN'_empty
      have hchild : ∀ z ∈ N',
          2 * (branchReachCard S z u : ℝ) ≤ compLoad S w z.1 u.1 ∧
          compLoad S w z.1 u.1 < S.edgeWeightFun w u.1 z.1 ∧
          2 < S.edgeWeightFun w u.1 z.1 := by
        intro z hz
        have huz : (branchSkeleton S).Adj u z :=
          ((branchSkeleton S).mem_neighborFinset u z).1 (Finset.mem_of_mem_erase hz)
        have hp_z := one_half_lt_branchProb_child hS huv huz (Finset.ne_of_mem_erase hz) hp
        have hm_z_lt : branchReachCard S z u < m := by
          have hle := Finset.single_le_sum (f := fun z' ↦ branchReachCard S z' u)
            (fun _ _ ↦ Nat.zero_le _) hz
          change m = 1 + ∑ z' ∈ N', branchReachCard S z' u at hm_decomp; omega
        have hA_z := ih (branchReachCard S z u) hm_z_lt z u huz.symm hp_z.le rfl
        have hlt_z := (one_half_lt_branchProb_iff_compLoad hS z u).1 hp_z
        rw [S.edgeWeightFun_symm w z.1 u.1] at hlt_z
        have hm_z_real : (1 : ℝ) ≤ branchReachCard S z u :=
          Nat.one_le_cast.2 (one_le_branchReachCard z u)
        exact ⟨hA_z, hlt_z, by linarith⟩
      have hdelta_gt_one : ∀ z ∈ N', ∀ Rz : ℝ, 1 ≤ Rz →
          compLoad S w u.1 z.1 = W + Rz → W ≥ S.edgeWeightFun w u.1 z.1 + Rz →
          compLoad S w z.1 u.1 + 1 < S.edgeWeightFun w u.1 z.1 := by
        intro z hz Rz hRz hB_eq hW_ge
        have huz : (branchSkeleton S).Adj u z :=
          ((branchSkeleton S).mem_neighborFinset u z).1 (Finset.mem_of_mem_erase hz)
        obtain ⟨_, _, hwz_gt2⟩ := hchild z hz
        set wz := S.edgeWeightFun w u.1 z.1
        set Az := compLoad S w z.1 u.1
        set Bz := compLoad S w u.1 z.1
        have huz' : S.Adj u.1 z.1 := huz
        have hzero : S.weightedLinLuYau (canonicalTreeWeight S hS) u.1 z.1 = 0 := by
          simpa [S.edgeWeightedLinLuYau_mk (canonicalTreeWeight S hS) huz'] using
            edgeWeightedLinLuYau_canonicalTreeWeight_of_isNonPendantEdge hS
              (isNonPendantEdge_of_branchSkeleton_adj huz)
        have hsq : wz ^ 2 = Bz * Az := by
          have heq := (S.weightedLinLuYau_eq_zero_iff_of_isTreeLikeEdge
            (isPosEdgeSetWeight_canonicalTreeWeight hS)
            (S.isTreeLikeEdge_of_isAcyclic hS.isAcyclic huz')).1 hzero
          have h1 : S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 - wz = Bz := by
            simp [Bz, wz, w, compLoad_def]
          have h2 : S.edgeWeightedDegree (canonicalTreeWeight S hS) z.1 - wz = Az := by
            simp [Az, wz, w, compLoad_def, S.edgeWeightFun_symm]
          rw [h1, h2] at heq; exact heq.symm
        set qz := Bz - wz
        have hqz2 : 2 ≤ qz := by linarith
        have hprod : (wz - 1) * (qz - 1) > 1 := by nlinarith
        have hmult : (wz - Az) * (wz + qz) = wz * qz := by
          have hBz_eq : Bz = wz + qz := by linarith
          have : Bz * Az = wz ^ 2 := hsq.symm; rw [hBz_eq] at this; linarith
        have h1_lt : 1 < wz - Az := lt_of_mul_lt_mul_left
          (by linarith : (wz + qz) * 1 < (wz + qz) * (wz - Az)) (by linarith : 0 ≤ wz + qz)
        linarith
      by_cases hl2 : 2 ≤ leafCount S u.1
      · have hsum_le : 2 * ∑ z ∈ N', (branchReachCard S z u : ℝ) ≤
            ∑ z ∈ N', S.edgeWeightFun w u.1 z.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z hz ↦ ?_
          obtain ⟨hAz, hlt_z, _⟩ := hchild z hz; linarith
        have hl2_real : (2 : ℝ) ≤ (leafCount S u.1 : ℝ) := by exact_mod_cast hl2
        have hm_real : (m : ℝ) = 1 + ∑ z ∈ N', (branchReachCard S z u : ℝ) := by
          exact_mod_cast hm_decomp
        change A = (leafCount S u.1 : ℝ) + ∑ z ∈ N', S.edgeWeightFun w u.1 z.1 at hA_eq
        rw [hA_eq]; linarith
      · have hdeg_eq := degree_eq_leafCount_add_degree_branchSkeleton hno u
        have hdegS : 3 ≤ S.degree u.1 := isBranchVertex_iff_three_le_degree.1 u.2
        have hcard : N'.card + 1 = (branchSkeleton S).degree u := by
          rw [← card_neighborFinset_eq_degree,
            Finset.card_erase_add_one (((branchSkeleton S).mem_neighborFinset u v).2 huv)]
        have hlN : 2 ≤ leafCount S u.1 + N'.card := by omega
        have hterm :
            ∀ z ∈ N', 2 * (branchReachCard S z u : ℝ) + 1 < S.edgeWeightFun w u.1 z.1 := by
          intro z hz
          set Rz : ℝ := (leafCount S u.1 : ℝ) + ∑ k ∈ N'.erase z, S.edgeWeightFun w u.1 k.1
          have hRz_ge1 : 1 ≤ Rz := by
            have hsum_nn : 0 ≤ ∑ k ∈ N'.erase z, S.edgeWeightFun w u.1 k.1 :=
              Finset.sum_nonneg fun k _ ↦
                S.edgeWeightFun_nonneg (isPosEdgeSetWeight_canonicalTreeWeight hS) u.1 k.1
            by_cases hl0 : leafCount S u.1 = 0
            · obtain ⟨j, hj⟩ := Finset.card_pos.1
                (by have := Finset.card_erase_add_one hz; omega : 0 < (N'.erase z).card)
              obtain ⟨_, _, hwj_gt2⟩ := hchild j (Finset.mem_of_mem_erase hj)
              have hle := Finset.single_le_sum (fun k _ ↦ S.edgeWeightFun_nonneg
                (isPosEdgeSetWeight_canonicalTreeWeight hS) u.1 k.1) hj
              have hl_nn : (0 : ℝ) ≤ (leafCount S u.1 : ℝ) := Nat.cast_nonneg _
              linarith
            · have hl1_real : (1 : ℝ) ≤ leafCount S u.1 := Nat.one_le_cast.2 (by omega)
              linarith
          have huz : (branchSkeleton S).Adj u z :=
            ((branchSkeleton S).mem_neighborFinset u z).1 (Finset.mem_of_mem_erase hz)
          have hv_mem : v ∈ ((branchSkeleton S).neighborFinset u).erase z :=
            Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hz).symm,
              ((branchSkeleton S).mem_neighborFinset u v).2 huv⟩
          have hB_eq : compLoad S w u.1 z.1 = W + Rz := by
            rw [compLoad_eq_leafCount_add_sum_branchSkeleton hno hp_pend huz,
              ← Finset.add_sum_erase _ _ hv_mem]
            have her : (((branchSkeleton S).neighborFinset u).erase z).erase v = N'.erase z := by
              ext k; simp [N', Finset.mem_erase, and_left_comm]
            rw [her]; dsimp only [Rz, W]; ring
          have hW_ge : W ≥ S.edgeWeightFun w u.1 z.1 + Rz := by
            have hA_split : A = S.edgeWeightFun w u.1 z.1 + Rz := by
              change A = (leafCount S u.1 : ℝ) + ∑ k ∈ N', S.edgeWeightFun w u.1 k.1 at hA_eq
              rw [hA_eq, ← Finset.add_sum_erase _ _ hz]; dsimp only [Rz]; ring
            linarith
          have h1 := hdelta_gt_one z hz Rz hRz_ge1 hB_eq hW_ge
          obtain ⟨hAz, _, _⟩ := hchild z hz; linarith
        have hsum_gt := Finset.sum_lt_sum_of_nonempty hN'_ne hterm
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum] at hsum_gt
        have hlN_real : (2 : ℝ) ≤ (leafCount S u.1 : ℝ) + (N'.card : ℝ) := by exact_mod_cast hlN
        have hm_real : (m : ℝ) = 1 + ∑ z ∈ N', (branchReachCard S z u : ℝ) := by
          exact_mod_cast hm_decomp
        change A = (leafCount S u.1 : ℝ) + ∑ z ∈ N', S.edgeWeightFun w u.1 z.1 at hA_eq
        rw [hA_eq]; linarith

/-- **Lemma 4.5**: if an edge
`u ~ v` of `branchSkeleton S` satisfies `1 / 2 ≤ branchProb hS u v`, then
`2 * m(u | v) ≤ A_{u | v}`, with `A_{u | v} < w_{uv}^\star` when `1 / 2 < branchProb hS u v` and
`w_{uv}^\star = A_{u | v}` when `branchProb hS u v = 1 / 2`. -/
theorem strong_rooted_load {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (hno : ∀ w : V, S.degree w ≠ 2) {u v : S.branchVertexSet}
    (huv : (branchSkeleton S).Adj u v) (hp : 1 / 2 ≤ branchProb hS u v) :
    2 * (branchReachCard S u v : ℝ) ≤ compLoad S (canonicalTreeWeight S hS) u.1 v.1 ∧
      (1 / 2 < branchProb hS u v →
        compLoad S (canonicalTreeWeight S hS) u.1 v.1 <
          S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1) ∧
      (branchProb hS u v = 1 / 2 →
        S.edgeWeightFun (canonicalTreeWeight S hS) u.1 v.1 =
          compLoad S (canonicalTreeWeight S hS) u.1 v.1) :=
  ⟨strong_rooted_load_aux hS hno _ u v huv hp rfl,
   fun hlt ↦ (one_half_lt_branchProb_iff_compLoad hS u v).1 hlt,
   fun heq ↦ (branchProb_eq_one_half_iff_compLoad hS u v).1 heq⟩

end StrongRootedLoad

/-! ### 4. Terminal Configuration of the Orientation (Lemma 4.6) -/

section TerminalConfiguration

variable {V : Type*}

private lemma not_two_adj_weightedDegree_le {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) {u v₁ v₂ : S.branchVertexSet} (h₁ : (branchSkeleton S).Adj u v₁)
    (h₂ : (branchSkeleton S).Adj u v₂) (hne : v₁ ≠ v₂)
    (hle₁ : S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 ≤
      S.edgeWeightedDegree (canonicalTreeWeight S hS) v₁.1)
    (hle₂ : S.edgeWeightedDegree (canonicalTreeWeight S hS) u.1 ≤
      S.edgeWeightedDegree (canonicalTreeWeight S hS) v₂.1) : False := by
  have hp₁ := (one_half_le_branchProb_iff hS h₁).2 hle₁
  have hp₂ := (one_half_le_branchProb_iff hS h₂).2 hle₂
  linarith [branchProb_add_lt_one_of_ne u h₁ h₂ hne.symm hS]

private lemma adj_of_max_weightedDegree_ne {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (hno : ∀ w : V, S.degree w ≠ 2) {x y : S.branchVertexSet} (hxy : x ≠ y)
    (hx : ∀ z : S.branchVertexSet,
      S.edgeWeightedDegree (canonicalTreeWeight S hS) z.1 ≤
        S.edgeWeightedDegree (canonicalTreeWeight S hS) x.1)
    (hy : ∀ z : S.branchVertexSet,
      S.edgeWeightedDegree (canonicalTreeWeight S hS) z.1 ≤
        S.edgeWeightedDegree (canonicalTreeWeight S hS) y.1) :
    (branchSkeleton S).Adj x y := by
  classical
  let H := branchSkeleton S
  let s : S.branchVertexSet → ℝ := fun v ↦ S.edgeWeightedDegree (canonicalTreeWeight S hS) v.1
  obtain ⟨p, hp⟩ := ((branchSkeleton_isTree hS hno ⟨x.1, x.2⟩).connected x y).exists_isPath
  by_contra hnot_adj
  have hn1 : p.length ≠ 1 := fun h1 ↦ hnot_adj (p.adj_of_length_eq_one h1)
  have hn0 : p.length ≠ 0 := fun h0 ↦ hxy (Walk.eq_of_length_eq_zero h0)
  have hn2 : 2 ≤ p.length := by omega
  obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image (Finset.Icc 1 (p.length - 1))
    (fun k ↦ s (p.getVert k)) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hi_mem
  have h_prev_adj : H.Adj (p.getVert i) (p.getVert (i - 1)) := by
    have hadj := p.adj_getVert_succ (by omega : i - 1 < p.length)
    rw [show i - 1 + 1 = i by omega] at hadj; exact hadj.symm
  have h_next_adj : H.Adj (p.getVert i) (p.getVert (i + 1)) :=
    p.adj_getVert_succ (by omega : i < p.length)
  have hne_prev_next : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro heq
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at heq
    have hval : i - 1 = i + 1 := Fin.ext_iff.1
      ((List.nodup_iff_injective_getElem.1 hp.support_nodup :
        Function.Injective fun k : Fin p.support.length ↦ p.support[k])
        (a₁ := ⟨i - 1, by rw [Walk.length_support]; omega⟩)
        (a₂ := ⟨i + 1, by rw [Walk.length_support]; omega⟩) heq)
    omega
  have hle_prev : s (p.getVert i) ≤ s (p.getVert (i - 1)) := by
    by_cases hi1 : i = 1
    · rw [hi1, Nat.sub_self, Walk.getVert_zero]; exact hx _
    · exact hi_min (i - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hle_next : s (p.getVert i) ≤ s (p.getVert (i + 1)) := by
    by_cases hin : i + 1 = p.length
    · rw [hin, Walk.getVert_length]; exact hy _
    · exact hi_min (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  exact not_two_adj_weightedDegree_le hS h_prev_adj h_next_adj hne_prev_next hle_prev hle_next

/-- **Lemma 4.6**: for a finite tree `S` without degree-2
vertices and with at least two branch vertices, either there is a unique branch vertex `r` of
maximal canonical weighted degree (and every incident edge in `branchSkeleton S` is strictly
oriented toward `r`), or there are exactly two branch vertices `x ≠ y` of maximal weighted degree,
adjacent in `branchSkeleton S`, and joined by a tie edge `p(x, y) = 1 / 2`. -/
theorem terminal_configuration {S : SimpleGraph V} [Finite V] [S.LocallyFinite]
    (hS : S.IsTree) (hno : ∀ w : V, S.degree w ≠ 2) (hb : 2 ≤ S.branchVertexSet.ncard) :
    let s : S.branchVertexSet → ℝ :=
      fun v ↦ S.edgeWeightedDegree (canonicalTreeWeight S hS) v.1
    Xor
      (∃ r : S.branchVertexSet,
        (∀ w : S.branchVertexSet, (∀ z : S.branchVertexSet, s z ≤ s w) ↔ w = r) ∧
        (∀ u : S.branchVertexSet, (branchSkeleton S).Adj u r → 1 / 2 < branchProb hS u r))
      (∃ x y : S.branchVertexSet,
        x ≠ y ∧
        (∀ w : S.branchVertexSet, (∀ z : S.branchVertexSet, s z ≤ s w) ↔ w = x ∨ w = y) ∧
        (branchSkeleton S).Adj x y ∧
        branchProb hS x y = 1 / 2) := by
  classical
  have := Fintype.ofFinite S.branchVertexSet
  intro s
  have hne_fin : (Finset.univ : Finset S.branchVertexSet).Nonempty := by
    obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by omega : 0 < S.branchVertexSet.ncard)
    exact ⟨⟨v, hv⟩, Finset.mem_univ _⟩
  obtain ⟨x, _, hx_max⟩ := Finset.exists_max_image Finset.univ s hne_fin
  have hx : ∀ z : S.branchVertexSet, s z ≤ s x := fun z ↦ hx_max z (Finset.mem_univ z)
  by_cases hex : ∃ y : S.branchVertexSet, y ≠ x ∧ ∀ z : S.branchVertexSet, s z ≤ s y
  · right
    obtain ⟨y, hyx, hy⟩ := hex
    have hadj : (branchSkeleton S).Adj x y := adj_of_max_weightedDegree_ne hS hno hyx.symm hx hy
    have huniq :
        ∀ w : S.branchVertexSet, (∀ z : S.branchVertexSet, s z ≤ s w) ↔ w = x ∨ w = y := by
      intro w
      refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)⟩
      by_contra hne; push Not at hne
      exact not_two_adj_weightedDegree_le hS hadj
        (adj_of_max_weightedDegree_ne hS hno hne.1.symm hx hw) hne.2.symm (hy x) (hw x)
    refine ⟨⟨x, y, hyx.symm, huniq, hadj,
      (branchProb_eq_one_half_iff hS hadj).2 (le_antisymm (hy x) (hx y))⟩, ?_⟩
    rintro ⟨r, hr, _⟩; exact hyx.symm (((hr x).1 hx).trans ((hr y).1 hy).symm)
  · left
    push Not at hex
    have huniq : ∀ w : S.branchVertexSet, (∀ z : S.branchVertexSet, s z ≤ s w) ↔ w = x := by
      intro w
      refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hx⟩
      by_contra hwx; exact (hex w hwx).elim fun z hz ↦ absurd (hw z) (not_le_of_gt hz)
    have hdir :
        ∀ u : S.branchVertexSet, (branchSkeleton S).Adj u x → 1 / 2 < branchProb hS u x := by
      intro u hux; rw [one_half_lt_branchProb_iff hS hux]
      by_contra hle; push Not at hle
      exact (branchSkeleton S).loopless.irrefl x
        ((huniq u).1 (fun z ↦ (hx z).trans hle) ▸ hux)
    refine ⟨⟨x, huniq, hdir⟩, ?_⟩
    rintro ⟨a, b, hab, hmax, _, _⟩
    exact hab (((huniq a).1 ((hmax a).2 (Or.inl rfl))).trans
      ((huniq b).1 ((hmax b).2 (Or.inr rfl))).symm)

end TerminalConfiguration

/-! ### 5. Branch-Vertex Bounds (Proposition 4.7, Theorem 1.5, Remark 4.8) -/

section BranchBounds

variable {V : Type*}

private lemma llyDistortion_toReal_ge_one_and_eq_sSup {T : SimpleGraph V} [Finite V]
    [T.LocallyFinite] (hT : T.IsTree) :
    1 ≤ (llyDistortion T).toReal ∧
      (∀ _ : Nonempty T.edgeSet,
        (llyDistortion T).toReal = sSup (Set.range (canonicalTreeWeight T hT))) := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · by_cases hne : Nonempty T.edgeSet
    · rw [llyDistortion_eq_sSup_canonicalTreeWeight hT, EReal.toReal_coe]
      obtain ⟨e⟩ := hne
      exact (one_le_canonicalTreeWeight hT e).trans
        (le_csSup (Set.finite_range _).bddAbove ⟨e, rfl⟩)
    · rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hne)]; norm_num
  · rw [llyDistortion_eq_sSup_canonicalTreeWeight hT, EReal.toReal_coe]

private lemma nonempty_edgeSet_of_branchVertex {T : SimpleGraph V} [T.LocallyFinite]
    (u : T.branchVertexSet) : Nonempty T.edgeSet := by
  have h3 : 3 ≤ T.degree u.1 := isBranchVertex_iff_three_le_degree.1 u.2
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by rw [card_neighborFinset_eq_degree]; omega :
    0 < (T.neighborFinset u.1).card)
  exact ⟨⟨s(u.1, z), (T.mem_neighborFinset u.1 z).1 hz⟩⟩

private lemma branchVertexSet_ncard_sub_one_lt_llyDistortion_of_sink {S : SimpleGraph V}
    [Finite V] [S.LocallyFinite] (hS : S.IsTree) (hno : ∀ v : V, S.degree v ≠ 2)
    {r : S.branchVertexSet}
    (hsink : ∀ u : S.branchVertexSet, (branchSkeleton S).Adj u r → 1 / 2 < branchProb hS u r) :
    (S.branchVertexSet.ncard : ℝ) - 1 < (llyDistortion S).toReal := by
  classical
  obtain ⟨hD_ge1, hD_eq⟩ := llyDistortion_toReal_ge_one_and_eq_sSup hS
  set w := canonicalTreeWeight S hS
  set D : ℝ := (llyDistortion S).toReal
  have hD_sSup : D = sSup (Set.range w) := hD_eq (nonempty_edgeSet_of_branchVertex r)
  let nbr := (branchSkeleton S).neighborFinset r
  have htot := sum_ncard_bridgeReachSet_branchSkeleton hS hno r
  change 1 + ∑ u ∈ nbr, branchReachCard S u r = S.branchVertexSet.ncard at htot
  by_cases hnbr : nbr = ∅
  · have hsum0 : ∑ u ∈ nbr, branchReachCard S u r = 0 := by rw [hnbr, Finset.sum_empty]
    rw [hsum0, add_zero] at htot; rw [← htot]; norm_num; linarith
  · have hnbr_ne : nbr.Nonempty := Finset.nonempty_iff_ne_empty.2 hnbr
    let theta : S.branchVertexSet → ℝ := fun u ↦
      compLoad S w u.1 r.1 / (compLoad S w u.1 r.1 + S.edgeWeightFun w u.1 r.1)
    have hterm : ∀ u ∈ nbr, (branchReachCard S u r : ℝ) < D * theta u := by
      intro u hu
      have hur : (branchSkeleton S).Adj u r :=
        (((branchSkeleton S).mem_neighborFinset r u).1 hu).symm
      have hp_lt : 1 / 2 < branchProb hS u r := hsink u hur
      obtain ⟨hA_ge, hA_lt, _⟩ := strong_rooted_load hS hno hur hp_lt.le
      have hA_lt' := hA_lt hp_lt
      have hm_ge1 : (1 : ℝ) ≤ (branchReachCard S u r : ℝ) := by
        exact_mod_cast one_le_branchReachCard u r
      set A_u : ℝ := compLoad S w u.1 r.1
      set w_u : ℝ := S.edgeWeightFun w u.1 r.1
      have hA_pos : 0 < A_u := by linarith
      have hAw_pos : 0 < A_u + w_u := add_pos hA_pos (by linarith)
      have hw_le_D : w_u ≤ D := by
        have hur' : S.Adj u.1 r.1 := hur
        rw [hD_sSup]; dsimp only [w_u]; rw [S.edgeWeightFun_of_adj w hur']
        exact le_csSup (Set.finite_range w).bddAbove ⟨⟨s(u.1, r.1), hur'⟩, rfl⟩
      have h_half_lt : A_u / 2 < (w_u * A_u) / (A_u + w_u) := by
        rw [div_lt_div_iff₀ two_pos hAw_pos]; nlinarith
      have hle_D_theta : (w_u * A_u) / (A_u + w_u) ≤ D * theta u := by
        change (w_u * A_u) / (A_u + w_u) ≤ D * (A_u / (A_u + w_u))
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw_le_D hA_pos.le) hAw_pos.le
      linarith
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hnbr_ne hterm
    have htheta_prob : ∀ u ∈ nbr,
        theta u = S.edgeWeightFun w r.1 u.1 / S.edgeWeightedDegree w r.1 := by
      intro u hu
      have hur : (branchSkeleton S).Adj u r :=
        (((branchSkeleton S).mem_neighborFinset r u).1 hu).symm
      have hadd := branchProb_add_symm hS hur
      have hp_eq := branchProb_eq_div_add_compLoad hS u r
      have hden_pos : 0 < S.edgeWeightFun w u.1 r.1 + compLoad S w u.1 r.1 := by
        rw [compLoad_def, add_sub_cancel]; exact edgeWeightedDegree_pos_of_branchVertex hS u
      have h1_sub : 1 - branchProb hS u r = theta u := by
        rw [hp_eq]; dsimp only [theta]
        rw [add_comm (compLoad S w u.1 r.1), ← div_self hden_pos.ne', ← sub_div,
          add_sub_cancel_left]
      have hpr := branchProb_def hS r u; linarith
    have hsum_theta_le : ∑ u ∈ nbr, theta u ≤ 1 := by
      rw [Finset.sum_congr rfl htheta_prob, ← Finset.sum_div,
        div_le_one (edgeWeightedDegree_pos_of_branchVertex hS r)]
      have hdeg_r := edgeWeightedDegree_eq_leafCount_add_sum_branchSkeleton hno
        (fun e he ↦ canonicalTreeWeight_of_isPendantEdge hS he) r
      have hleaf_nn : (0 : ℝ) ≤ leafCount S r.1 := Nat.cast_nonneg _
      change ∑ u ∈ (branchSkeleton S).neighborFinset r, S.edgeWeightFun w r.1 u.1 ≤
        S.edgeWeightedDegree w r.1
      linarith
    have hsum_m :
        ∑ u ∈ nbr, (branchReachCard S u r : ℝ) = (S.branchVertexSet.ncard : ℝ) - 1 := by
      rw [← Nat.cast_sum, show ∑ u ∈ nbr, branchReachCard S u r = S.branchVertexSet.ncard - 1
        from by omega, Nat.cast_sub (by omega : 1 ≤ S.branchVertexSet.ncard), Nat.cast_one]
    rw [← Finset.mul_sum] at hsum_lt
    linarith [mul_le_mul_of_nonneg_left hsum_theta_le (by linarith : 0 ≤ D)]

/-- **Remark 4.8 (unique-max case)**: if `S` is a finite tree without degree-2 vertices and
admits a unique branch vertex maximizing canonical weighted degree, then
`|B(S)| - 1 < DN_LLY(S)`. -/
theorem branchVertexSet_ncard_sub_one_lt_llyDistortion_of_unique_max {S : SimpleGraph V}
    [Finite V] [S.LocallyFinite] (hS : S.IsTree) (hno : ∀ v : V, S.degree v ≠ 2)
    (huniq : ∃ r : S.branchVertexSet, ∀ w : S.branchVertexSet,
      (∀ z : S.branchVertexSet,
        S.edgeWeightedDegree (canonicalTreeWeight S hS) z.1 ≤
          S.edgeWeightedDegree (canonicalTreeWeight S hS) w.1) ↔ w = r) :
    (S.branchVertexSet.ncard : ℝ) - 1 < (llyDistortion S).toReal := by
  obtain ⟨r, hr⟩ := huniq
  by_cases hb2 : 2 ≤ S.branchVertexSet.ncard
  · have htc := terminal_configuration hS hno hb2; rw [Xor] at htc
    rcases htc with ⟨⟨_, _, hsink⟩, _⟩ | ⟨⟨x, y, hxy, hmax, _, _⟩, _⟩
    · exact branchVertexSet_ncard_sub_one_lt_llyDistortion_of_sink hS hno hsink
    · exact (hxy (((hr x).1 ((hmax x).2 (Or.inl rfl))).trans
        ((hr y).1 ((hmax y).2 (Or.inr rfl))).symm)).elim
  · have hb1 : 1 ≤ S.branchVertexSet.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨r.1, r.2⟩
    have hb_eq : S.branchVertexSet.ncard = 1 := by omega
    rw [hb_eq]; norm_num; linarith [(llyDistortion_toReal_ge_one_and_eq_sSup hS).1]

/-- **Remark 4.8 (tie-edge case)**: if `S` is a finite tree without degree-2 vertices and
`branchSkeleton S` contains a tie edge `x ~ y` (`p(x, y) = 1 / 2`), then `|B(S)| ≤ DN_LLY(S)`. -/
theorem branchVertexSet_ncard_le_llyDistortion_of_tie_edge {S : SimpleGraph V} [Finite V]
    [S.LocallyFinite] (hS : S.IsTree) (hno : ∀ v : V, S.degree v ≠ 2)
    (htie : ∃ x y : S.branchVertexSet, (branchSkeleton S).Adj x y ∧ branchProb hS x y = 1 / 2) :
    (S.branchVertexSet.ncard : ℝ) ≤ (llyDistortion S).toReal := by
  obtain ⟨x, y, hxy, hp⟩ := htie
  have hD_eq :=
    (llyDistortion_toReal_ge_one_and_eq_sSup hS).2 (nonempty_edgeSet_of_branchVertex x)
  set w := canonicalTreeWeight S hS
  have hpx := strong_rooted_load hS hno hxy hp.ge
  have hp_symm : branchProb hS y x = 1 / 2 := by have := branchProb_add_symm hS hxy; linarith
  have hpy := strong_rooted_load hS hno hxy.symm hp_symm.ge
  have hx_eq := hpx.2.2 hp
  have hy_eq := (S.edgeWeightFun_symm w y.1 x.1) ▸ hpy.2.2 hp_symm
  have hw_le_D : S.edgeWeightFun w x.1 y.1 ≤ (llyDistortion S).toReal := by
    have hxy' : S.Adj x.1 y.1 := hxy
    rw [hD_eq, S.edgeWeightFun_of_adj w hxy']
    exact le_csSup (Set.finite_range w).bddAbove ⟨⟨s(x.1, y.1), hxy'⟩, rfl⟩
  have hcast : (S.branchVertexSet.ncard : ℝ) =
      (branchReachCard S x y : ℝ) + (branchReachCard S y x : ℝ) := by
    exact_mod_cast (branchReachCard_add_symm hS hno hxy).symm
  linarith [hpx.1, hpy.1]

/-- **Proposition 4.7**: every finite tree `S` without degree-2
vertices satisfies `|B(S)| ≤ ⌈DN_LLY(S)⌉`. -/
theorem card_branchVertexSet_le_ceil_llyDistortion_of_no_deg_two {S : SimpleGraph V} [Finite V]
    [S.LocallyFinite] (hS : S.IsTree) (hno : ∀ v : V, S.degree v ≠ 2) :
    S.branchVertexSet.ncard ≤ Nat.ceil (llyDistortion S).toReal := by
  have hlt_plus_one : (S.branchVertexSet.ncard : ℝ) < (llyDistortion S).toReal + 1 := by
    by_cases hb2 : 2 ≤ S.branchVertexSet.ncard
    · have htc := terminal_configuration hS hno hb2; rw [Xor] at htc
      rcases htc with ⟨⟨_, _, hsink⟩, _⟩ | ⟨⟨x, y, _, _, hadj, htie⟩, _⟩
      · linarith [branchVertexSet_ncard_sub_one_lt_llyDistortion_of_sink hS hno hsink]
      · linarith [branchVertexSet_ncard_le_llyDistortion_of_tie_edge hS hno ⟨x, y, hadj, htie⟩]
    · have hb1 : (S.branchVertexSet.ncard : ℝ) ≤ 1 := Nat.cast_le_one.2 (by omega)
      linarith [(llyDistortion_toReal_ge_one_and_eq_sSup hS).1]
  by_contra hlt; push Not at hlt
  have hceil_lt : (Nat.ceil (llyDistortion S).toReal : ℝ) + 1 ≤ S.branchVertexSet.ncard := by
    exact_mod_cast hlt
  linarith [Nat.le_ceil (llyDistortion S).toReal]

/-- **Proposition 4.7 (`\label{prop:branch-reduced}`, `Finset` form)**. -/
theorem card_branchVertexFinset_le_ceil_llyDistortion_of_no_deg_two {S : SimpleGraph V}
    [Fintype V] [S.LocallyFinite] (hS : S.IsTree) (hno : ∀ v : V, S.degree v ≠ 2) :
    S.branchVertexFinset.card ≤ Nat.ceil (llyDistortion S).toReal := by
  rw [card_branchVertexFinset_eq_ncard_branchVertexSet]
  exact card_branchVertexSet_le_ceil_llyDistortion_of_no_deg_two hS hno

private noncomputable abbrev fintypeLocallyFinite (T : SimpleGraph V) [Fintype V]
    [DecidableRel T.Adj] : T.LocallyFinite := inferInstance

private lemma card_branchVertexSet_le_ceil_llyDistortion_fintype {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.branchVertexSet.ncard ≤ Nat.ceil (llyDistortion T).toReal := by
  let S := twoSuppression T
  have hS : S.IsTree := twoSuppression_isTree hT
  have hno : ∀ u : {w : V // T.degree w ≠ 2}, S.degree u ≠ 2 := twoSuppression_degree_ne_two hT
  have hS_ne_bot : llyDistortion S ≠ ⊥ := fun hbot ↦ by
    have h1 := one_le_llyDistortion S; rw [hbot] at h1; exact absurd h1 (by decide)
  have htoReal : (llyDistortion S).toReal ≤ (llyDistortion T).toReal :=
    EReal.toReal_le_toReal (llyDistortion_twoSuppression_le hT) hS_ne_bot
      (llyDistortion_lt_top_of_finite_isTree hT).ne
  calc T.branchVertexSet.ncard
      = T.branchVertexFinset.card := (card_branchVertexFinset_eq_ncard_branchVertexSet T).symm
    _ = S.branchVertexFinset.card := (card_branchVertexFinset_twoSuppression hT).symm
    _ ≤ Nat.ceil (llyDistortion S).toReal :=
        card_branchVertexFinset_le_ceil_llyDistortion_of_no_deg_two hS hno
    _ ≤ Nat.ceil (llyDistortion T).toReal := Nat.ceil_mono htoReal

/-- **Theorem 1.5**: every finite tree `T` satisfies
`|B(T)| ≤ ⌈DN_LLY(T)⌉`. -/
theorem card_branchVertexSet_le_ceil_llyDistortion {T : SimpleGraph V} [Finite V]
    [hLF : T.LocallyFinite] (hT : T.IsTree) :
    T.branchVertexSet.ncard ≤ Nat.ceil (llyDistortion T).toReal := by
  classical
  let hF : Fintype V := Fintype.ofFinite V
  let hD : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [show hLF = @fintypeLocallyFinite V T hF hD from funext fun _ ↦ Subsingleton.elim _ _]
  exact @card_branchVertexSet_le_ceil_llyDistortion_fintype V T hF hD hT

/-- **Theorem 1.5 (`\label{thm:branch-intro}`, `Finset` form)**. -/
theorem card_branchVertexFinset_le_ceil_llyDistortion {T : SimpleGraph V} [Fintype V]
    [T.LocallyFinite] (hT : T.IsTree) :
    T.branchVertexFinset.card ≤ Nat.ceil (llyDistortion T).toReal := by
  rw [card_branchVertexFinset_eq_ncard_branchVertexSet]
  exact card_branchVertexSet_le_ceil_llyDistortion hT

/-! ### 6. Remark 4.8: Sharpness Witnesses -/

/-- **Remark 4.8 (unique-max `Finset` form)**: for a finite tree `S` without degree-2 vertices
having a unique branch vertex of maximal canonical weighted degree, `|B(S)| - 1 < DN_LLY(S)`. -/
theorem branchVertexFinset_card_sub_one_lt_llyDistortion_of_unique_max {S : SimpleGraph V}
    [Fintype V] [S.LocallyFinite] (hS : S.IsTree) (hno : ∀ v : V, S.degree v ≠ 2)
    (huniq : ∃ r : S.branchVertexSet, ∀ w : S.branchVertexSet,
      (∀ z : S.branchVertexSet,
        S.edgeWeightedDegree (canonicalTreeWeight S hS) z.1 ≤
          S.edgeWeightedDegree (canonicalTreeWeight S hS) w.1) ↔ w = r) :
    (S.branchVertexFinset.card : ℝ) - 1 < (llyDistortion S).toReal := by
  rw [card_branchVertexFinset_eq_ncard_branchVertexSet]
  exact branchVertexSet_ncard_sub_one_lt_llyDistortion_of_unique_max hS hno huniq

/-- **Remark 4.8 (tie-edge `Finset` form)**: for a finite tree `S` without degree-2 vertices
admitting a tie edge in `branchSkeleton S`, `|B(S)| ≤ DN_LLY(S)`. -/
theorem branchVertexFinset_card_le_llyDistortion_of_tie_edge {S : SimpleGraph V} [Fintype V]
    [S.LocallyFinite] (hS : S.IsTree) (hno : ∀ v : V, S.degree v ≠ 2)
    (htie : ∃ x y : S.branchVertexSet, (branchSkeleton S).Adj x y ∧ branchProb hS x y = 1 / 2) :
    (S.branchVertexFinset.card : ℝ) ≤ (llyDistortion S).toReal := by
  rw [card_branchVertexFinset_eq_ncard_branchVertexSet]
  exact branchVertexSet_ncard_le_llyDistortion_of_tie_edge hS hno htie

/-- **Remark 4.8**: sharpness of Theorem 1.5 at `2` on the double star `doubleStar 2 2`. -/
theorem doubleStar_two_two_branch_sharpness :
    (doubleStar 2 2).branchVertexFinset.card = 2 ∧
      (llyDistortion (doubleStar 2 2)).toReal = 2 ∧
      Nat.ceil (llyDistortion (doubleStar 2 2)).toReal = 2 ∧
      (doubleStar 2 2).branchVertexFinset.card =
        Nat.ceil (llyDistortion (doubleStar 2 2)).toReal := by
  have hcard : (doubleStar 2 2).branchVertexFinset.card = 2 :=
    card_branchVertexFinset_doubleStar (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
  have hdist : (llyDistortion (doubleStar 2 2)).toReal = 2 := by
    rw [llyDistortion_doubleStar (by decide : 1 ≤ 2) (by decide : 1 ≤ 2), EReal.toReal_coe,
      show ((2 : ℕ) : ℝ) * (2 : ℕ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hceil : Nat.ceil (llyDistortion (doubleStar 2 2)).toReal = 2 := by rw [hdist]; norm_num
  exact ⟨hcard, hdist, hceil, hcard.trans hceil.symm⟩

/-- **Remark 4.8**: sharpness of Theorem 1.5 after taking the ceiling on `threeCenterTree 2 1`,
where `|B(T)| = 3 = ⌈1 + √3⌉` and `3 - 1 < DN_LLY(T) < 3`. -/
theorem threeCenterTree_two_one_branch_sharpness :
    (threeCenterTree 2 1).branchVertexFinset.card = 3 ∧
      Nat.ceil (llyDistortion (threeCenterTree 2 1)).toReal = 3 ∧
      (threeCenterTree 2 1).branchVertexFinset.card =
        Nat.ceil (llyDistortion (threeCenterTree 2 1)).toReal ∧
      (3 : ℝ) - 1 < (llyDistortion (threeCenterTree 2 1)).toReal ∧
      (llyDistortion (threeCenterTree 2 1)).toReal < 3 := by
  have hcard : (threeCenterTree 2 1).branchVertexFinset.card = 3 :=
    card_branchVertexFinset_threeCenterTree (by decide : 2 ≤ 2) (by decide : 1 ≤ 1)
  have hdist : (llyDistortion (threeCenterTree 2 1)).toReal = 1 + Real.sqrt 3 := by
    rw [llyDistortion_threeCenterTree_two_one, EReal.toReal_coe]
  have hsqrt_gt : 1 < Real.sqrt 3 :=
    (show (1 : ℝ) = Real.sqrt 1 by norm_num) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 :=
    (show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt : (3 : ℝ) - 1 < (llyDistortion (threeCenterTree 2 1)).toReal := by rw [hdist]; linarith
  have hlt : (llyDistortion (threeCenterTree 2 1)).toReal < 3 := by rw [hdist]; linarith
  have hceil : Nat.ceil (llyDistortion (threeCenterTree 2 1)).toReal = 3 :=
    (Nat.ceil_eq_iff (by norm_num : (3 : ℕ) ≠ 0)).2 ⟨by norm_num; linarith, hlt.le⟩
  exact ⟨hcard, hceil, hcard.trans hceil.symm, hgt, hlt⟩

end BranchBounds

end Papers.arxiv_2609_12125
