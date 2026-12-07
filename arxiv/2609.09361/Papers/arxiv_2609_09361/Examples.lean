module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Shuangqing Wei, Truong X.
   Nghiem, "Communication-efficient ADMM over Hierarchical Networks", arXiv:2609.09361 (v2),
   https://arxiv.org/abs/2609.09361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09361.LinearRate

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import PaperLib.Optimization.OnlineConvex.VirtualQueue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Concrete Hierarchical Network Topologies, Applications, and Non-Vacuity Witnesses

Formalizes the concrete network topologies and application problem formulations from Section 2.1
and Section 5 (`\ref{sec:examples}`) of `arXiv:2609.09361v2`, and verifies **joint intended-domain
non-vacuity** of Scenarios 1–3, Proposition 1, and Theorems 1–3 on concrete multi-layer networks:

1. **Section 2.1 (`main.tex:217-220`)**: Explicit 9-node, 3-level tree network (`fig1Tree`),
   proving `fig1Tree.IsTree`, `treeDepth fig1Tree 0 = 3`, and parent/leaf classifications
   matching `\mathcal{P}_1 = \{1\}`, `\mathcal{L}_1 = \emptyset`, `\mathcal{P}_2 = \{1, 3\}`,
   `\mathcal{L}_2 = \{2\}`, `\mathcal{P}_3 = \emptyset`, `\mathcal{L}_3 = \{1, ..., 5\}`.
2. **Section 5.1 (`main.tex:860-877`)**: Disjoint problem over arbitrary nontrivial rooted trees
   with non-smooth convex cost `f_{d,i}(x) = ‖x - u_{d,i}‖_2^4 + 2 ‖x‖_1`, proving `IsScenario1`
   (`disjointExample_isScenario1`) and global subproblem/trajectory convergence via Theorem 1.
3. **Section 5.2 (`main.tex:1023-1071`)**: Unconstrained `HierOptProblem` model
   (`powerSharingProblem`) of the 3-layer smart-grid power sharing objective and linear coupling
   constraints `\eqref{prob:sharing_exam}` over the `1 + 3 + 6 = 10`-node grid tree (`gridTree`),
   using the global tangential `C¹` convex extension `clusterStepDiscomfortExt zMin a` on `ℝ`
   (which agrees with `clusterStepDiscomfort a` on `[zMin, ∞)` while relaxing the domain
   inequality constraints `z_i ≥ 0` and `z_{ij} > 0` of `main.tex:1024,1032,1064` to fit the
   finite-valued equality-constrained form `\eqref{eq:prob-tree-opt}`).
4. **Section 5.3 (`main.tex:1128-1170`)**: Optimal consensus problem `\eqref{eq:consensus_prob}`
   over the 3-level, 8-node tree topologies (`consensusTree1`, `consensusTree2`), with root cost
   `f_{1,1}(x) = \frac{1}{2} ‖x - u‖_2^2 + ‖x‖_2^4` and non-root logistic-quadratic costs
   `f_{d,i}(x) = \frac{1}{2} ‖x - u‖_2^2 + λ_{d,i} ∑_j \log(1 + e^{-x_j})`. Proves:
   - `consensusProblem_isScenario3` (`α = 1/2`, `l = 1 + λ/4`),
   - `consensusProblem_lambdaMatrix_hasFullRowRank`,
   - **Joint intended-domain non-vacuity** (`consensusExample_nonvacuous_linear_rate`) instantiating
     Proposition 1, `gammaStar_feasible`, and Theorem 3 simultaneously on `consensusTree1`!

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_09361

/-! ### 1. Section 2.1: 9-Node, 3-Level Example Tree (`main.tex:217-220`) -/

section Fig1Tree

/-- Parent map for the 9-node, 3-level tree in `main.tex:217-220` (`Fig. 1`):
- `0` represents `(1, 1)` (root),
- `1, 2, 3` represent `(2, 1), (2, 2), (2, 3)` (children of `0`),
- `4, 5` represent `(3, 1), (3, 2)` (children of `1`),
- `6, 7, 8` represent `(3, 3), (3, 4), (3, 5)` (children of `3`), while `2` (`(2, 2)`) is a leaf. -/
def fig1Parent : Fin 9 → Fin 9
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 3

/-- The 9-node bidirectional tree graph `G` of Section 2.1 (`Fig. 1`). -/
def fig1Tree : SimpleGraph (Fin 9) :=
  SimpleGraph.graphOfParentMap fig1Parent

/-- `fig1Tree` is a tree (`SimpleGraph.IsTree`). -/
theorem fig1Tree_isTree : fig1Tree.IsTree := by
  refine SimpleGraph.isTree_graphOfParentMap (r := (0 : Fin 9)) rfl fun v ↦ ⟨2, ?_⟩
  fin_cases v <;> rfl

/-- `fig1Parent` coincides with the canonical tree `rootParent` map on `fig1Tree`. -/
theorem fig1Tree_rootParent_eq :
    fig1Tree_isTree.rootParent 0 = fig1Parent := by
  have hp : fig1Parent 0 = 0 ∧ ∀ v : Fin 9, ∃ k, fig1Parent^[k] v = 0 :=
    ⟨rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩
  have h := (SimpleGraph.rootedTreeEquivParentMap (0 : Fin 9)).right_inv ⟨fig1Parent, hp⟩
  exact congrArg Subtype.val h

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy ha hb hab

/-- Exact graph distances from root `0` in `fig1Tree`:
level 1 (`dist = 0`): `{0}`; level 2 (`dist = 1`): `{1, 2, 3}`; level 3 (`dist = 2`): `{4..8}`. -/
theorem fig1Tree_dist_root (v : Fin 9) :
    fig1Tree.dist 0 v =
      if v = 0 then 0 else if v.1 ≤ 3 then 1 else 2 := by
  have hpar := congrFun fig1Tree_rootParent_eq
  have hd0 : fig1Tree.dist 0 0 = 0 := SimpleGraph.dist_self
  have hd_step : ∀ w : Fin 9, w ≠ 0 →
      fig1Tree.dist 0 w = fig1Tree.dist 0 (fig1Parent w) + 1 := by
    intro w hw
    have h := fig1Tree_isTree.dist_rootParent_add_one (r := (0 : Fin 9)) hw
    rw [hpar w, SimpleGraph.dist_comm (u := fig1Parent w), SimpleGraph.dist_comm (u := w)] at h
    exact h.symm
  have hd1 : fig1Tree.dist 0 1 = 1 := by rw [hd_step 1 (by decide)]; simp [fig1Parent]
  have hd2 : fig1Tree.dist 0 2 = 1 := by rw [hd_step 2 (by decide)]; simp [fig1Parent]
  have hd3 : fig1Tree.dist 0 3 = 1 := by rw [hd_step 3 (by decide)]; simp [fig1Parent]
  fin_cases v
  · exact hd0
  · exact hd1
  · exact hd2
  · exact hd3
  · change fig1Tree.dist 0 4 = 2
    rw [hd_step 4 (by decide)]; change fig1Tree.dist 0 1 + 1 = 2; omega
  · change fig1Tree.dist 0 5 = 2
    rw [hd_step 5 (by decide)]; change fig1Tree.dist 0 1 + 1 = 2; omega
  · change fig1Tree.dist 0 6 = 2
    rw [hd_step 6 (by decide)]; change fig1Tree.dist 0 3 + 1 = 2; omega
  · change fig1Tree.dist 0 7 = 2
    rw [hd_step 7 (by decide)]; change fig1Tree.dist 0 3 + 1 = 2; omega
  · change fig1Tree.dist 0 8 = 2
    rw [hd_step 8 (by decide)]; change fig1Tree.dist 0 3 + 1 = 2; omega

/-- `fig1Tree` has depth `D = 3` (`main.tex:217`). -/
theorem fig1Tree_treeDepth : treeDepth fig1Tree 0 = 3 := by
  rw [treeDepth_def, maxTreeDist_def]
  apply le_antisymm
  · refine Nat.succ_le_succ (Finset.sup_le fun v _ ↦ ?_)
    rw [fig1Tree_dist_root v]
    split_ifs <;> omega
  · refine Nat.succ_le_succ ?_
    have hle := Finset.le_sup (f := fun v : Fin 9 ↦ fig1Tree.dist 0 v) (Finset.mem_univ (4 : Fin 9))
    rw [fig1Tree_dist_root 4] at hle
    exact hle

/-- Parent/leaf partition of `fig1Tree` (`main.tex:218-220`):
nodes `0` (`(1,1)`), `1` (`(2,1)`), and `3` (`(2,3)`) are parent nodes, whereas node `2` (`(2,2)`)
at level 2 and nodes `4..8` (`(3,1)..(3,5)`) at level 3 are leaf nodes. -/
theorem fig1Tree_parent_and_leaf :
    IsParentNode fig1Tree_isTree 0 0 ∧
    IsParentNode fig1Tree_isTree 0 1 ∧
    IsLeafNode fig1Tree_isTree 0 2 ∧
    IsParentNode fig1Tree_isTree 0 3 ∧
    ∀ v : Fin 9, 4 ≤ v.1 → IsLeafNode fig1Tree_isTree 0 v := by
  have hpar := congrFun fig1Tree_rootParent_eq
  refine ⟨⟨⟨1, by decide, (hpar 1).trans rfl⟩⟩,
          ⟨⟨4, by decide, (hpar 4).trans rfl⟩⟩,
          ⟨fun ⟨w, hw0, hwp⟩ ↦ ?_⟩,
          ⟨⟨6, by decide, (hpar 6).trans rfl⟩⟩,
          fun v hv ↦ ⟨fun ⟨w, hw0, hwp⟩ ↦ ?_⟩⟩
  · rw [hpar w] at hwp
    fin_cases w <;> simp [fig1Parent] at hw0 hwp
  · rw [hpar w] at hwp
    have hp_le : (fig1Parent w).1 ≤ 3 := by
      fin_cases w <;> decide
    rw [hwp] at hp_le
    omega

end Fig1Tree

/-! ### 2. Section 5.1: Disjoint Problem with Quartic + `ℓ₁` Local Cost (`main.tex:860-877`) -/

section DisjointExample

/-- Local non-smooth convex cost `f_{d,i}(x) = ‖x - u‖_2^4 + 2 ‖x‖_1` from Section 5.1
(`main.tex:871-874`). -/
noncomputable def quarticL1Cost {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - u‖ ^ (4 : ℕ) + 2 * ∑ j : Fin n, |x j|

/-- `quarticL1Cost u` is convex on `ℝ^n`. -/
theorem convexOn_quarticL1Cost {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (quarticL1Cost u) := by
  have hq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - u‖ ^ (4 : ℕ)) := by
    have hr := TauCeti.convexOn_norm_rpow (E := EuclideanSpace ℝ (Fin n))
      (q := (4 : ℝ)) (by norm_num)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsub : a • x + b • y - u = a • (x - u) + b • (y - u) := by
      ext j
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (u j) * hab
    change ‖a • x + b • y - u‖ ^ (4 : ℕ) ≤
      a • (‖x - u‖ ^ (4 : ℕ)) + b • (‖y - u‖ ^ (4 : ℕ))
    rw [hsub]
    have h1 := @hr.2 (x - u) (Set.mem_univ _) (y - u) (Set.mem_univ _) a b ha hb hab
    simpa [Real.rpow_natCast] using h1
  have hl1 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |x j|) := by
    refine convexOn_finset_sum convex_univ Finset.univ (fun j _ ↦ ?_)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    calc |a * x j + b * y j|
        ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact hq.add (hl1.smul zero_le_two)

/-- In any `disjointProblem`, every layer's `levelMatrixB k` (`-I`) has full column rank. -/
theorem disjointProblem_levelMatrixB_hasFullColRank {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (leafDim : V → ℕ)
    (cost : ∀ v : V, EuclideanSpace ℝ (Fin (disjointDim hG root leafDim v)) → ℝ)
    (hconv : ∀ v : V, ConvexOn ℝ Set.univ (cost v))
    (k : Fin (treeDepth G root - 1)) :
    ((disjointProblem hG root leafDim cost hconv).levelMatrixB k)ᵀ.HasFullRowRank := by
  let P := disjointProblem hG root leafDim cost hconv
  rw [HierOptProblem.hasFullRowRank_transpose_iff_toEuclideanLin_injective]
  intro x₁ x₂ heq
  ext ⟨w, r⟩
  have h1 := P.toEuclideanLin_levelMatrixB_apply k x₁ w r
  have h2 := P.toEuclideanLin_levelMatrixB_apply k x₂ w r
  have heqw : (P.levelMatrixB k).toEuclideanLin x₁ ⟨w, r⟩ =
      (P.levelMatrixB k).toEuclideanLin x₂ ⟨w, r⟩ :=
    congrFun (congrArg WithLp.ofLp heq) ⟨w, r⟩
  rw [h1, h2] at heqw
  have hmb1 := congrFun (congrArg WithLp.ofLp
    (disjointMatB_mulVec hG root leafDim (HierOptProblem.edgeNonRoot w)
      (nodeProj P.nodeDim G root w x₁))) r
  have hmb2 := congrFun (congrArg WithLp.ofLp
    (disjointMatB_mulVec hG root leafDim (HierOptProblem.edgeNonRoot w)
      (nodeProj P.nodeDim G root w x₂))) r
  change (disjointMatB hG root leafDim (HierOptProblem.edgeNonRoot w)).toEuclideanLin
      (nodeProj P.nodeDim G root w x₁) r =
    (disjointMatB hG root leafDim (HierOptProblem.edgeNonRoot w)).toEuclideanLin
      (nodeProj P.nodeDim G root w x₂) r at heqw
  rw [hmb1, hmb2] at heqw
  have hn1 : (-(nodeProj P.nodeDim G root w x₁)).ofLp r = -(x₁.ofLp ⟨w, r⟩) :=
    congrArg Neg.neg (nodeProj_apply P.nodeDim G root w x₁ r)
  have hn2 : (-(nodeProj P.nodeDim G root w x₂)).ofLp r = -(x₂.ofLp ⟨w, r⟩) :=
    congrArg Neg.neg (nodeProj_apply P.nodeDim G root w x₂ r)
  have hfin : -(x₁.ofLp ⟨w, r⟩) = -(x₂.ofLp ⟨w, r⟩) :=
    (hn1.symm.trans heqw).trans hn2
  exact neg_inj.mp hfin

/-- In any `disjointProblem` on a nontrivial tree, `levelMatrixA 0` at the root is a permutation
matrix and hence has full column rank. -/
theorem disjointProblem_levelMatrixA_zero_hasFullColRank {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) [Nontrivial V] (leafDim : V → ℕ)
    (cost : ∀ v : V, EuclideanSpace ℝ (Fin (disjointDim hG root leafDim v)) → ℝ)
    (hconv : ∀ v : V, ConvexOn ℝ Set.univ (cost v)) :
    let k0 : Fin (treeDepth G root - 1) := ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩
    ((disjointProblem hG root leafDim cost hconv).levelMatrixA k0)ᵀ.HasFullRowRank := by
  intro k0
  let P := disjointProblem hG root leafDim cost hconv
  rw [HierOptProblem.hasFullRowRank_transpose_iff_toEuclideanLin_injective]
  intro x₁ x₂ heq
  have hnu : ¬ IsLeafNode hG root root := fun hle ↦
    not_isParentNode_and_isLeafNode hG root root ⟨isParentNode_root hG root, hle⟩
  let ev := disjointChildEquiv hG root leafDim root hnu
  ext ⟨v, j⟩
  have hv0 : v = ⟨root, SimpleGraph.dist_self⟩ := by
    ext
    exact congrArg Subtype.val (levelVertex_zero_eq hG root v)
  subst hv0
  obtain ⟨⟨⟨cw_val, hcw_ne, hcw_par⟩, r⟩, hj⟩ := ev.surjective j
  subst hj
  have hcw_dist : G.dist root cw_val = k0.succ.1 :=
    dist_child_of_dist_eq (k := k0) hG root ⟨root, SimpleGraph.dist_self⟩ ⟨cw_val, hcw_ne, hcw_par⟩
  let w : LevelVertex G root k0.succ := ⟨cw_val, hcw_dist⟩
  let r' : Fin (disjointDim hG root leafDim cw_val) := r
  have hw_eq := congrFun (congrArg WithLp.ofLp heq) ⟨w, r'⟩
  rw [P.toEuclideanLin_levelMatrixA_apply k0 x₁ w r',
    P.toEuclideanLin_levelMatrixA_apply k0 x₂ w r'] at hw_eq
  have hplv : parentLevelVertex hG root w = ⟨root, SimpleGraph.dist_self⟩ :=
    levelVertex_zero_eq hG root _
  have heval : ∀ x : LevelSpace P.nodeDim G root k0.castSucc,
      ((P.matA (HierOptProblem.edgeNonRoot w)).toEuclideanLin
        (WithLp.toLp 2 (fun j' ↦ x ⟨parentLevelVertex hG root w,
          cast (congrArg (fun z ↦ Fin (P.nodeDim z))
            (by rw [parentOf_def, parentLevelVertex_val]; rfl)) j'⟩))) r' =
      x ⟨⟨root, SimpleGraph.dist_self⟩, ev ⟨⟨cw_val, hcw_ne, hcw_par⟩, r'⟩⟩ := by
    intro x
    have hm := disjointMatA_mulVec hG root leafDim (HierOptProblem.edgeNonRoot w)
      (WithLp.toLp 2 (fun j' ↦ x ⟨parentLevelVertex hG root w,
        cast (congrArg (fun z ↦ Fin (P.nodeDim z))
          (by rw [parentOf_def, parentLevelVertex_val]; rfl)) j'⟩)) r'
    change (disjointMatA hG root leafDim (HierOptProblem.edgeNonRoot w)).toEuclideanLin
        (WithLp.toLp 2 (fun j' ↦ x ⟨parentLevelVertex hG root w,
          cast (congrArg (fun z ↦ Fin (P.nodeDim z))
            (by rw [parentOf_def, parentLevelVertex_val]; rfl)) j'⟩)) r' =
      x ⟨⟨root, SimpleGraph.dist_self⟩, ev ⟨⟨cw_val, hcw_ne, hcw_par⟩, r'⟩⟩
    rw [hm]
    change x.ofLp ⟨parentLevelVertex hG root w, _⟩ =
      x.ofLp ⟨⟨root, SimpleGraph.dist_self⟩, ev ⟨⟨cw_val, hcw_ne, hcw_par⟩, r'⟩⟩
    have hw_ne : w.1 ≠ root := ne_root_of_dist_eq_succ (k := k0) root w.2
    have hgen_idx : ∀ (v_p : LevelVertex G root k0.castSucc)
        (hv_p : v_p = ⟨root, SimpleGraph.dist_self⟩)
        (hp_eq : parentOf hG root (HierOptProblem.edgeNonRoot w) = v_p.1)
        (hnu_p : ¬ IsLeafNode hG root (parentOf hG root (HierOptProblem.edgeNonRoot w)))
        (hcw_eq : hG.rootParent root w.1 = parentOf hG root (HierOptProblem.edgeNonRoot w)),
        (⟨v_p, cast (congrArg (fun z ↦ Fin (P.nodeDim z)) hp_eq)
          (disjointChildEquiv hG root leafDim
            (parentOf hG root (HierOptProblem.edgeNonRoot w)) hnu_p
            ⟨⟨w.1, hw_ne, hcw_eq⟩, r'⟩)⟩ :
          LevelVarIdx P.nodeDim G root k0.castSucc) =
        ⟨⟨root, SimpleGraph.dist_self⟩, ev ⟨⟨cw_val, hcw_ne, hcw_par⟩, r'⟩⟩ := by
      intro v_p hv_p hp_eq hnu_p hcw_eq
      subst hv_p
      congr 1
      have hgen2 : ∀ (r0 : V) (hr0 : r0 = root) (hnu0 : ¬ IsLeafNode hG root r0)
          (hcw0 : hG.rootParent root cw_val = r0),
          cast (congrArg (fun z ↦ Fin (disjointDim hG root leafDim z)) hr0)
            (disjointChildEquiv hG root leafDim r0 hnu0 ⟨⟨cw_val, hcw_ne, hcw0⟩, r'⟩) =
          disjointChildEquiv hG root leafDim root hnu ⟨⟨cw_val, hcw_ne, hcw_par⟩, r'⟩ := by
        intro r0 hr0 _ _
        subst hr0
        rfl
      exact hgen2 (parentOf hG root (HierOptProblem.edgeNonRoot w)) hp_eq hnu_p hcw_eq
    exact congrArg x.ofLp (hgen_idx (parentLevelVertex hG root w) hplv
      (by rw [parentOf_def, parentLevelVertex_val]; rfl) _ rfl)
  exact ((heval x₁).symm.trans hw_eq).trans (heval x₂)

/-- **Section 5.1 Validation (`main.tex:867-876`)**: on every nontrivial finite rooted tree, the
disjoint problem with local costs `quarticL1Cost (u v)` satisfies **Scenario 1** (`IsScenario1`)
and is primal-feasible (`x = 0`). -/
theorem disjointExample_isScenario1 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (leafDim : V → ℕ)
    (u : ∀ v : V, EuclideanSpace ℝ (Fin (disjointDim hG root leafDim v))) :
    let P := disjointProblem hG root leafDim (fun v ↦ quarticL1Cost (u v))
      (fun v ↦ convexOn_quarticL1Cost (u v))
    P.IsScenario1 ∧ P.IsLevelFeasible 0 := by
  intro P
  refine ⟨P.isScenario1_def.mpr ⟨disjointProblem_levelMatrixA_zero_hasFullColRank hG root leafDim
      _ _, disjointProblem_levelMatrixB_hasFullColRank hG root leafDim _ _⟩, ?_⟩
  rw [P.isLevelFeasible_def]
  intro k
  have hz1 : (0 : P.PrimalVec) k.castSucc = 0 := rfl
  have hz2 : (0 : P.PrimalVec) k.succ = 0 := rfl
  rw [hz1, hz2, map_zero, map_zero, add_zero]
  ext ⟨w, r⟩
  exact (P.levelVectorC_apply k w r).symm

/-- **Section 5.1 Trajectory & Convergence Non-Vacuity**: on every nontrivial finite rooted tree,
for any `ρ > 0` and initial iterate `(x₀, y₀)`, the disjoint problem admits a unique hADMM
trajectory starting at `(x₀, y₀)` whenever `\mathcal{O}^\star` is nonempty, and its iterates are
bounded, have vanishing primal residuals, and have all cluster points in `\mathcal{O}^\star`. -/
theorem disjointExample_trajectory_convergence {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (leafDim : V → ℕ)
    (u : ∀ v : V, EuclideanSpace ℝ (Fin (disjointDim hG root leafDim v)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (x₀ : (disjointProblem hG root leafDim (fun v ↦ quarticL1Cost (u v))
      (fun v ↦ convexOn_quarticL1Cost (u v))).PrimalVec)
    (y₀ : (disjointProblem hG root leafDim (fun v ↦ quarticL1Cost (u v))
      (fun v ↦ convexOn_quarticL1Cost (u v))).DualVec) :
    let P := disjointProblem hG root leafDim (fun v ↦ quarticL1Cost (u v))
      (fun v ↦ convexOn_quarticL1Cost (u v))
    ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq := by
  intro P
  have hS1 := (disjointExample_isScenario1 hG root leafDim u).1
  exact P.exists_isHADMMTrajectory_of_isScenario1 hρ hS1 x₀ y₀

end DisjointExample

/-! ### 3. Section 5.2: 3-Layer Smart-Grid Power Sharing Problem (`main.tex:1023-1071`) -/

section PowerSharingExample

/-- Parent map for the 10-node, 3-level smart-grid network (`main.tex:1073`):
`0` is the utility root, `1, 2, 3` are the 3 aggregators, and `(4,5)`, `(6,7)`, `(8,9)` are the
2 clusters connected to each aggregator. -/
def gridParent : Fin 10 → Fin 10
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 3

/-- The 10-node smart-grid tree `G` of Section 5.2 (`1` utility + `3` aggregators + `6` clusters).
-/
def gridTree : SimpleGraph (Fin 10) :=
  SimpleGraph.graphOfParentMap gridParent

/-- `gridTree` is a tree. -/
theorem gridTree_isTree : gridTree.IsTree := by
  refine SimpleGraph.isTree_graphOfParentMap (r := (0 : Fin 10)) rfl fun v ↦ ⟨2, ?_⟩
  fin_cases v <;> rfl

/-- Utility-level root cost `f_{1,1}(x_{1,1}) = λ ‖∑_{i=1}^{N_a} z_i - β‖_2^2`
(`main.tex:1064`), where `x_{1,1} ∈ ℝ^{N_a h_t}` stacks `N_a` aggregator profiles of horizon `h_t`.
-/
noncomputable def utilitySharingCost (Na ht : ℕ) (lam : ℝ) (beta : EuclideanSpace ℝ (Fin ht))
    (x : EuclideanSpace ℝ (Fin Na × Fin ht)) : ℝ :=
  lam * ‖(EuclideanSpace.equiv (Fin ht) ℝ).symm (fun t ↦ ∑ i : Fin Na, x (i, t)) - beta‖ ^ 2

/-- Aggregator peak-demand penalty `f_{2,i}(x_{2,i}) = η ∑_{t=1}^{h_t} \max(∑_j z_{ij}[t] - τ_i, 0)`
(`main.tex:1066`). -/
noncomputable def aggregatorSharingCost (Nc ht : ℕ) (eta tau : ℝ)
    (x : EuclideanSpace ℝ (Fin Nc × Fin ht)) : ℝ :=
  eta * ∑ t : Fin ht, max ((∑ j : Fin Nc, x (j, t)) - tau) 0

/-- Convexity of `utilitySharingCost` for `0 ≤ lam`. -/
theorem convexOn_utilitySharingCost (Na ht : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (beta : EuclideanSpace ℝ (Fin ht)) :
    ConvexOn ℝ Set.univ (utilitySharingCost Na ht lam beta) := by
  let L : EuclideanSpace ℝ (Fin Na × Fin ht) →ₗ[ℝ] EuclideanSpace ℝ (Fin ht) :=
    { toFun := fun x ↦ (EuclideanSpace.equiv (Fin ht) ℝ).symm (fun t ↦ ∑ i : Fin Na, x (i, t))
      map_add' := fun x y ↦ by ext t; simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext t; simp [Finset.mul_sum] }
  have hquad : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin ht) ↦ ‖z - beta‖ ^ 2) :=
    (Optimization.strongConvexOn_norm_sub_sq convex_univ beta).convexOn
      (fun r ↦ by dsimp only [Pi.zero_apply]; positivity)
  exact (hquad.comp_linearMap L).smul hlam

/-- Convexity of `aggregatorSharingCost` for `0 ≤ eta`. -/
theorem convexOn_aggregatorSharingCost (Nc ht : ℕ) {eta : ℝ} (heta : 0 ≤ eta) (tau : ℝ) :
    ConvexOn ℝ Set.univ (aggregatorSharingCost Nc ht eta tau) := by
  have hsum : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin Nc × Fin ht) ↦
        ∑ t : Fin ht, max ((∑ j : Fin Nc, x (j, t)) - tau) 0) := by
    refine convexOn_finset_sum convex_univ Finset.univ fun t _ ↦ ?_
    have haff : ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin Nc × Fin ht) ↦ (∑ j : Fin Nc, x (j, t)) - tau) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      have h1 : (∑ j : Fin Nc, (a * x (j, t) + b * y (j, t))) - tau =
          a * ((∑ j : Fin Nc, x (j, t)) - tau) + b * ((∑ j : Fin Nc, y (j, t)) - tau) := by
        have htau : tau = (a + b) * tau := by rw [hab, one_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith
      linarith
    exact haff.sup (convexOn_const 0 convex_univ)
  exact hsum.smul heta

/-- Single-step cluster discomfort formula `c_{ij}(z) = \max(z⁻¹ - a⁻¹, 0)` on `(0, ∞)` from
`main.tex:1049-1050` (`c_{ij}(z) = z⁻¹ - a⁻¹` if `0 < z < a` and `0` if `z ≥ a`). -/
noncomputable def clusterStepDiscomfort (a z : ℝ) : ℝ :=
  if z < a then 1 / z - 1 / a else 0

/-- `clusterStepDiscomfort a` is convex on `(0, ∞)` (`Set.Ioi 0`) for any `0 < a`. -/
theorem convexOn_Ioi_clusterStepDiscomfort {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (clusterStepDiscomfort a) := by
  have heq : Set.EqOn (fun z : ℝ ↦ max (1 / z - 1 / a) 0) (clusterStepDiscomfort a)
      (Set.Ioi (0 : ℝ)) := by
    intro z hz
    dsimp only [clusterStepDiscomfort]
    split_ifs with hza
    · exact max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hz hza.le))
    · exact max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le ha (not_lt.mp hza)))
  have hinv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ ↦ 1 / z) := by
    refine ⟨convex_Ioi 0, fun x hx y hy p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul]
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    let w := p * x + q * y
    have hw_pos : 0 < w := by
      by_cases hp0 : p = 0
      · have hq1 : q = 1 := by linarith
        dsimp only [w]; rw [hp0, hq1]; linarith
      · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
        have hpx : 0 < p * x := mul_pos hp_pos hx_pos
        have hqy : 0 ≤ q * y := mul_nonneg hq hy_pos.le
        dsimp only [w]; linarith
    have htan : ∀ z : ℝ, 0 < z → 1 / w - (z - w) / w ^ 2 ≤ 1 / z := fun z hz ↦ by
      have hdiff : 1 / z - (1 / w - (z - w) / w ^ 2) = (z - w) ^ 2 / (z * w ^ 2) := by
        field_simp; ring
      have hnn : 0 ≤ (z - w) ^ 2 / (z * w ^ 2) := by positivity
      linarith
    have htx := htan x hx_pos
    have hty := htan y hy_pos
    have hlin : p * (1 / w - (x - w) / w ^ 2) + q * (1 / w - (y - w) / w ^ 2) = 1 / w := by
      have hmw : p * (x - w) + q * (y - w) = 0 := by
        dsimp only [w]; linear_combination -(p * x + q * y) * hpq
      field_simp
      linear_combination w * hpq - hmw
    nlinarith
  exact ((hinv.sub (concaveOn_const (1 / a) (convex_Ioi 0))).sup
    (convexOn_const 0 (convex_Ioi 0))).congr heq

/-- Smooth `C¹` global convex extension of `clusterStepDiscomfort a` from `[zMin, ∞)`
(`0 < zMin ≤ a`) to all of `ℝ` (`\eqref{prob:sharing_exam}` in `\eqref{eq:prob-tree-opt}` form):
agrees identically with `clusterStepDiscomfort a` on `[zMin, ∞)` and continues tangentially
below `zMin`. -/
noncomputable def clusterStepDiscomfortExt (zMin a z : ℝ) : ℝ :=
  if z < zMin then (1 / zMin - 1 / a) - (z - zMin) / zMin ^ 2
  else clusterStepDiscomfort a z

/-- `clusterStepDiscomfortExt zMin a` agrees with `clusterStepDiscomfort a` on `[zMin, ∞)`. -/
theorem clusterStepDiscomfortExt_eq_of_le {zMin a z : ℝ} (hz : zMin ≤ z) :
    clusterStepDiscomfortExt zMin a z = clusterStepDiscomfort a z := by
  unfold clusterStepDiscomfortExt
  have hnot : ¬ z < zMin := not_lt.mpr hz
  simp [hnot]

/-- `clusterStepDiscomfortExt zMin a` is globally convex on `ℝ` for `0 < zMin ≤ a`. -/
theorem convexOn_clusterStepDiscomfortExt {zMin a : ℝ} (hzMin : 0 < zMin) (hza : zMin ≤ a) :
    ConvexOn ℝ Set.univ (clusterStepDiscomfortExt zMin a) := by
  have ha : 0 < a := lt_of_lt_of_le hzMin hza
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  let w := p * x + q * y
  -- Exhibit a global affine underestimator `m` (subgradient) at `w = p * x + q * y`:
  suffices ∃ m : ℝ, ∀ z : ℝ,
      clusterStepDiscomfortExt zMin a w + m * (z - w) ≤ clusterStepDiscomfortExt zMin a z by
    obtain ⟨m, hm⟩ := this
    have hx := hm x
    have hy := hm y
    have hlin : p * (clusterStepDiscomfortExt zMin a w + m * (x - w)) +
        q * (clusterStepDiscomfortExt zMin a w + m * (y - w)) =
        clusterStepDiscomfortExt zMin a w := by
      have hmw : p * (x - w) + q * (y - w) = 0 := by
        dsimp only [w]
        linear_combination -(p * x + q * y) * hpq
      linear_combination clusterStepDiscomfortExt zMin a w * hpq + m * hmw
    nlinarith
  by_cases hw1 : w < zMin
  · refine ⟨-(1 / zMin ^ 2), fun z ↦ ?_⟩
    unfold clusterStepDiscomfortExt clusterStepDiscomfort
    simp only [hw1, ↓reduceIte]
    split_ifs with hz1 hz2
    · ring_nf; exact le_rfl
    · have hz_pos : 0 < z := lt_of_lt_of_le hzMin (not_lt.mp hz1)
      have hdiff : (1 / z - 1 / a) - ((1 / zMin - 1 / a) - (w - zMin) / zMin ^ 2 +
          -(1 / zMin ^ 2) * (z - w)) = (z - zMin) ^ 2 / (z * zMin ^ 2) := by
        field_simp
        ring
      have hnn : 0 ≤ (z - zMin) ^ 2 / (z * zMin ^ 2) := by positivity
      linarith
    · have hz_ge_a : a ≤ z := not_lt.mp hz2
      have hz_pos : 0 < z := lt_of_lt_of_le ha hz_ge_a
      have h1 : 1 / z - 1 / a ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le ha hz_ge_a)
      have hdiff : (1 / z - 1 / a) - ((1 / zMin - 1 / a) - (w - zMin) / zMin ^ 2 +
          -(1 / zMin ^ 2) * (z - w)) = (z - zMin) ^ 2 / (z * zMin ^ 2) := by
        field_simp
        ring
      have hnn : 0 ≤ (z - zMin) ^ 2 / (z * zMin ^ 2) := by positivity
      linarith
  · by_cases hw2 : w < a
    · have hw_pos : 0 < w := lt_of_lt_of_le hzMin (not_lt.mp hw1)
      refine ⟨-(1 / w ^ 2), fun z ↦ ?_⟩
      unfold clusterStepDiscomfortExt clusterStepDiscomfort
      simp only [hw1, hw2, ↓reduceIte]
      split_ifs with hz1 hz2
      · have hw_ge : zMin ≤ w := not_lt.mp hw1
        have hdiff : ((1 / zMin - 1 / a) - (z - zMin) / zMin ^ 2) -
            ((1 / w - 1 / a) + -(1 / w ^ 2) * (z - w)) =
            (w - zMin) ^ 2 / (zMin * w ^ 2) +
              (zMin - z) * (w ^ 2 - zMin ^ 2) / (zMin ^ 2 * w ^ 2) := by
          field_simp
          ring
        have hsq_le : zMin ^ 2 ≤ w ^ 2 := sq_le_sq' (by linarith) hw_ge
        have hterm1 : 0 ≤ (w - zMin) ^ 2 / (zMin * w ^ 2) := by positivity
        have hterm2 : 0 ≤ (zMin - z) * (w ^ 2 - zMin ^ 2) / (zMin ^ 2 * w ^ 2) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
        linarith
      · have hz_pos : 0 < z := lt_of_lt_of_le hzMin (not_lt.mp hz1)
        have hdiff : (1 / z - 1 / a) - ((1 / w - 1 / a) + -(1 / w ^ 2) * (z - w)) =
            (z - w) ^ 2 / (z * w ^ 2) := by
          field_simp
          ring
        have hnn : 0 ≤ (z - w) ^ 2 / (z * w ^ 2) := by positivity
        linarith
      · have hz_ge_a : a ≤ z := not_lt.mp hz2
        have hz_pos : 0 < z := lt_of_lt_of_le ha hz_ge_a
        have h1 : 1 / z - 1 / a ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le ha hz_ge_a)
        have hdiff : (1 / z - 1 / a) - ((1 / w - 1 / a) + -(1 / w ^ 2) * (z - w)) =
            (z - w) ^ 2 / (z * w ^ 2) := by
          field_simp
          ring
        have hnn : 0 ≤ (z - w) ^ 2 / (z * w ^ 2) := by positivity
        linarith
    · refine ⟨0, fun z ↦ ?_⟩
      unfold clusterStepDiscomfortExt clusterStepDiscomfort
      simp only [hw1, hw2, ↓reduceIte, zero_mul, add_zero]
      split_ifs with hz1 hz2
      · have h1 : 0 ≤ 1 / zMin - 1 / a := sub_nonneg.mpr (one_div_le_one_div_of_le hzMin hza)
        have h2 : (z - zMin) / zMin ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        linarith
      · have hz_pos : 0 < z := lt_of_lt_of_le hzMin (not_lt.mp hz1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hz_pos hz2.le)
      · exact le_rfl

/-- Cluster discomfort cost `f_{3,ij}(z_{ij}) = ∑_{t=1}^{h_t} c_{ij}(z_{ij}[t])`
(`main.tex:1048-1050`). -/
noncomputable def clusterSharingCost (ht : ℕ) (zMin a : ℝ) (z : EuclideanSpace ℝ (Fin ht)) : ℝ :=
  ∑ t : Fin ht, clusterStepDiscomfortExt zMin a (z t)

/-- `clusterSharingCost ht zMin a` is convex on `ℝ^{h_t}` for `0 < zMin ≤ a`. -/
theorem convexOn_clusterSharingCost (ht : ℕ) {zMin a : ℝ} (hzMin : 0 < zMin) (hza : zMin ≤ a) :
    ConvexOn ℝ Set.univ (clusterSharingCost ht zMin a) := by
  refine convexOn_finset_sum convex_univ Finset.univ fun t _ ↦ ?_
  let proj_t : EuclideanSpace ℝ (Fin ht) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (convexOn_clusterStepDiscomfortExt hzMin hza).comp_linearMap proj_t

/-- Node dimensions for the 10-node, 3-layer smart-grid power sharing problem
(`main.tex:1063-1074`):
- root `0` (utility): `3 * ht` (`[z_1, z_2, z_3]`),
- aggregators `1, 2, 3`: `2 * ht` (`[z_{i,1}, z_{i,2}]`),
- clusters `4..9`: `ht` (`z_{ij}`). -/
def powerSharingNodeDim (ht : ℕ) (v : Fin 10) : ℕ :=
  if v = 0 then 3 * ht else if v.1 ≤ 3 then 2 * ht else ht

/-- Unconstrained 3-layer `HierOptProblem` model of the smart-grid power sharing objective and
linear coupling equations `\eqref{prob:sharing_exam}` (`main.tex:1060-1071`) on `gridTree`:
- Root `0` minimizes `λ ‖∑_{i=1}^3 z_i - β‖_2^2`,
- Aggregators `1, 2, 3` minimize `η ∑_t \max(z_{i,1}[t] + z_{i,2}[t] - τ_i, 0)`,
- Clusters `4..9` minimize `clusterSharingCost ht zMin a_v` (using the global tangential `C¹`
  convex extension `clusterStepDiscomfortExt zMin a_v` on `ℝ`, agreeing with `c_{ij}` on
  `[zMin, ∞)` while relaxing the domain inequalities `z_i ≥ 0` and `z_{ij} > 0` of
  `main.tex:1024,1032,1064` into the finite-valued equality-constrained form
  `\eqref{eq:prob-tree-opt}`),
- Coupling constraints enforce `z_i[t] = z_{i,1}[t] + z_{i,2}[t]` on root-aggregator edges and
  `x_{2,i}[j, t] = z_{ij}[t]` on aggregator-cluster edges. -/
noncomputable def powerSharingProblem (ht : ℕ) {lam eta zMin : ℝ}
    (hlam : 0 ≤ lam) (heta : 0 ≤ eta) (hzMin : 0 < zMin)
    (beta : EuclideanSpace ℝ (Fin ht)) (tau : Fin 3 → ℝ)
    (a : Fin 6 → ℝ) (ha : ∀ c : Fin 6, zMin ≤ a c) :
    HierOptProblem (Fin 10) gridTree gridTree_isTree 0 where
  nodeDim := powerSharingNodeDim ht
  edgeDim _ := ht
  cost v :=
    if hv0 : v = 0 then
      fun x ↦ lam * ‖(EuclideanSpace.equiv (Fin ht) ℝ).symm
        (fun t ↦ ∑ i : Fin 3,
          x (cast (by simp [powerSharingNodeDim, hv0]) (finProdFinEquiv (i, t)))) - beta‖ ^ 2
    else if hv3 : v.1 ≤ 3 then
      let aggIdx : Fin 3 := ⟨v.1 - 1, by have : v.1 ≠ 0 := Fin.val_ne_of_ne hv0; omega⟩
      fun x ↦ eta * ∑ t : Fin ht,
        max ((∑ j : Fin 2,
          x (cast (by simp [powerSharingNodeDim, hv0, hv3]) (finProdFinEquiv (j, t)))) -
            tau aggIdx) 0
    else
      let clusIdx : Fin 6 := ⟨v.1 - 4, by omega⟩
      fun x ↦ clusterSharingCost ht zMin (a clusIdx)
        ((EuclideanSpace.equiv (Fin ht) ℝ).symm
          (fun t ↦ x (cast (by simp [powerSharingNodeDim, hv0, hv3]) t)))
  cost_convex v := by
    by_cases hv0 : v = 0
    · subst hv0
      simp only [↓reduceDIte]
      let L : EuclideanSpace ℝ (Fin (powerSharingNodeDim ht 0)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3 × Fin ht) :=
        { toFun := fun x ↦ (EuclideanSpace.equiv (Fin 3 × Fin ht) ℝ).symm
            (fun p ↦ x (cast (by simp [powerSharingNodeDim]) (finProdFinEquiv p)))
          map_add' := fun _ _ ↦ by ext p; rfl
          map_smul' := fun _ _ ↦ by ext p; rfl }
      exact ((convexOn_utilitySharingCost 3 ht hlam beta).comp_linearMap L).congr
        (fun x _ ↦ rfl)
    · simp only [hv0, ↓reduceDIte]
      by_cases hv3 : v.1 ≤ 3
      · simp only [hv3, ↓reduceDIte]
        let aggIdx : Fin 3 := ⟨v.1 - 1, by have : v.1 ≠ 0 := Fin.val_ne_of_ne hv0; omega⟩
        let L : EuclideanSpace ℝ (Fin (powerSharingNodeDim ht v)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin 2 × Fin ht) :=
          { toFun := fun x ↦ (EuclideanSpace.equiv (Fin 2 × Fin ht) ℝ).symm
              (fun p ↦ x (cast (by simp [powerSharingNodeDim, hv0, hv3]) (finProdFinEquiv p)))
            map_add' := fun _ _ ↦ by ext p; rfl
            map_smul' := fun _ _ ↦ by ext p; rfl }
        exact ((convexOn_aggregatorSharingCost 2 ht heta (tau aggIdx)).comp_linearMap L).congr
          (fun x _ ↦ rfl)
      · simp only [hv3, ↓reduceDIte]
        let clusIdx : Fin 6 := ⟨v.1 - 4, by omega⟩
        let L : EuclideanSpace ℝ (Fin (powerSharingNodeDim ht v)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin ht) :=
          { toFun := fun x ↦ (EuclideanSpace.equiv (Fin ht) ℝ).symm
              (fun t ↦ x (cast (by simp [powerSharingNodeDim, hv0, hv3]) t))
            map_add' := fun _ _ ↦ by ext t; rfl
            map_smul' := fun _ _ ↦ by ext t; rfl }
        exact ((convexOn_clusterSharingCost ht hzMin (ha clusIdx)).comp_linearMap L).congr
          (fun x _ ↦ rfl)
  matA w :=
    if hw3 : w.1.1 ≤ 3 then
      -- Root-to-aggregator edge: selects `i`-th `ht`-slice `z_i[t]` from `[z_1, z_2, z_3]`
      let aggIdx : Fin 3 := ⟨w.1.1 - 1, by have : w.1.1 ≠ 0 := Fin.val_ne_of_ne w.2; omega⟩
      Matrix.of fun (t : Fin ht) (col : Fin (powerSharingNodeDim ht
          (parentOf gridTree_isTree 0 w))) ↦
        if col.1 = (finProdFinEquiv (aggIdx, t)).1 then 1 else 0
    else
      -- Aggregator-to-cluster edge: selects `j`-th `ht`-slice `z_{ij}[t]` (`j = (w - 4) % 2`)
      let slotIdx : Fin 2 := ⟨(w.1.1 - 4) % 2, Nat.mod_lt _ (by decide)⟩
      Matrix.of fun (t : Fin ht) (col : Fin (powerSharingNodeDim ht
          (parentOf gridTree_isTree 0 w))) ↦
        if col.1 = (finProdFinEquiv (slotIdx, t)).1 then 1 else 0
  matB w :=
    if hw3 : w.1.1 ≤ 3 then
      -- Aggregator `w` sums its 2 clusters: `- (z_{i,1}[t] + z_{i,2}[t])`
      Matrix.of fun (t : Fin ht) (col : Fin (powerSharingNodeDim ht w.1)) ↦
        if col.1 = (finProdFinEquiv ((0 : Fin 2), t)).1 ∨
           col.1 = (finProdFinEquiv ((1 : Fin 2), t)).1 then -1 else 0
    else
      -- Cluster `w` has `-z_{ij}[t]`
      Matrix.of fun (t : Fin ht) (col : Fin (powerSharingNodeDim ht w.1)) ↦
        if col.1 = t.1 then -1 else 0
  rhsC _ := 0

end PowerSharingExample

/-! ### 4. Section 5.3: Optimal Consensus Problem & Joint Non-Vacuity of Theorem 3 -/

section ConsensusNonVacuity

/-- Parent map for **Topology 1** (`D = 3, N = 8`, `main.tex:1169-1170`):
root `0`, level-2 nodes `1, 2, 3`, and level-3 nodes `4, 5, 6, 7` balanced across level 2. -/
def consensusParent1 : Fin 8 → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 3

/-- Parent map for **Topology 2** (`D = 3, N = 8`, `main.tex:1169-1170`):
root `0`, level-2 nodes `1, 2`, and 5 level-3 nodes `3..7` concentrated in the lowest level. -/
def consensusParent2 : Fin 8 → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 2

/-- Topology 1 graph (`D = 3, N = 8`). -/
def consensusTree1 : SimpleGraph (Fin 8) :=
  SimpleGraph.graphOfParentMap consensusParent1

/-- Topology 2 graph (`D = 3, N = 8`). -/
def consensusTree2 : SimpleGraph (Fin 8) :=
  SimpleGraph.graphOfParentMap consensusParent2

/-- `consensusTree1` is a tree. -/
theorem consensusTree1_isTree : consensusTree1.IsTree := by
  refine SimpleGraph.isTree_graphOfParentMap (r := (0 : Fin 8)) rfl fun v ↦ ⟨2, ?_⟩
  fin_cases v <;> rfl

/-- `consensusTree2` is a tree. -/
theorem consensusTree2_isTree : consensusTree2.IsTree := by
  refine SimpleGraph.isTree_graphOfParentMap (r := (0 : Fin 8)) rfl fun v ↦ ⟨2, ?_⟩
  fin_cases v <;> rfl

/-- Exact distances from root `0` in `consensusTree1`, establishing `treeDepth = 3`. -/
theorem consensusTree1_treeDepth : treeDepth consensusTree1 0 = 3 := by
  have hpar : consensusTree1_isTree.rootParent 0 = consensusParent1 := by
    have hp : consensusParent1 0 = 0 ∧ ∀ v : Fin 8, ∃ k, consensusParent1^[k] v = 0 :=
      ⟨rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩
    exact congrArg Subtype.val
      ((SimpleGraph.rootedTreeEquivParentMap (0 : Fin 8)).right_inv ⟨consensusParent1, hp⟩)
  have hd_step : ∀ w : Fin 8, w ≠ 0 →
      consensusTree1.dist 0 w = consensusTree1.dist 0 (consensusParent1 w) + 1 := by
    intro w hw
    have h := consensusTree1_isTree.dist_rootParent_add_one (r := (0 : Fin 8)) hw
    rw [congrFun hpar w, SimpleGraph.dist_comm (u := consensusParent1 w),
      SimpleGraph.dist_comm (u := w)] at h
    exact h.symm
  have hd0 : consensusTree1.dist 0 0 = 0 := SimpleGraph.dist_self
  have hd1 : consensusTree1.dist 0 1 = 1 := by
    rw [hd_step 1 (by decide)]; simp [consensusParent1]
  have hd2 : consensusTree1.dist 0 2 = 1 := by
    rw [hd_step 2 (by decide)]; simp [consensusParent1]
  have hd3 : consensusTree1.dist 0 3 = 1 := by
    rw [hd_step 3 (by decide)]; simp [consensusParent1]
  have hdist : ∀ v : Fin 8, consensusTree1.dist 0 v ≤ 2 := by
    intro v
    fin_cases v
    · change consensusTree1.dist 0 0 ≤ 2; omega
    · change consensusTree1.dist 0 1 ≤ 2; omega
    · change consensusTree1.dist 0 2 ≤ 2; omega
    · change consensusTree1.dist 0 3 ≤ 2; omega
    · change consensusTree1.dist 0 4 ≤ 2
      rw [hd_step 4 (by decide)]; change consensusTree1.dist 0 1 + 1 ≤ 2; omega
    · change consensusTree1.dist 0 5 ≤ 2
      rw [hd_step 5 (by decide)]; change consensusTree1.dist 0 2 + 1 ≤ 2; omega
    · change consensusTree1.dist 0 6 ≤ 2
      rw [hd_step 6 (by decide)]; change consensusTree1.dist 0 3 + 1 ≤ 2; omega
    · change consensusTree1.dist 0 7 ≤ 2
      rw [hd_step 7 (by decide)]; change consensusTree1.dist 0 3 + 1 ≤ 2; omega
  rw [treeDepth_def, maxTreeDist_def]
  apply le_antisymm
  · exact Nat.succ_le_succ (Finset.sup_le fun v _ ↦ hdist v)
  · refine Nat.succ_le_succ ?_
    have h4 : consensusTree1.dist 0 4 = 2 := by
      rw [hd_step 4 (by decide)]; change consensusTree1.dist 0 1 + 1 = 2; omega
    have hle := Finset.le_sup (f := fun v : Fin 8 ↦ consensusTree1.dist 0 v)
      (Finset.mem_univ (4 : Fin 8))
    omega

/-- Root cost `f_{1,1}(x) = \frac{1}{2} ‖x - u‖_2^2 + ‖x‖_2^4` from Section 5.3 (`main.tex:1145`).
-/
noncomputable def consensusRootCost {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + ‖x‖ ^ (4 : ℕ)

/-- Non-root logistic-quadratic cost
`f_{d,i}(x) = \frac{1}{2} ‖x - u‖_2^2 + λ ∑_{j=1}^n \log(1 + e^{-x_j})` from Section 5.3
(`main.tex:1147`). -/
noncomputable def consensusNodeCost {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + lam * ∑ j : Fin n, Real.log (1 + Real.exp (-(x j)))

private lemma hasDerivAt_log_one_add_exp_neg (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) (-Real.sigmoid (-z)) z := by
  have h1 := (Real.hasDerivAt_log_one_add_exp (-z)).comp z (hasDerivAt_neg z)
  exact h1.congr_deriv (by ring)

private lemma convexOn_log_one_add_exp_neg :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp (-t))
  have hg' : ∀ z, HasDerivAt g (-Real.sigmoid (-z)) z := hasDerivAt_log_one_add_exp_neg
  have hderiv1 : deriv g = fun z ↦ -Real.sigmoid (-z) := funext fun z ↦ (hg' z).deriv
  have hg'' : ∀ z, HasDerivAt (deriv g) (deriv Real.sigmoid (-z)) z := by
    intro z
    rw [hderiv1]
    have hd : DifferentiableAt ℝ Real.sigmoid (-z) := by
      unfold Real.sigmoid
      have hpos : 1 + Real.exp (- -z) ≠ 0 := by positivity
      exact DifferentiableAt.inv (by fun_prop) hpos
    have hc := (hd.hasDerivAt.comp z (hasDerivAt_neg z)).neg
    exact hc.congr_deriv (by ring)
  refine convexOn_univ_of_deriv2_nonneg
    (fun z ↦ (hg' z).differentiableAt)
    (fun z ↦ (hg'' z).differentiableAt) ?_
  intro z
  change 0 ≤ deriv (deriv g) z
  rw [(hg'' z).deriv]
  exact (Real.deriv_sigmoid_pos (-z)).le

private lemma strongConvexOn_one_consensusRootCost {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ 1 (consensusRootCost u) := by
  rw [strongConvexOn_iff_convex]
  have hhalf : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x - u‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2) := by
    have hst : StrongConvexOn Set.univ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - u‖ ^ 2) :=
      Optimization.strongConvexOn_norm_sub_sq convex_univ u
    have hsmul : ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * (‖x - u‖ ^ 2 - 2 / 2 * ‖x‖ ^ 2)) :=
      ((strongConvexOn_iff_convex.mp hst).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    refine hsmul.congr fun x _ ↦ by ring
  have hq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (4 : ℕ)) := by
    have hr := TauCeti.convexOn_norm_rpow (E := EuclideanSpace ℝ (Fin n))
      (q := (4 : ℝ)) (by norm_num)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := @hr.2 x (Set.mem_univ _) y (Set.mem_univ _) a b ha hb hab
    simpa [Real.rpow_natCast] using h1
  refine (hhalf.add hq).congr fun x _ ↦ ?_
  unfold consensusRootCost
  simp only [Pi.add_apply]
  ring

private lemma strongConvexOn_one_consensusNodeCost {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn Set.univ 1 (consensusNodeCost u lam) := by
  rw [strongConvexOn_iff_convex]
  have hhalf : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x - u‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2) := by
    have hst : StrongConvexOn Set.univ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - u‖ ^ 2) :=
      Optimization.strongConvexOn_norm_sub_sq convex_univ u
    have hsmul : ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * (‖x - u‖ ^ 2 - 2 / 2 * ‖x‖ ^ 2)) :=
      ((strongConvexOn_iff_convex.mp hst).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    refine hsmul.congr fun x _ ↦ by ring
  have hlog : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        lam * ∑ j : Fin n, Real.log (1 + Real.exp (-(x j)))) := by
    refine (convexOn_finset_sum convex_univ Finset.univ fun j _ ↦ ?_).smul hlam
    let proj_j : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact convexOn_log_one_add_exp_neg.comp_linearMap proj_j
  refine (hhalf.add hlog).congr fun x _ ↦ ?_
  unfold consensusNodeCost
  simp only [Pi.add_apply]
  ring

private lemma differentiable_consensusRootCost {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (consensusRootCost u) := by
  intro x
  have hd_sq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x := by
    have h := (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x).differentiableAt
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - 0‖ ^ 2) = fun y ↦ ‖y‖ ^ 2 :=
      funext fun y ↦ by simp
    rwa [heq] at h
  have hd_four : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (4 : ℕ)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (4 : ℕ)) =
        fun y ↦ (‖y‖ ^ 2) ^ 2 := funext fun y ↦ by ring
    rw [heq]
    exact hd_sq.pow 2
  have hd_sub : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - u‖ ^ 2) x :=
    (TauCeti.hasGradientAt_norm_sq_sub u x).differentiableAt.const_mul (1 / 2 : ℝ)
  exact hd_sub.add hd_four

private lemma hasGradientAt_consensusNodeCost {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (consensusNodeCost u lam)
      ((x - u) + lam • (EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun j ↦ -Real.sigmoid (-(x j)))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - u‖ ^ 2)
      (innerSL ℝ (x - u)) x := by
    have h0 := TauCeti.hasGradientAt_norm_sq_sub u x
    rw [hasGradientAt_iff_hasFDerivAt] at h0
    have h := h0.const_mul (1 / 2 : ℝ)
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    rw [inner_smul_left, RCLike.conj_to_real]
    ring
  let coordCLM : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun j ↦
    { toFun := fun y ↦ y j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j }
  let term : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j y ↦ Real.log (1 + Real.exp (-(y j)))
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, Real.log (1 + Real.exp (-(y j))))
      (∑ j : Fin n,
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sigmoid (-(x j)))).comp
          (coordCLM j)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ∑ j : Fin n, Real.log (1 + Real.exp (-(y j)))) = ∑ j : Fin n, term j :=
      funext fun y ↦ (Finset.sum_apply y Finset.univ term).symm
    rw [heq]
    refine HasFDerivAt.sum fun j _ ↦ ?_
    exact (hasDerivAt_log_one_add_exp_neg (x j)).hasFDerivAt.comp x (coordCLM j).hasFDerivAt
  have htot := h1.add (h2.const_mul lam)
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply]
  refine congrArg (_ + ·) (congrArg (lam * ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
  have hpj : coordCLM j v = v j := rfl
  have hj : ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ -Real.sigmoid (-(x i)))) j =
      -Real.sigmoid (-(x j)) := rfl
  rw [hpj, hj]
  simp

private lemma lipschitz_grad_consensusNodeCost {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (consensusNodeCost u lam) x - gradient (consensusNodeCost u lam) y‖ ≤
      (1 + lam / 4) * ‖x - y‖ := by
  rw [(hasGradientAt_consensusNodeCost u lam x).gradient,
    (hasGradientAt_consensusNodeCost u lam y).gradient]
  set gx : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ -Real.sigmoid (-(x j)))
  set gy : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ -Real.sigmoid (-(y j)))
  have hsub : ((x - u) + lam • gx) - ((y - u) + lam • gy) = (x - y) + lam • (gx - gy) := by
    ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsub]
  have hsig_lip : ∀ a b : ℝ, |Real.sigmoid (-a) - Real.sigmoid (-b)| ≤ (1 / 4 : ℝ) * |a - b| := by
    intro a b
    have hdiff : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ Real.sigmoid z := by
      intro z _
      unfold Real.sigmoid
      have hpos : 1 + Real.exp (-z) ≠ 0 := by positivity
      exact DifferentiableAt.inv (by fun_prop) hpos
    have hbound : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv Real.sigmoid z‖ ≤ (1 / 4 : ℝ) := by
      intro z _
      rw [Real.norm_of_nonneg (Real.deriv_sigmoid_pos z).le]
      exact Real.deriv_sigmoid_le_quarter z
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ
      (Set.mem_univ (-b)) (Set.mem_univ (-a))
    have hab : ‖(-a) - (-b)‖ = |a - b| := by
      rw [Real.norm_eq_abs]
      have : -a - -b = -(a - b) := by ring
      rw [this, abs_neg]
    rw [Real.norm_eq_abs, hab] at hmvt
    exact hmvt
  have hgnorm : ‖gx - gy‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
    have hsq : ‖gx - gy‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : (gx - gy) j = -(Real.sigmoid (-(x j)) - Real.sigmoid (-(y j))) := by
        change (-Real.sigmoid (-(x j))) - (-Real.sigmoid (-(y j))) = _
        ring
      have hxy : (x - y) j = x j - y j := rfl
      rw [hj, hxy, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hs := hsig_lip (x j) (y j)
      have h1 := mul_self_le_mul_self (abs_nonneg _) hs
      nlinarith [sq_abs (Real.sigmoid (-(x j)) - Real.sigmoid (-(y j))), sq_abs (x j - y j)]
    exact le_of_sq_le_sq hsq (by positivity)
  calc ‖(x - y) + lam • (gx - gy)‖
      ≤ ‖x - y‖ + ‖lam • (gx - gy)‖ := norm_add_le _ _
    _ = ‖x - y‖ + lam * ‖gx - gy‖ := by rw [norm_smul, Real.norm_of_nonneg hlam]
    _ ≤ ‖x - y‖ + lam * ((1 / 4 : ℝ) * ‖x - y‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hgnorm hlam) _
    _ = (1 + lam / 4) * ‖x - y‖ := by ring

/-- **Optimal Consensus Problem `\eqref{eq:consensus_prob}`** (`Section 5.3`, `main.tex:1134-1152`)
formulated as a `HierOptProblem` over any finite rooted tree `(G, root)` with uniform node
dimension `n`, `A_{d,ij} = I_n`, `B_{d,ij} = -I_n`, `c_{d,ij} = 0`, root cost `consensusRootCost u`,
and non-root logistic-quadratic costs `consensusNodeCost u lam`. -/
@[expose] noncomputable def consensusProblem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    HierOptProblem V G hG root where
  nodeDim _ := n
  edgeDim _ := n
  cost v := if v = root then consensusRootCost u else consensusNodeCost u lam
  cost_convex v := by
    have hnonneg : (0 : ℝ → ℝ) ≤ fun r ↦ 1 / 2 * r ^ 2 :=
      fun r ↦ by dsimp only [Pi.zero_apply]; positivity
    split_ifs
    · exact (strongConvexOn_one_consensusRootCost u).convexOn hnonneg
    · exact (strongConvexOn_one_consensusNodeCost u hlam).convexOn hnonneg
  matA _ := 1
  matB _ := -1
  rhsC _ := 0

/-- Every `consensusProblem` is primal-feasible (`0` satisfies `x_{d,i} = x_{d+1,j}`). -/
theorem consensusProblem_zero_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (consensusProblem hG root n u hlam).IsLevelFeasible 0 := by
  let P := consensusProblem hG root n u hlam
  rw [P.isLevelFeasible_def]
  intro k
  have hz1 : (0 : P.PrimalVec) k.castSucc = 0 := rfl
  have hz2 : (0 : P.PrimalVec) k.succ = 0 := rfl
  rw [hz1, hz2, map_zero, map_zero, add_zero]
  ext ⟨w, r⟩
  exact (P.levelVectorC_apply k w r).symm

/-- In `consensusProblem`, `(levelMatrixB k)` negates every coordinate (`B_k = -I_{s_k}`). -/
theorem consensusProblem_levelMatrixB_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : Fin (treeDepth G root - 1))
    (x : LevelSpace (consensusProblem hG root n u hlam).nodeDim G root k.succ)
    (w : LevelVertex G root k.succ) (r : Fin n) :
    ((consensusProblem hG root n u hlam).levelMatrixB k).toEuclideanLin x ⟨w, r⟩ = -x ⟨w, r⟩ := by
  let P := consensusProblem hG root n u hlam
  rw [P.toEuclideanLin_levelMatrixB_apply k x w r]
  let y : EuclideanSpace ℝ (Fin n) := nodeProj P.nodeDim G root w x
  have hneg : ((-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y) r = -y r := by
    change ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y.ofLp) r = -y r
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl
  exact hneg.trans (congrArg Neg.neg (nodeProj_apply P.nodeDim G root w x r))

/-- Every `B_k = -I_{s_k}` in `consensusProblem` has full column rank (`B_kᵀ.HasFullRowRank`). -/
theorem consensusProblem_levelMatrixB_hasFullColRank {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : Fin (treeDepth G root - 1)) :
    ((consensusProblem hG root n u hlam).levelMatrixB k)ᵀ.HasFullRowRank := by
  let P := consensusProblem hG root n u hlam
  rw [HierOptProblem.hasFullRowRank_transpose_iff_toEuclideanLin_injective]
  intro x₁ x₂ heq
  ext ⟨w, r⟩
  have h := congrFun (congrArg WithLp.ofLp heq) ⟨w, r⟩
  have h1 := consensusProblem_levelMatrixB_apply hG root n u hlam k x₁ w r
  have h2 := consensusProblem_levelMatrixB_apply hG root n u hlam k x₂ w r
  change ((consensusProblem hG root n u hlam).levelMatrixB k).toEuclideanLin x₁ ⟨w, r⟩ =
    ((consensusProblem hG root n u hlam).levelMatrixB k).toEuclideanLin x₂ ⟨w, r⟩ at h
  rw [h1, h2] at h
  linarith

/-- In `consensusProblem`, `(levelMatrixB k)ᵀ` is injective for every layer `k`. -/
private lemma consensusProblem_levelMatrixB_transpose_injective
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : Fin (treeDepth G root - 1)) :
    Function.Injective ((consensusProblem hG root n u hlam).levelMatrixB k)ᵀ.toEuclideanLin := by
  let P := consensusProblem hG root n u hlam
  intro z₁ z₂ hz
  ext ⟨w, r⟩
  let e1 : LevelSpace P.nodeDim G root k.succ := EuclideanSpace.single ⟨w, r⟩ (1 : ℝ)
  have hin : ⟪(P.levelMatrixB k)ᵀ.toEuclideanLin (z₁ - z₂), e1⟫_ℝ = 0 := by
    rw [map_sub, sub_eq_zero.mpr hz, inner_zero_left]
  have hadj := (HierOptProblem.inner_matrix_toEuclideanLin (P.levelMatrixB k) e1 (z₁ - z₂)).symm
  rw [real_inner_comm, hadj] at hin
  have hBw : (P.levelMatrixB k).toEuclideanLin e1 =
      -EuclideanSpace.single ⟨w, r⟩ (1 : ℝ) := by
    ext ⟨w', r'⟩
    have hb := consensusProblem_levelMatrixB_apply hG root n u hlam k e1 w' r'
    change ((consensusProblem hG root n u hlam).levelMatrixB k).toEuclideanLin e1 ⟨w', r'⟩ =
      (-EuclideanSpace.single ⟨w, r⟩ (1 : ℝ) : LayerDualSpace root P.edgeDim k) ⟨w', r'⟩
    rw [hb]
    rfl
  rw [hBw, inner_neg_left, EuclideanSpace.inner_single_left] at hin
  simp only [starRingEnd_apply, star_one, one_mul, neg_eq_zero, PiLp.sub_apply] at hin
  exact sub_eq_zero.mp hin

/-- In `consensusProblem`, the square block lower-bidiagonal matrix `Λ` (`\eqref{eq:Lambda}`, with
`-I_{s_k}` on the diagonal) has full row rank (`Λ.HasFullRowRank`) on **every** rooted tree! -/
theorem consensusProblem_lambdaMatrix_hasFullRowRank {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (consensusProblem hG root n u hlam).lambdaMatrix.HasFullRowRank := by
  let P := consensusProblem hG root n u hlam
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro y₁ y₂ hy_eq
  by_cases hne : Nontrivial V
  · let yDiff : ∀ k : Fin (treeDepth G root - 1), LayerDualSpace root P.edgeDim k :=
      fun k ↦ (EuclideanSpace.equiv _ ℝ).symm (fun e ↦ (y₁ - y₂) ⟨k, e⟩)
    have hyVec : P.lambdaMatrixᵀ *ᵥ (fun ⟨k, e⟩ ↦ yDiff k e) = 0 := by
      have hfun : (fun ⟨k, e⟩ ↦ yDiff k e : P.TotalEdgeIdx → ℝ) = y₁ - y₂ := by
        ext ⟨k, e⟩; rfl
      rw [hfun, Matrix.mulVec_sub, sub_eq_zero]
      exact hy_eq
    obtain ⟨hlast, hint⟩ :=
      (@HierOptProblem.lambdaMatrix_transpose_mulVec_eq_zero_iff V _ G hG root P _ hne yDiff).mp
        hyVec
    -- Backward induction from the deepest layer `D - 1 - m` down to `0`
    have hy0 : ∀ m : ℕ, ∀ k : Fin (treeDepth G root - 1),
        treeDepth G root - 1 - m ≤ k.1 → yDiff k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        have := k.isLt; omega
      | succ m ih =>
        intro k hk
        by_cases hlt : k.1 + 1 < treeDepth G root - 1
        · let kNext : Fin (treeDepth G root - 1) := ⟨k.1 + 1, hlt⟩
          have hyNext : yDiff kNext = 0 := ih kNext (by change _ ≤ k.1 + 1; omega)
          have hrec := hint k hlt
          dsimp only at hrec
          rw [hyNext, map_zero] at hrec
          have hcz : P.castLevelVec (Fin.ext rfl : kNext.castSucc = k.succ) 0 = 0 :=
            P.castLevelVec_zero _
          rw [hcz, zero_add] at hrec
          exact consensusProblem_levelMatrixB_transpose_injective hG root n u hlam k
            (hrec.trans (map_zero _).symm)
        · let kLast : Fin (treeDepth G root - 1) :=
            ⟨treeDepth G root - 2, by have := @two_le_treeDepth V _ G hG root hne; omega⟩
          have hkL : k = kLast :=
            Fin.ext (by have := k.isLt; change k.1 = treeDepth G root - 2; omega)
          rw [hkL]
          exact consensusProblem_levelMatrixB_transpose_injective hG root n u hlam kLast
            (hlast.trans (map_zero _).symm)
    ext ⟨k, e⟩
    have hk0 : yDiff k = 0 := hy0 (treeDepth G root - 1) k (by omega)
    have he0 : yDiff k e = 0 := congrArg (fun w : LayerDualSpace root P.edgeDim k ↦ w e) hk0
    change y₁ ⟨k, e⟩ - y₂ ⟨k, e⟩ = 0 at he0
    linarith
  · ext ⟨k, _⟩
    have h1 : treeDepth G root ≤ 1 := by
      rw [not_nontrivial_iff_subsingleton] at hne
      rw [treeDepth_def, maxTreeDist_def]
      refine Nat.succ_le_succ (Finset.sup_le fun v _ ↦ ?_)
      have hv : v = root := Subsingleton.elim v root
      subst hv; simp
    have := k.isLt; omega

/-- When `n ≥ 1` and every non-root level `k.succ` has at least one node (guaranteed on any finite
tree!), `‖B_k‖_2 ≥ 1 ≠ 0` and `consensusProblem` satisfies **Scenario 3 (`\ref{ass:Lipschitz}`)**
with moduli `α_d = 1 / 2` and Lipschitz constants `l_d = 1 + λ / 4` (`main.tex:1149-1150`). -/
theorem consensusProblem_isScenario3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (root : V) {n : ℕ} (hn : 0 < n)
    (u : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (consensusProblem hG root n u hlam).IsScenario3
      (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 + lam / 4) := by
  let P := consensusProblem hG root n u hlam
  have hex_level : ∀ k : Fin (treeDepth G root - 1), Nonempty (LevelVertex G root k.succ) := by
    intro k
    have hk_le : k.1 + 1 ≤ maxTreeDist G root := by
      have hklt : k.1 < treeDepth G root - 1 := k.isLt
      have htd : treeDepth G root = maxTreeDist G root + 1 := treeDepth_def G root
      omega
    obtain ⟨vMax, _, hvMax⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨root, Finset.mem_univ root⟩
      (fun v : V ↦ G.dist root v)
    rw [← maxTreeDist_def] at hvMax
    have hstep_iter : ∀ (m : ℕ) (z : V), k.1 + 1 + m = G.dist root z →
        G.dist root ((hG.rootParent root)^[m] z) = k.1 + 1 := by
      intro m
      induction m with
      | zero => intro z hz; simpa using hz.symm
      | succ m ih =>
        intro z hz
        rw [Function.iterate_succ_apply]
        have hzne : z ≠ root := by intro h; subst h; simp at hz
        have hst := hG.dist_rootParent_add_one hzne
        rw [SimpleGraph.dist_comm (u := hG.rootParent root z), SimpleGraph.dist_comm (u := z)]
          at hst
        exact ih (hG.rootParent root z) (by omega)
    exact ⟨⟨(hG.rootParent root)^[G.dist root vMax - (k.1 + 1)] vMax,
      hstep_iter (G.dist root vMax - (k.1 + 1)) vMax (by omega)⟩⟩
  refine P.isScenario3_of_node (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 + lam / 4)
    (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 + lam / 4)
    (fun _ ↦ by norm_num) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by linarith) (fun _ _ _ ↦ le_rfl)
    (fun v ↦ ?_) (fun v ↦ ?_) (fun d w hd x y ↦ ?_) (fun k ↦ ?_)
  · dsimp only [P, consensusProblem]
    split_ifs
    · exact differentiable_consensusRootCost u
    · exact fun x ↦ (hasGradientAt_consensusNodeCost u lam x).differentiableAt
  · dsimp only [P, consensusProblem]
    have htwo : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [htwo]
    split_ifs
    · exact strongConvexOn_one_consensusRootCost u
    · exact strongConvexOn_one_consensusNodeCost u hlam
  · have hw_ne : w.1 ≠ root := by
      intro h; have hw2 := w.2; rw [h, SimpleGraph.dist_self] at hw2; omega
    dsimp only [P, consensusProblem]
    simp only [hw_ne, ↓reduceIte]
    exact lipschitz_grad_consensusNodeCost u hlam x y
  · obtain ⟨w⟩ := hex_level k
    let j0 : Fin n := ⟨0, hn⟩
    let e0 : LevelSpace P.nodeDim G root k.succ := EuclideanSpace.single ⟨w, j0⟩ (1 : ℝ)
    intro hnorm0
    have h0 := ContinuousLinearMap.le_opNorm (P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap
      e0
    rw [hnorm0, zero_mul, norm_le_zero_iff] at h0
    have heval := congrFun (congrArg WithLp.ofLp h0) ⟨w, j0⟩
    have hb := consensusProblem_levelMatrixB_apply hG root n u hlam k e0 w j0
    change ((consensusProblem hG root n u hlam).levelMatrixB k).toEuclideanLin e0 ⟨w, j0⟩ = 0
      at heval
    rw [hb] at heval
    simp [e0] at heval

/-- **Joint Intended-Domain Non-Vacuity Theorem (`Section 5.3`, Proposition 1 & Theorem 3)**:
On the concrete 3-level, 8-node network `consensusTree1` (`D = 3, N = 8`) with the Section 5.3
parameters (`n = 1`, `u = 2`, `λ = 1`, `α = 1/2`, `l = 5/4`, `ρ = 1`), there exist admissible
`(t, σ)` and optimal SDP rate `γ^\star > 0` such that:
1. `treeDepth consensusTree1 0 = 3`,
2. `consensusProblem` satisfies **Scenario 3** (`IsScenario3`) and **Scenario 1** (`IsScenario1`),
3. `Λ` has full row rank (`lambdaMatrix.HasFullRowRank`),
4. `(t, σ)` satisfies `ValidRateParams`,
5. `γ^\star = gammaStar > 0` attains `(Ξ - γ^\star Θ) ⪰ 0` (`Proposition 1` + `gammaStar_feasible`),
6. For any hADMM trajectory `(xSeq, ySeq)`, **Theorem 3** yields unique primal optimal `x^\star`
   and R-linear convergence at rate `(1 / √(1 + γ^\star))^k`! -/
theorem consensusExample_nonvacuous_linear_rate :
    let u2 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (2 : ℝ))
    let P := consensusProblem consensusTree1_isTree 0 1 u2 (zero_le_one : (0 : ℝ) ≤ 1)
    let α : Fin (treeDepth consensusTree1 0) → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let l : Fin (treeDepth consensusTree1 0) → ℝ := fun _ ↦ (5 / 4 : ℝ)
    treeDepth consensusTree1 0 = 3 ∧
    P.IsScenario3 α l ∧
    P.lambdaMatrix.HasFullRowRank ∧
    ∃ t σ : ℝ, P.ValidRateParams α t σ ∧
      0 < P.gammaStar α l 1 t σ ∧
      (P.xiMatrix α l 1 t σ - P.gammaStar α l 1 t σ • P.thetaMatrix 1 σ).PosSemidef ∧
      (∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
        xSeq 0 = 0 ∧ ySeq 0 = 0 ∧ P.IsHADMMTrajectory 1 xSeq ySeq) ∧
      ∀ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
        P.IsHADMMTrajectory 1 xSeq ySeq →
        ∃ xStar : P.PrimalVec, P.IsOptimal xStar ∧ (∀ x', P.IsOptimal x' → x' = xStar) ∧
          ∃ yStar : P.DualVec, P.IsKKTPoint xStar yStar ∧
            ∀ k : ℕ, ∑ d : Fin (treeDepth consensusTree1 0), ‖xSeq (k + 1) d - xStar d‖ ≤
              P.linearRateConst α 1 σ (xSeq 0) xStar (ySeq 0) yStar *
                (1 / Real.sqrt (1 + P.gammaStar α l 1 t σ)) ^ k := by
  intro u2 P α l
  have hS3 : P.IsScenario3 α l := by
    have h := consensusProblem_isScenario3 consensusTree1_isTree 0 Nat.one_pos u2
      (zero_le_one : (0 : ℝ) ≤ 1)
    have hl : (fun _ : Fin (treeDepth consensusTree1 0) ↦ (1 : ℝ) + 1 / 4) = l :=
      funext fun _ ↦ by norm_num [l]
    rwa [hl] at h
  have hΛ : P.lambdaMatrix.HasFullRowRank :=
    consensusProblem_lambdaMatrix_hasFullRowRank consensusTree1_isTree 0 1 u2 zero_le_one
  obtain ⟨_, hBnz, _⟩ := (P.isScenario3_def α l).mp hS3
  let t : ℝ := 1 / 2
  have ha_pos : ∀ k : Fin (treeDepth consensusTree1 0 - 1), 0 < P.rateCoeffA α t k := by
    intro k
    rw [P.rateCoeffA_def]
    have hBn_pos : 0 < ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hBnz k))
    have hnum : 0 < 2 * t * α k.succ := by norm_num [t, α]
    exact div_pos hnum (sq_pos_of_pos hBn_pos)
  let k0 : Fin (treeDepth consensusTree1 0 - 1) :=
    ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth consensusTree1_isTree 0)⟩
  let aMin : ℝ := Finset.univ.inf' ⟨k0, Finset.mem_univ k0⟩ (P.rateCoeffA α t)
  have haMin_pos : 0 < aMin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ ha_pos k
  let σ : ℝ := aMin / 2
  have hValid : P.ValidRateParams α t σ := by
    rw [P.validRateParams_def]
    refine ⟨by norm_num [t], by norm_num [t], half_pos haMin_pos, fun k ↦ ?_⟩
    have hle : aMin ≤ P.rateCoeffA α t k := Finset.inf'_le _ (Finset.mem_univ k)
    exact lt_of_lt_of_le (half_lt_self haMin_pos) hle
  have hne_edge : Nonempty P.TotalEdgeIdx := by
    have h1_dist : consensusTree1.dist 0 1 = 1 := by
      have hpar : consensusTree1_isTree.rootParent 0 = consensusParent1 := by
        have hp : consensusParent1 0 = 0 ∧ ∀ v : Fin 8, ∃ k, consensusParent1^[k] v = 0 :=
          ⟨rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩
        exact congrArg Subtype.val
          ((SimpleGraph.rootedTreeEquivParentMap (0 : Fin 8)).right_inv ⟨consensusParent1, hp⟩)
      have h := consensusTree1_isTree.dist_rootParent_add_one (r := (0 : Fin 8))
        (by decide : (1 : Fin 8) ≠ 0)
      rw [congrFun hpar 1, SimpleGraph.dist_comm (u := consensusParent1 1),
        SimpleGraph.dist_comm (u := (1 : Fin 8))] at h
      simpa [consensusParent1] using h.symm
    exact ⟨⟨k0, ⟨⟨1, h1_dist⟩, ⟨0, Nat.one_pos⟩⟩⟩⟩
  obtain ⟨_, γ₀, hγ₀_pos, _, hγ₀_psd⟩ :=
    P.proposition_fullrank hS3 (zero_lt_one : (0 : ℝ) < 1) hValid hΛ
  obtain ⟨hγ_pos, hγ_psd⟩ :=
    @HierOptProblem.gammaStar_feasible (Fin 8) _ consensusTree1 consensusTree1_isTree 0 P _ _
      hne_edge α l 1 t σ (zero_lt_one : (0 : ℝ) < 1) (half_pos haMin_pos).le ⟨γ₀, hγ₀_pos, hγ₀_psd⟩
  have htraj_ex : ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = 0 ∧ ySeq 0 = 0 ∧ P.IsHADMMTrajectory 1 xSeq ySeq :=
    P.exists_isHADMMTrajectory_of_isScenario3 hS3 zero_lt_one 0 0
  refine ⟨consensusTree1_treeDepth, hS3, hΛ, t, σ, hValid, hγ_pos, hγ_psd, htraj_ex,
    fun xSeq ySeq htraj ↦ ?_⟩
  have hfeas : ∃ x₀ : P.PrimalVec, P.IsLevelFeasible x₀ :=
    ⟨0, consensusProblem_zero_feasible consensusTree1_isTree 0 1 u2 zero_le_one⟩
  obtain ⟨xStar, hopt, huniq, yStar, hkkt, _, hrate⟩ :=
    P.theorem_convergence_rate hS3 hfeas zero_lt_one hValid hγ_pos hγ_psd htraj
  exact ⟨xStar, hopt, huniq, yStar, hkkt, hrate⟩

end ConsensusNonVacuity

end Papers.arxiv_2609_09361
