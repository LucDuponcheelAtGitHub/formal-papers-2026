module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.BacktrackingExpansion
public import Papers.arxiv_2604_25535.PathRowLaws

import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Tree-Tuple Combinatorics, Graph Bounds, and Non-Backtracking vs. AMP Equivalence

Counting bounds for merged-graph tree tuples (**Lemma 15**), connected-graph
vertex/edge bounds for cycle-containing and backtracking tree tuples, Gaussian multi-tree product
expectations, **Proposition 16**, and uniform $L^b$ moment bounds
(Equation (25)) for polynomial AMP iterates $z^l$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_25535.mergedVertices_card_le_mergedEdges_card_add_one`,
  `Papers.arxiv_2604_25535.mergedVertices_card_le_mergedEdges_card_of_cycle`: connected
  merged-graph bounds $|V(G)| \le |E(G)| + 1$ and $|V(G)| \le |E(G)|$ on cycles.
- `Papers.arxiv_2604_25535.lemma_cA`: **Lemma 15**, uniform $O(K_n^{r - 1})$
  bound on bounded-merged-size, support-compatible tree tuples (`SatisfiesAssCard`).
- `Papers.arxiv_2604_25535.treeWeightW_eq_prod_upperTriIdx`,
  `Papers.arxiv_2604_25535.prod_treeWeightW_eq_prod_upperTriIdx`,
  `Papers.arxiv_2604_25535.integrable_prod_treeWeightW`,
  `Papers.arxiv_2604_25535.abs_integral_prod_treeWeightW_le`: upper-triangular weight
  factorization and Gaussian multi-tree moment bounds for `treeWeightW`.
- `Papers.arxiv_2604_25535.prop_indep_amp`: **Proposition 16**,
  $L^{2m}$ rate $O(K_n^{-1})$ between $\check{x}^k_i$, $\check{z}^k_i$, and $z^k_i$.
- `Papers.arxiv_2604_25535.exists_integral_ampZIter_even_pow_le`,
  `Papers.arxiv_2604_25535.exists_integral_abs_ampZIter_rpow_le`,
  `Papers.arxiv_2604_25535.bddAbove_integral_abs_ampZIter_rpow`: uniform $L^b$ moment bounds
  (Equation (25)) for polynomial AMP iterates $z^l_i$.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`: Section 2.3
  (`arxiv.tex`, lines 1773--1884: Lemma 15, Prop. 16, Equation (25)) and Appendix D
  (`arxiv.tex`, lines 2256--2329: proof of Lemma 15).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators Nat

/-! ### Connected merged-graph vertex/edge bounds -/

private noncomputable def reachableVerts {n : ℕ} (E : Finset (Sym2 (Fin n))) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x : Fin n ↦ Relation.ReflTransGen (fun u v ↦ s(u, v) ∈ E) i x

@[simp]
private lemma mem_reachableVerts {n : ℕ} {E : Finset (Sym2 (Fin n))} {i x : Fin n} :
    x ∈ reachableVerts E i ↔ Relation.ReflTransGen (fun u v ↦ s(u, v) ∈ E) i x := by
  classical simp [reachableVerts]

private lemma reachableVerts_symm {n : ℕ} {E : Finset (Sym2 (Fin n))} {i x : Fin n}
    (hx : x ∈ reachableVerts E i) : i ∈ reachableVerts E x := by
  rw [mem_reachableVerts] at hx ⊢
  induction hx with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact .head (by simpa [Sym2.eq_swap] using hstep) ih

private lemma reachableVerts_trans {n : ℕ} {E : Finset (Sym2 (Fin n))} {i x y : Fin n}
    (hx : x ∈ reachableVerts E i) (hy : y ∈ reachableVerts E x) : y ∈ reachableVerts E i :=
  mem_reachableVerts.mpr ((mem_reachableVerts.mp hx).trans (mem_reachableVerts.mp hy))

private lemma reachableVerts_subset_filter {n : ℕ} (E : Finset (Sym2 (Fin n))) (i : Fin n) :
    reachableVerts E i ⊆ reachableVerts (E.filter fun f ↦ ∀ z ∈ f, z ∈ reachableVerts E i) i := by
  intro x hx; rw [mem_reachableVerts] at hx ⊢
  induction hx with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
      refine ih.tail (Finset.mem_filter.mpr ⟨hbc, fun z hz ↦ ?_⟩)
      simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;>
        [exact mem_reachableVerts.mpr hab; exact mem_reachableVerts.mpr (hab.tail hbc)]

private lemma reachableVerts_insert_subset {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (a b i : Fin n) (ha : a ∈ reachableVerts E i) :
    reachableVerts (insert s(a, b) E) i ⊆ reachableVerts E i ∪ reachableVerts E b := by
  intro x hx; rw [mem_reachableVerts] at hx
  induction hx with
  | refl => exact Finset.mem_union_left _ (mem_reachableVerts.mpr .refl)
  | @tail u v _ huv ih =>
      rcases Finset.mem_insert.mp huv with heq | hE
      · have hmem : v ∈ s(a, b) := heq ▸ Sym2.mem_mk_right u v
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ (mem_reachableVerts.mpr .refl)
      · have hs := mem_reachableVerts.mpr (Relation.ReflTransGen.single hE)
        rcases Finset.mem_union.mp ih with hu | hu <;>
          [exact Finset.mem_union_left _ (reachableVerts_trans hu hs);
           exact Finset.mem_union_right _ (reachableVerts_trans hu hs)]

private lemma reachableVerts_insert_of_notMem {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (a b i : Fin n) (ha : a ∉ reachableVerts E i) (hb : b ∉ reachableVerts E i) :
    reachableVerts (insert s(a, b) E) i ⊆ reachableVerts E i := by
  intro x hx; rw [mem_reachableVerts] at hx
  induction hx with
  | refl => exact mem_reachableVerts.mpr .refl
  | @tail u v _ huv ih =>
      rcases Finset.mem_insert.mp huv with heq | hE
      · have hmem : u ∈ s(a, b) := heq ▸ Sym2.mem_mk_left u v
        rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> [exact absurd ih ha; exact absurd ih hb]
      · exact reachableVerts_trans ih (mem_reachableVerts.mpr (.single hE))

private lemma card_reachableVerts_le_add_one {n : ℕ} :
    ∀ (N : ℕ) (E : Finset (Sym2 (Fin n))), E.card = N →
      ∀ i : Fin n, (reachableVerts E i).card ≤ E.card + 1 := by
  classical
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro E hE i; rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · have hsub : reachableVerts (∅ : Finset (Sym2 (Fin n))) i ⊆ {i} := fun x hx ↦ by
          rcases Relation.ReflTransGen.cases_head (mem_reachableVerts.mp hx) with rfl | ⟨_, hm, _⟩
          · exact Finset.mem_singleton_self _
          · simp at hm
        exact (Finset.card_le_card hsub).trans (by simp)
      · let E' := E.erase e
        have hE'_card : E'.card + 1 = E.card := Finset.card_erase_add_one he
        have hE_eq : E = insert e E' := (Finset.insert_erase he).symm
        have hsplit : ∀ a b : Fin n, E = insert s(a, b) E' →
            a ∈ reachableVerts E' i → b ∉ reachableVerts E' i →
            (reachableVerts E i).card ≤ E.card + 1 := fun a b hEab ha hb ↦ by
          let E₁ := E'.filter fun f ↦ ∀ z ∈ f, z ∈ reachableVerts E' i
          let E₂ := E'.filter fun f ↦ ∀ z ∈ f, z ∈ reachableVerts E' b
          have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
            induction f using Sym2.ind with | _ u v =>
            exact hb (reachableVerts_trans ((Finset.mem_filter.mp hf₁).2 u (Sym2.mem_mk_left u v))
              (reachableVerts_symm ((Finset.mem_filter.mp hf₂).2 u (Sym2.mem_mk_left u v))))
          have hsumE : E₁.card + E₂.card ≤ E'.card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card (Finset.union_subset
              (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          have h1 := ih E₁.card (by omega) E₁ rfl i
          have h2 := ih E₂.card (by omega) E₂ rfl b
          have hsub : reachableVerts E i ⊆ reachableVerts E₁ i ∪ reachableVerts E₂ b := by
            rw [hEab]; exact (reachableVerts_insert_subset E' a b i ha).trans
              (Finset.union_subset_union (reachableVerts_subset_filter E' i)
                (reachableVerts_subset_filter E' b))
          have := Finset.card_union_le (reachableVerts E₁ i) (reachableVerts E₂ b)
          have := Finset.card_le_card hsub; omega
        induction e using Sym2.ind with | _ a b =>
        have ih' := ih E'.card (by omega) E' rfl i
        by_cases ha : a ∈ reachableVerts E' i <;> by_cases hb : b ∈ reachableVerts E' i
        · have hsub : reachableVerts E i ⊆ reachableVerts E' i := by
            rw [hE_eq]; exact (reachableVerts_insert_subset E' a b i ha).trans
              (Finset.union_subset Finset.Subset.rfl fun _ hx ↦ reachableVerts_trans hb hx)
          exact (Finset.card_le_card hsub).trans (by omega)
        · exact hsplit a b hE_eq ha hb
        · exact hsplit b a (by simpa [Sym2.eq_swap] using hE_eq) hb ha
        · have := Finset.card_le_card (hE_eq ▸ reachableVerts_insert_of_notMem E' a b i ha hb)
          omega

private noncomputable def treeEdges {d k n : ℕ} (T : PlantedTree d k n) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.image fun u : T.shape.NonRoot ↦
    s(T.label (some u), T.label (T.shape.parent u))

@[simp]
private lemma mem_treeEdges {d k n : ℕ} {T : PlantedTree d k n} {e : Sym2 (Fin n)} :
    e ∈ treeEdges T ↔
      ∃ u : T.shape.NonRoot, s(T.label (some u), T.label (T.shape.parent u)) = e := by
  classical simp [treeEdges]

private lemma tree_edge_mem_mergedEdges {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n)
    (t : Fin b) (u : (Ts t).shape.NonRoot) :
    s((Ts t).label (some u), (Ts t).label ((Ts t).shape.parent u)) ∈ mergedEdges Ts := by
  simp only [mem_mergedEdges, Sym2.lift_mk]; rw [tupleEdgeMult_def]
  exact lt_of_lt_of_le (by rw [edgeMult_def, Finset.card_pos]; exact ⟨u, by simp⟩)
    (Finset.single_le_sum (f := fun m ↦ edgeMult (Ts m) _ _)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))

private lemma treeEdges_subset_mergedEdges {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n)
    (t : Fin b) : treeEdges (Ts t) ⊆ mergedEdges Ts := fun _ he ↦ by
  obtain ⟨u, rfl⟩ := mem_treeEdges.mp he; exact tree_edge_mem_mergedEdges Ts t u

private lemma mergedVertices_subset_reachableVerts {d k n b : ℕ}
    (Ts : Fin b → PlantedTree d k n) (i : Fin n)
    (hroot : ∀ t : Fin b, (Ts t).rootLabel = i) :
    mergedVertices Ts ⊆ reachableVerts (mergedEdges Ts) i := by
  intro x hx; obtain ⟨t, v, rfl⟩ := mem_mergedVertices.mp hx
  have hdepth : ∀ (m : ℕ) (w : (Ts t).shape.Vertex),
      (Ts t).shape.depth w = m → (Ts t).label w ∈ reachableVerts (mergedEdges Ts) i := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro w hm; cases w with
        | none =>
            have h0 : (Ts t).label none = i := hroot t
            rw [h0]; exact mem_reachableVerts.mpr .refl
        | some u =>
            have hdp : (Ts t).shape.depth ((Ts t).shape.parent u) < m := by
              have hsucc := (Ts t).shape.depth_parent_succ u; omega
            have hedge := tree_edge_mem_mergedEdges Ts t u; rw [Sym2.eq_swap] at hedge
            exact reachableVerts_trans (ih _ hdp _ rfl) (mem_reachableVerts.mpr (.single hedge))
  exact hdepth _ v rfl

/-- Connected merged-graph inequality $|V(\boldsymbol{G}(T_1, \ldots, T_b))| \le
|E(\boldsymbol{G}(T_1, \ldots, T_b))| + 1$ for any tuple of planted trees sharing root label
`i`. -/
theorem mergedVertices_card_le_mergedEdges_card_add_one {d k n b : ℕ}
    (Ts : Fin b → PlantedTree d k n) (i : Fin n)
    (hroot : ∀ t : Fin b, (Ts t).rootLabel = i) :
    (mergedVertices Ts).card ≤ (mergedEdges Ts).card + 1 :=
  (Finset.card_le_card (mergedVertices_subset_reachableVerts Ts i hroot)).trans
    (card_reachableVerts_le_add_one (mergedEdges Ts).card (mergedEdges Ts) rfl i)

/-- Strict merged-graph improvement $|V(\boldsymbol{G}(T_1, \ldots, T_b))| \le
|E(\boldsymbol{G}(T_1, \ldots, T_b))|$ whenever the merged graph contains a cycle edge
`s(x, y) ∈ mergedEdges Ts` whose endpoints remain connected after deleting `s(x, y)`. -/
theorem mergedVertices_card_le_mergedEdges_card_of_cycle {d k n b : ℕ}
    (Ts : Fin b → PlantedTree d k n) (i : Fin n)
    (hroot : ∀ t : Fin b, (Ts t).rootLabel = i)
    (hcyc : ∃ x y : Fin n, s(x, y) ∈ mergedEdges Ts ∧
      Relation.ReflTransGen (fun u v ↦ s(u, v) ∈ (mergedEdges Ts).erase s(x, y)) x y) :
    (mergedVertices Ts).card ≤ (mergedEdges Ts).card := by
  classical
  obtain ⟨x, y, he₀, hxy_E'⟩ := hcyc
  let E' := (mergedEdges Ts).erase s(x, y)
  have hE'_card : E'.card + 1 = (mergedEdges Ts).card := Finset.card_erase_add_one he₀
  have hyx_E' : Relation.ReflTransGen (fun u v ↦ s(u, v) ∈ E') y x :=
    mem_reachableVerts.mp (reachableVerts_symm (mem_reachableVerts.mpr hxy_E'))
  have hreach_sub : reachableVerts (mergedEdges Ts) i ⊆ reachableVerts E' i := by
    intro z hz; rw [mem_reachableVerts] at hz ⊢
    induction hz with
    | refl => exact .refl
    | @tail u v _ huv ih =>
        by_cases he : s(u, v) = s(x, y)
        · have hmL : u ∈ s(x, y) := he ▸ Sym2.mem_mk_left u v
          have hmR : v ∈ s(x, y) := he ▸ Sym2.mem_mk_right u v
          simp only [Sym2.mem_iff] at hmL hmR
          rcases hmL with rfl | rfl <;> rcases hmR with rfl | rfl <;>
            [exact ih; exact ih.trans hxy_E'; exact ih.trans hyx_E'; exact ih]
        · exact ih.tail (Finset.mem_erase.mpr ⟨he, huv⟩)
  exact ((Finset.card_le_card (mergedVertices_subset_reachableVerts Ts i hroot)).trans
    ((Finset.card_le_card hreach_sub).trans
      (card_reachableVerts_le_add_one E'.card E' rfl i))).trans_eq hE'_card

/-! ### Path-self-avoiding tree expansion and cycle extraction -/

private def IsSimplePathTree {d : ℕ} : ∀ {k n : ℕ}, PlantedTree d k n → Prop
  | 0, _, _ => True
  | 1, _, _ => True
  | _ + 2, _, T => ∀ a : Fin T.rootArity.1,
      IsSimplePathTree (T.branch a) ∧ ∀ v : (T.branch a).shape.Vertex,
        (T.branch a).label v ≠ T.rootLabel

private noncomputable def simplePathTreesAvoiding (d k n : ℕ) (A : Finset (Fin n)) (i : Fin n) :
    Finset (PlantedTree d k n) := by
  classical exact (barTrees d k n i).filter fun T ↦
    IsSimplePathTree T ∧ ∀ v : T.shape.Vertex, T.label v ∉ A

@[simp]
private lemma mem_simplePathTreesAvoiding {d k n : ℕ} {A : Finset (Fin n)} {i : Fin n}
    {T : PlantedTree d k n} :
    T ∈ simplePathTreesAvoiding d k n A i ↔
      T.rootLabel = i ∧ IsSimplePathTree T ∧ ∀ v : T.shape.Vertex, T.label v ∉ A := by
  classical simp [simplePathTreesAvoiding]

private lemma isNBTTree_of_isSimplePathTree {d : ℕ} :
    ∀ {k n : ℕ} (T : PlantedTree d k n), IsSimplePathTree T → IsNBTTree T
  | 0, _, T, _ => (isNBTTree_iff T).mpr fun _ ↦ T.shape.elim
  | 1, _, T, _ => IsCheckTree.isNBTTree ((isCheckTree_iff T).mpr fun u ↦ by
      rcases T with ⟨S, ℓ, hne⟩; cases S with | leaf c =>
      have h0 := hne u
      rw [(PlantedShape.parent_succ (.leaf c) u).trans (SubtreeShape.parent_leaf c u)] at h0
      cases (u : Unit)
      have hmap : ((SubtreeShape.leaf c).pathTo (some ())).map ℓ = [ℓ none, ℓ (some ())] := rfl
      rw [PlantedShape.pathTo_succ, hmap, List.nodup_cons]
      exact ⟨by simp [h0.symm], List.nodup_singleton _⟩)
  | _ + 2, _, T, hsp => (isNBTTree_branch_iff T).mpr fun a ↦
      ⟨(hsp a).2 (some (T.branch a).shape.rootChild),
        isNBTTree_of_isSimplePathTree (T.branch a) (hsp a).1⟩

private lemma simplePathTrees_subset_nbtTrees (d k n : ℕ) (i : Fin n) :
    simplePathTreesAvoiding d k n ∅ i ⊆ nbtTrees d k n i := fun T hT ↦ by
  obtain ⟨hr, hsp, _⟩ := mem_simplePathTreesAvoiding.mp hT
  exact mem_nbtTrees.mpr ⟨hr, isNBTTree_of_isSimplePathTree T hsp⟩

private lemma consPlantedTree_label_embed {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) (a : Fin m.1)
    (v : Option (Ts a).shape.NonRoot) :
    (consPlantedTree i r hr m Ts hroot).label (embedBranchVertex a v) = (Ts a).label v := by
  cases v with | none => exact (hroot a).symm | some _ => rfl

private lemma cxIter_eq_sum_simplePathTreesAvoiding {d k n : ℕ} {f : Polynomial ℝ}
    (hf : f.natDegree ≤ d) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (A : Finset (Fin n)) (i : Fin n) :
    cxIter f W k A i = ∑ T ∈ simplePathTreesAvoiding d k n A i,
      treeWeightW W T * treeGamma f T * treeCx 0 T := by
  classical
  induction k generalizing A i with
  | zero =>
      simp [Finset.eq_empty_iff_forall_notMem.mpr fun (T : PlantedTree d 0 n) _ ↦ T.shape.elim]
  | succ k ih =>
      by_cases hi : i ∈ A
      · have hemp : simplePathTreesAvoiding d (k + 1) n A i = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦
            (mem_simplePathTreesAvoiding.mp hT).2.2 none
              ((show T.label none = i from (mem_simplePathTreesAvoiding.mp hT).1).symm ▸ hi)
        simp [hi, hemp]
      · cases k with
        | zero =>
            rw [cxIter_succ_of_notMem f W 0 hi]
            have hset : simplePathTreesAvoiding d 1 n A i =
                (barTrees d 1 n i).filter fun T ↦ T.childLabel ∉ insert i A := by
              ext T; simp only [mem_simplePathTreesAvoiding, Finset.mem_filter, mem_barTrees]
              refine ⟨fun ⟨hr, _, hav⟩ ↦ ⟨hr, by
                rw [Finset.mem_insert, not_or]
                exact ⟨hr ▸ T.childLabel_ne_rootLabel, hav (some T.shape.rootChild)⟩⟩,
                fun ⟨hr, hch⟩ ↦ ⟨hr, trivial, fun v ↦ ?_⟩⟩
              rcases v with _ | u
              · exact fun hA ↦ hi (hr ▸ hA)
              · rcases T with ⟨S, ℓ, _⟩; cases S with | leaf c =>
                cases (u : Unit); exact fun hA ↦ hch (Finset.mem_insert_of_mem
                  (by rw [PlantedTree.childLabel_def, SubtreeShape.rootChild_leaf]; exact hA))
            rw [hset, sum_depth_one_bijection i (· ∉ insert i A)]
            have hfilt : (Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ∉ insert i A) =
                Finset.univ.filter (· ∉ insert i A) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              tauto
            rw [← Finset.sum_attach (Finset.univ.filter (· ∉ insert i A))]
            refine Finset.sum_bij (fun r _ ↦ ⟨r.1, hfilt.symm ▸ r.2⟩)
              (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun r _ ↦ ⟨⟨r.1, hfilt ▸ r.2⟩, Finset.mem_attach _ _, rfl⟩) fun r _ ↦ ?_
            simp only [cxIter_zero, ← Polynomial.coeff_zero_eq_eval_zero]; symm
            rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
            · rw [treeWeightW_leafPlantedTree, treeGamma_leafPlantedTree,
                treeCx_zero_leafPlantedTree, hW.apply r.1 i]; simp
            · intro c _ hc0; have hc0' : c.1 ≠ 0 := fun h0 ↦ hc0 (Fin.ext h0)
              simp [treeCx_zero_leafPlantedTree, hc0']
            · exact fun habs ↦ absurd (Finset.mem_univ _) habs
        | succ h =>
            rw [cxIter_succ_of_notMem f W (h + 1) hi]
            let B := simplePathTreesAvoiding d (h + 1) n (insert i A)
            have hset : simplePathTreesAvoiding d (h + 2) n A i =
                (barTrees d (h + 2) n i).filter fun T ↦ T.childLabel ∉ insert i A ∧
                  ∀ a : Fin T.rootArity.1, T.branch a ∈ B T.childLabel := by
              ext T; simp only [mem_simplePathTreesAvoiding, Finset.mem_filter, mem_barTrees, B]
              refine ⟨fun ⟨hr, hsp, hav⟩ ↦ ⟨hr, ?_, fun a ↦ ?_⟩,
                fun ⟨hr, hch, hbr⟩ ↦ ⟨hr, fun a ↦ ?_, ?_⟩⟩
              · rw [Finset.mem_insert, not_or]
                exact ⟨hr ▸ T.childLabel_ne_rootLabel, hav (some T.shape.rootChild)⟩
              · refine ⟨PlantedTree.branch_rootLabel T a, (hsp a).1, fun v ↦ ?_⟩
                rw [Finset.mem_insert, not_or]; refine ⟨hr ▸ (hsp a).2 v, ?_⟩
                cases v with
                | none =>
                    have h0 : (T.branch a).label none = T.label (some T.shape.rootChild) :=
                      PlantedTree.branch_rootLabel T a
                    exact h0 ▸ hav (some T.shape.rootChild)
                | some u =>
                    have hav' : ∀ w : T.shape.Vertex, T.label w ∉ A := hav
                    rw [← consPlantedTree_eta T] at hav'; exact hav' (some (some ⟨a, u⟩))
              · exact ⟨(hbr a).2.1, fun v heq ↦ (hbr a).2.2 v
                  ((hr ▸ heq) ▸ Finset.mem_insert_self i A)⟩
              · suffices ∀ w : T.shape.Vertex, T.label w ∉ A from this
                rw [← consPlantedTree_eta T]; rintro (_ | _ | ⟨a, u⟩)
                · exact fun hA ↦ hi (hr ▸ hA)
                · exact fun hA ↦ hch (Finset.mem_insert_of_mem hA)
                · exact fun hA ↦ (hbr a).2.2 (some u) (Finset.mem_insert_of_mem hA)
            let Φ : PlantedTree d (h + 2) n → ℝ :=
              fun T ↦ treeWeightW W T * treeGamma f T * treeCx 0 T
            let Rset := Finset.univ.filter (· ∉ insert i A)
            rw [hset, (Finset.sum_fiberwise_of_maps_to (t := Rset) (g := fun T ↦ T.childLabel)
              (fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hT).2.1⟩) Φ).symm]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [(Finset.sum_fiberwise_of_maps_to
              (t := (Finset.univ : Finset (Fin (d + 1)))) (g := fun T ↦ T.rootArity)
              (fun _ _ ↦ Finset.mem_univ _) Φ).symm,
              Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf),
              ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hr_ne : r ≠ i := fun hri ↦
              (Finset.mem_filter.mp hr).2 (hri ▸ Finset.mem_insert_self i A)
            have hfib : (∑ T ∈ (((barTrees d (h + 2) n i).filter fun T ↦
                T.childLabel ∉ insert i A ∧ ∀ a, T.branch a ∈ B T.childLabel).filter
                fun T ↦ T.childLabel = r).filter fun T ↦ T.rootArity = m, Φ T) =
                ∑ T ∈ (barTrees d (h + 2) n i).filter (fun T ↦ T.childLabel = r ∧
                  T.rootArity = m ∧ ∀ a : Fin T.rootArity.1, T.branch a ∈ B r), Φ T := by
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext T; simp only [Finset.mem_filter]
              exact ⟨fun ⟨⟨⟨hb, _, hbr⟩, hch⟩, hm⟩ ↦ ⟨hb, hch, hm, hch ▸ hbr⟩,
                fun ⟨hb, hch, hm, hbr⟩ ↦
                  ⟨⟨⟨hb, hch.symm ▸ (Finset.mem_filter.mp hr).2, hch.symm ▸ hbr⟩, hch⟩, hm⟩⟩
            rw [hfib, sum_consPlantedTree_fiber i r hr_ne m (B r)
              (fun U hU ↦ (mem_simplePathTreesAvoiding.mp hU).1) Φ]
            simp only [Φ, treeWeightW_consPlantedTree, treeGamma_consPlantedTree,
              treeCx_zero_consPlantedTree, ih (insert i A) r]
            have hprod : (∑ U ∈ B r, treeWeightW W U * treeGamma f U * treeCx 0 U) ^ m.1 =
                ∑ Ts : (Fin m.1 → ↥(B r)), ∏ a : Fin m.1,
                  (treeWeightW W (Ts a).1 * treeGamma f (Ts a).1 * treeCx 0 (Ts a).1) := by
              rw [← Finset.sum_coe_sort (B r)]
              exact (by simp : (∑ U : ↥(B r), treeWeightW W U.1 * treeGamma f U.1 *
                treeCx 0 U.1) ^ m.1 = ∏ _ : Fin m.1, ∑ U : ↥(B r),
                  treeWeightW W U.1 * treeGamma f U.1 * treeCx 0 U.1).trans (Fintype.prod_sum _)
            rw [hprod, hW.apply i r, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Ts _ ↦ ?_
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring

private lemma parent_eq_none_of_ne_rootChild {d : ℕ} :
    ∀ {h : ℕ} (S : SubtreeShape d h) (w : S.NonRoot), S.parent w = none → w = S.rootChild
  | 0, .leaf c, () => fun _ ↦ (SubtreeShape.rootChild_leaf c).symm
  | _ + 1, .node m ch, w => fun hp ↦ by
      rcases w with _ | ⟨a, u⟩
      · exact (SubtreeShape.rootChild_node m ch).symm
      · rw [SubtreeShape.parent_node_some] at hp
        cases hx : (ch a).parent u <;>
          simp [hx, embedBranchVertex_none, embedBranchVertex_some] at hp

private lemma label_ne_rootLabel_of_isSimplePathTree {d : ℕ} :
    ∀ {k n : ℕ} (T : PlantedTree d k n), IsSimplePathTree T →
      ∀ w : T.shape.NonRoot, T.label (some w) ≠ T.rootLabel
  | 0, _, T, _ => fun _ ↦ T.shape.elim
  | 1, _, T, _ => fun w ↦ by
      have hp : T.shape.parent w = none := by
        rcases T with ⟨S, ℓ, _⟩; cases S with | leaf c => exact SubtreeShape.parent_leaf c w
      have h0 := T.edge_ne w; rw [hp] at h0; exact h0
  | _ + 2, _, T, hsp => by
      have hT := consPlantedTree_eta T; rw [← hT]
      rintro (_ | ⟨a, u⟩) <;> [exact T.childLabel_ne_rootLabel; exact (hsp a).2 (some u)]

private lemma treeEdges_consPlantedTree_root {d h n : ℕ} {i r : Fin n} (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    s(r, i) ∈ treeEdges (consPlantedTree i r hr m Ts hroot) := by
  let T' := consPlantedTree i r hr m Ts hroot
  refine mem_treeEdges.mpr ⟨(none : T'.shape.NonRoot), ?_⟩
  have hp : T'.shape.parent (none : T'.shape.NonRoot) = none :=
    (PlantedShape.parent_succ (SubtreeShape.node m fun b ↦ (Ts b).shape) none).trans
      (SubtreeShape.parent_node_none m _)
  rw [hp]; rfl

private lemma treeEdges_branch_subset {d h n : ℕ} (T : PlantedTree d (h + 2) n)
    (a : Fin T.rootArity.1) : treeEdges (T.branch a) ⊆ treeEdges T := by
  let T' := consPlantedTree T.rootLabel T.childLabel T.childLabel_ne_rootLabel
    T.rootArity T.branch (PlantedTree.branch_rootLabel T)
  have hsub : treeEdges (T.branch a) ⊆ treeEdges T' := by
    intro _ he; obtain ⟨u, rfl⟩ := mem_treeEdges.mp he
    refine mem_treeEdges.mpr ⟨(some ⟨a, u⟩ : T'.shape.NonRoot), ?_⟩
    have hp1 : T'.shape.parent (some ⟨a, u⟩ : T'.shape.NonRoot) =
        embedBranchVertex a ((T.branch a).shape.parent u) :=
      (PlantedShape.parent_succ (SubtreeShape.node T.rootArity fun b ↦ (T.branch b).shape)
        (some ⟨a, u⟩)).trans
        ((SubtreeShape.parent_node_some T.rootArity (fun b ↦ (T.branch b).shape) a u).trans
          (congrArg (embedBranchVertex a) (PlantedShape.parent_succ _ u).symm))
    rw [hp1, consPlantedTree_label_embed]; rfl
  dsimp only [T'] at hsub; rwa [consPlantedTree_eta T] at hsub

private lemma exists_cycle_edge_of_isNBTTree_not_simplePathTree {d : ℕ} :
    ∀ {h n : ℕ} (T : PlantedTree d (h + 1) n),
      IsNBTTree T → ¬ IsSimplePathTree T →
      ∃ x y : Fin n, s(x, y) ∈ treeEdges T ∧
        Relation.ReflTransGen (fun u v ↦ s(u, v) ∈ (treeEdges T).erase s(x, y)) x y
  | 0, _, _, _, hnsp => absurd trivial hnsp
  | _ + 1, n, T, hnbt, hnsp => by
      classical
      have hbr_nbt := (isNBTTree_branch_iff T).mp hnbt
      by_cases hex : ∃ a : Fin T.rootArity.1, ¬ IsSimplePathTree (T.branch a)
      · obtain ⟨a, ha⟩ := hex
        obtain ⟨x, y, hxy, hpath⟩ :=
          exists_cycle_edge_of_isNBTTree_not_simplePathTree (T.branch a) (hbr_nbt a).2 ha
        exact ⟨x, y, treeEdges_branch_subset T a hxy, Relation.ReflTransGen.mono
          (fun _ _ hm ↦ Finset.erase_subset_erase s(x, y) (treeEdges_branch_subset T a) hm)
          _ _ hpath⟩
      · push Not at hex
        have hex_v : ∃ (a : Fin T.rootArity.1) (v : (T.branch a).shape.Vertex),
            (T.branch a).label v = T.rootLabel := by
          by_contra hnone; push Not at hnone; exact hnsp fun a ↦ ⟨hex a, hnone a⟩
        obtain ⟨a, v, hv⟩ := hex_v; let B := T.branch a
        have hB_rt : B.rootLabel = T.childLabel := PlantedTree.branch_rootLabel T a
        cases v with
        | none => exact absurd (hB_rt.symm.trans hv) T.childLabel_ne_rootLabel
        | some u =>
            let Uset :=
              Finset.univ.filter fun w : B.shape.NonRoot ↦ B.label (some w) = T.rootLabel
            obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := Uset.exists_min_image
              (fun w ↦ B.shape.depth (some w)) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
            let e₀ : Sym2 (Fin n) := s(T.childLabel, T.rootLabel)
            have hreach : ∀ (m : ℕ) (w : B.shape.NonRoot), B.shape.depth (some w) = m →
                (∀ z : B.shape.NonRoot, B.shape.depth (some z) < B.shape.depth (some w) →
                  B.label (some z) ≠ T.rootLabel) →
                Relation.ReflTransGen (fun x y ↦ s(x, y) ∈ (treeEdges B).erase e₀)
                  (B.label (some w)) T.childLabel := by
              intro m; induction m using Nat.strong_induction_on with
              | ind m ih =>
                  intro w hmw hmin; cases hpw : B.shape.parent w with
                  | none =>
                      have hw_rc := parent_eq_none_of_ne_rootChild
                        B.shape w (by rw [← PlantedShape.parent_succ, hpw])
                      have hne_e0 : s(B.label (some w), T.childLabel) ≠ e₀ := fun heq ↦ by
                        have hmL : B.label (some w) ∈ e₀ := heq ▸ Sym2.mem_mk_left _ _
                        simp only [e₀, Sym2.mem_iff, show B.label (some w) = B.childLabel by
                          rw [hw_rc]; rfl] at hmL
                        rcases hmL with h1 | h2
                        · exact B.childLabel_ne_rootLabel (h1.trans hB_rt.symm)
                        · exact (hbr_nbt a).1 h2
                      exact .single (Finset.mem_erase.mpr
                        ⟨hne_e0, mem_treeEdges.mpr ⟨w, by rw [hpw]; exact congrArg _ hB_rt⟩⟩)
                  | some p =>
                      have hdp : B.shape.depth (some p) < B.shape.depth (some w) := by
                        have hs := B.shape.depth_parent_succ w; rw [hpw] at hs; omega
                      have hne_e0 : s(B.label (some w), B.label (some p)) ≠ e₀ := fun heq ↦ by
                        have hmR : B.label (some p) ∈ e₀ := heq ▸ Sym2.mem_mk_right _ _
                        simp only [e₀, Sym2.mem_iff] at hmR
                        rcases hmR with h1 | h2
                        · exact label_ne_rootLabel_of_isSimplePathTree B (hex a) p (hB_rt ▸ h1)
                        · exact hmin p hdp h2
                      exact .head (Finset.mem_erase.mpr
                        ⟨hne_e0, mem_treeEdges.mpr ⟨w, by rw [hpw]⟩⟩)
                        (ih _ (hmw ▸ hdp) p rfl fun z hz ↦ hmin z (hz.trans hdp))
            have hpathB := hreach _ u₀ rfl fun z hz hzl ↦ by
              have hle := hu₀_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzl⟩); omega
            rw [(Finset.mem_filter.mp hu₀_mem).2] at hpathB
            have hrt_mem : s(T.rootLabel, T.childLabel) ∈ treeEdges T := by
              have h0 := treeEdges_consPlantedTree_root T.childLabel_ne_rootLabel T.rootArity
                T.branch (PlantedTree.branch_rootLabel T)
              rw [consPlantedTree_eta T] at h0; rwa [Sym2.eq_swap]
            exact ⟨T.rootLabel, T.childLabel, hrt_mem, Relation.ReflTransGen.mono (fun _ _ hm ↦
              (Sym2.eq_swap : e₀ = s(T.rootLabel, T.childLabel)) ▸
                Finset.erase_subset_erase e₀ (treeEdges_branch_subset T a) hm) _ _ hpathB⟩

private lemma mergedVertices_card_le_mergedEdges_card_of_nbt_not_simple {d k n b : ℕ}
    (Ts : Fin b → PlantedTree d k n) (i : Fin n)
    (hroot : ∀ t : Fin b, (Ts t).rootLabel = i)
    (hmem : ∃ t : Fin b, IsNBTTree (Ts t) ∧ ¬ IsSimplePathTree (Ts t)) :
    (mergedVertices Ts).card ≤ (mergedEdges Ts).card := by
  obtain ⟨t₀, hnbt, hnsp⟩ := hmem
  cases k with
  | zero => exact False.elim ((Ts t₀).shape.elim)
  | succ _ =>
      obtain ⟨x, y, hxy, hpath⟩ :=
        exists_cycle_edge_of_isNBTTree_not_simplePathTree (Ts t₀) hnbt hnsp
      have hsub := Finset.erase_subset_erase s(x, y) (treeEdges_subset_mergedEdges Ts t₀)
      exact mergedVertices_card_le_mergedEdges_card_of_cycle Ts i hroot
        ⟨x, y, treeEdges_subset_mergedEdges Ts t₀ hxy,
          Relation.ReflTransGen.mono (fun _ _ hm ↦ hsub hm) _ _ hpath⟩

/-! ### Lemma 15: Counting bounded-size variance-compatible tree tuples -/

private lemma exists_bridge_edge_of_ssubset {d k n b : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (Ts : Fin b → PlantedTree d k n) (i : Fin n)
    (hroot : ∀ t : Fin b, (Ts t).rootLabel = i)
    (hsupp : ∀ j l : Fin n, 0 < tupleEdgeMult Ts j l → 0 < S j l)
    {U : Finset (Fin n)} (hiU : i ∈ U) (hssub : U ⊂ mergedVertices Ts) :
    ∃ x ∈ mergedVertices Ts \ U, ∃ y ∈ U, 0 < S y x := by
  classical
  let Wset := Finset.univ.filter fun z : Σ t : Fin b, (Ts t).shape.Vertex ↦ (Ts z.1).label z.2 ∉ U
  have hWne : Wset.Nonempty := by
    obtain ⟨x, hxV, hxU⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨t, v, rfl⟩ := mem_mergedVertices.mp hxV
    exact ⟨⟨t, v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩⟩
  obtain ⟨⟨t₀, v₀⟩, hv₀_mem, hv₀_min⟩ :=
    Wset.exists_min_image (fun z ↦ (Ts z.1).shape.depth z.2) hWne
  have hv₀_notU : (Ts t₀).label v₀ ∉ U := (Finset.mem_filter.mp hv₀_mem).2
  cases v₀ with
  | none => have h0 : (Ts t₀).label none = i := hroot t₀; exact absurd (h0 ▸ hiU) hv₀_notU
  | some u₀ =>
      have hdp : (Ts t₀).shape.depth ((Ts t₀).shape.parent u₀) <
          (Ts t₀).shape.depth (some u₀) := by have := (Ts t₀).shape.depth_parent_succ u₀; omega
      have hvp_U : (Ts t₀).label ((Ts t₀).shape.parent u₀) ∈ U := by_contra fun hnot ↦ by
        have hle := hv₀_min ⟨t₀, (Ts t₀).shape.parent u₀⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        dsimp only at hle; omega
      have hedge : 0 < tupleEdgeMult Ts ((Ts t₀).label ((Ts t₀).shape.parent u₀))
          ((Ts t₀).label (some u₀)) := by
        rw [tupleEdgeMult_comm, tupleEdgeMult_def]
        exact lt_of_lt_of_le (by rw [edgeMult_def, Finset.card_pos]; exact ⟨u₀, by simp⟩)
          (Finset.single_le_sum (f := fun t ↦ edgeMult (Ts t) _ _)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t₀))
      exact ⟨_, Finset.mem_sdiff.mpr ⟨mem_mergedVertices.mpr ⟨t₀, some u₀, rfl⟩, hv₀_notU⟩,
        _, hvp_U, hsupp _ _ hedge⟩

private lemma exists_dfs_order_of_mergedVertices {d k n b : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (Ts : Fin b → PlantedTree d k n) (i : Fin n) (hroot : ∀ t : Fin b, (Ts t).rootLabel = i)
    (hsupp : ∀ j l : Fin n, 0 < tupleEdgeMult Ts j l → 0 < S j l) :
    ∀ m : ℕ, m + 1 ≤ (mergedVertices Ts).card →
      ∃ (v : Fin (m + 1) → Fin n) (p : Fin m → ℕ),
        v ⟨0, Nat.zero_lt_succ m⟩ = i ∧ Function.Injective v ∧
        (∀ a : Fin (m + 1), v a ∈ mergedVertices Ts) ∧
        (∀ a : Fin m, p a ≤ a.1 ∧ ∃ hp : p a < m + 1, 0 < S (v ⟨p a, hp⟩) (v a.succ)) := by
  intro m; induction m with
  | zero =>
      intro _; obtain ⟨_, hx⟩ := Finset.card_pos.mp (by omega : 0 < (mergedVertices Ts).card)
      obtain ⟨t, _, _⟩ := mem_mergedVertices.mp hx
      exact ⟨fun _ ↦ i, Fin.elim0, rfl, fun _ _ _ ↦ Fin.ext (by omega),
        fun _ ↦ mem_mergedVertices.mpr ⟨t, none, hroot t⟩, fun a ↦ Fin.elim0 a⟩
  | succ m ih =>
      intro hm; obtain ⟨v, p, hv0, hinj, hvV, hp⟩ := ih (by omega)
      let U : Finset (Fin n) := Finset.univ.image v
      have hU_card : U.card = m + 1 :=
        (Finset.card_image_of_injective _ hinj).trans (Finset.card_fin _)
      have hssub : U ⊂ mergedVertices Ts := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun _ hx ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hvV a,
          fun heq ↦ by have := congrArg Finset.card heq; omega⟩
      have hiU : i ∈ U := Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _, hv0⟩
      obtain ⟨x, hx_sdiff, _, hyU, hSyx⟩ :=
        exists_bridge_edge_of_ssubset Ts i hroot hsupp hiU hssub
      obtain ⟨hxV, hxU⟩ := Finset.mem_sdiff.mp hx_sdiff
      obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hyU
      let v' : Fin (m + 2) → Fin n := Fin.snoc v x
      let p' : Fin (m + 1) → ℕ := Fin.snoc p a₀.1
      refine ⟨v', p', ?_, ?_, ?_, ?_⟩
      · change v' (Fin.castSucc ⟨0, Nat.zero_lt_succ m⟩) = i
        dsimp only [v']; rw [Fin.snoc_castSucc]; exact hv0
      · intro c₁ c₂ hceq; cases c₁ using Fin.lastCases <;> cases c₂ using Fin.lastCases
        · rfl
        · simp only [v', Fin.snoc_last, Fin.snoc_castSucc] at hceq
          exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hceq.symm⟩) hxU
        · simp only [v', Fin.snoc_castSucc, Fin.snoc_last] at hceq
          exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hceq⟩) hxU
        · simp only [v', Fin.snoc_castSucc] at hceq; exact congrArg Fin.castSucc (hinj hceq)
      · intro c; dsimp only [v']; cases c using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact hxV
        | cast j => rw [Fin.snoc_castSucc]; exact hvV j
      · intro c; cases c using Fin.lastCases with
        | last =>
            have hp_last : p' (Fin.last m) = a₀.1 := Fin.snoc_last _ _
            refine ⟨by simp [hp_last, Nat.lt_succ_iff.mp a₀.2], by omega, ?_⟩
            rw [show (⟨p' (Fin.last m), by omega⟩ : Fin (m + 2)) = Fin.castSucc a₀ from
              Fin.ext (by simp [hp_last])]
            dsimp only [v']; rw [Fin.snoc_castSucc,
              show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.snoc_last]; exact hSyx
        | cast j =>
            obtain ⟨hple, hplt, hS_step⟩ := hp j
            have hp_cast : p' j.castSucc = p j := Fin.snoc_castSucc _ _ _
            refine ⟨by simp [hp_cast, hple], by omega, ?_⟩
            rw [show (⟨p' j.castSucc, by omega⟩ : Fin (m + 2)) =
              Fin.castSucc ⟨p j, hplt⟩ from Fin.ext (by simp [hp_cast])]
            dsimp only [v']; rw [Fin.snoc_castSucc,
              show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc]; exact hS_step

private def parentOf {n m : ℕ} (i : Fin n) (w : Fin m → Fin n) (k : ℕ) : Fin n :=
  if k = 0 then i else if hk : k - 1 < m then w ⟨k - 1, hk⟩ else i

private lemma parentOf_fin_cons {n m : ℕ} (i : Fin n) (w : Fin m → Fin n) {k : ℕ}
    (hk : k < m + 1) : parentOf i w k = (Fin.cons i w : Fin (m + 1) → Fin n) ⟨k, hk⟩ := by
  cases k with | zero => simp [parentOf] | succ k' =>
    simp only [parentOf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.lt_of_succ_lt_succ hk, ↓reduceDIte]; rfl

private lemma parentOf_init {n m : ℕ} (i : Fin n) (w' : Fin (m + 1) → Fin n) {k : ℕ}
    (hk : k ≤ m) : parentOf i (Fin.init w') k = parentOf i w' k := by
  cases k with | zero => simp [parentOf] | succ k' =>
    have hk' : k' < m := Nat.lt_of_succ_le hk
    simp only [parentOf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hk', Nat.lt_succ_of_lt hk', ↓reduceDIte]; rfl

private noncomputable def validTailSet {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∀ m : ℕ, (Fin m → ℕ) → Finset (Fin m → Fin n) := fun m p ↦ by
  classical exact Finset.univ.filter fun w ↦ ∀ a : Fin m, 0 < S (parentOf i w (p a)) (w a)

private lemma card_validTailSet_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hdeg : ∀ j : Fin n, ((supportSection S j).card : ℝ) ≤ c)
    (i : Fin n) :
    ∀ (m : ℕ) (p : Fin m → ℕ), (∀ a : Fin m, p a ≤ a.1) →
      ((validTailSet S i m p).card : ℝ) ≤ c ^ m
  | 0, p, _ => by
      have h : (validTailSet S i 0 p).card ≤ 1 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      simpa using (by exact_mod_cast h : ((validTailSet S i 0 p).card : ℝ) ≤ 1)
  | m + 1, p, hp => by
      classical
      let p' : Fin m → ℕ := fun a ↦ p a.castSucc
      let Tset := (validTailSet S i m p').sigma fun w ↦
        supportSection S (parentOf i w (p (Fin.last m)))
      let f : (Fin (m + 1) → Fin n) → (Σ w : Fin m → Fin n, Fin n) :=
        fun w' ↦ ⟨Fin.init w', w' (Fin.last m)⟩
      have hmaps : Set.MapsTo f (validTailSet S i (m + 1) p) Tset := fun w' hw' ↦ by
        have hw'_prop := (Finset.mem_filter.mp hw').2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ ?_⟩, ?_⟩
        · rw [parentOf_init i w' (le_trans (hp a.castSucc) (Nat.le_of_lt a.2))]
          exact hw'_prop a.castSucc
        · rw [mem_supportSection, parentOf_init i w' (hp (Fin.last m))]
          exact hw'_prop (Fin.last m)
      have hinj : Set.InjOn f (validTailSet S i (m + 1) p) := fun _ _ _ _ heq ↦ by
        simp only [f, Sigma.mk.inj_iff] at heq
        funext a; cases a using Fin.lastCases <;> [exact eq_of_heq heq.2; exact congrFun heq.1 _]
      have hcard_le : ((validTailSet S i (m + 1) p).card : ℝ) ≤ (Tset.card : ℝ) := by
        exact_mod_cast Finset.card_le_card_of_injOn f hmaps hinj
      have hTset_card : (Tset.card : ℝ) ≤ ((validTailSet S i m p').card : ℝ) * c := by
        rw [Finset.card_sigma, Nat.cast_sum]
        exact (Finset.sum_le_sum fun _ _ ↦ hdeg _).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      exact (hcard_le.trans hTset_card).trans ((mul_le_mul_of_nonneg_right
        (card_validTailSet_le hc hdeg i m p' fun a ↦ hp a.castSucc) hc).trans_eq
        (pow_succ c m).symm)

private abbrev TreeCode (b r k d : ℕ) : Type :=
  Σ (M : Fin r),
    {p : Fin M.1 → Fin r // ∀ a : Fin M.1, (p a).1 ≤ a.1} ×
    Σ (sh : Fin b → PlantedShape d k), (∀ t : Fin b, (sh t).NonRoot → Fin (M.1 + 1))

private noncomputable def decodeTuple {n b r k d : ℕ} (i : Fin n)
    (c : TreeCode b r k d) (w : Fin c.1.1 → Fin n) : Option (Fin b → PlantedTree d k n) := by
  classical
  let v : Fin (c.1.1 + 1) → Fin n := Fin.cons i w
  let ℓ : ∀ t : Fin b, (c.2.2.1 t).Vertex → Fin n :=
    fun t ↦ Option.elim' i fun u ↦ v (c.2.2.2 t u)
  exact if h : ∀ (t : Fin b) (u : (c.2.2.1 t).NonRoot),
      ℓ t (some u) ≠ ℓ t ((c.2.2.1 t).parent u) then
    some (fun t ↦ ⟨c.2.2.1 t, ℓ t, h t⟩) else none

/-- **Lemma 15** (`arxiv.tex`, lines 1773--1786, 2256--2329):
under Assumption 3 (`SatisfiesAssCard S K Cs Ccard`), for any `b ≥ 2` and `r ≥ 2`, there exists
`C > 0` (independent of `n`, `i`, and `A`) such that every family `A` of `b`-tuples of planted
trees rooted at `i` whose merged graph has at most `r` vertices and whose active edges lie in the
support of `S n` satisfies `|A| ≤ C * K n ^ (r - 1)` for all `n > 0`. -/
theorem lemma_cA
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (b r k d : ℕ) (hb : 2 ≤ b) (hr : 2 ≤ r) :
    ∃ C > 0, ∀ (n : ℕ), 0 < n → ∀ (i : Fin n)
      (A : Finset (Fin b → PlantedTree d k n)),
      (∀ T ∈ A, ∀ t : Fin b, (T t).rootLabel = i) →
      (∀ T ∈ A, (mergedVertices T).card ≤ r) →
      (∀ T ∈ A, ∀ j l : Fin n, 0 < tupleEdgeMult T j l → 0 < S n j l) →
      (A.card : ℝ) ≤ C * (K n) ^ (r - 1) := by
  classical
  obtain ⟨m_lb, hm_lb_pos, hm_lb⟩ := hC.isSparsityScale.exists_pos_lower_bound
  let m' : ℝ := min m_lb 1; have hm'_pos : 0 < m' := lt_min hm_lb_pos zero_lt_one
  let C_code : ℝ := (Fintype.card (TreeCode b r k d) : ℝ) + 1
  let C_card_pow : ℝ := (max Ccard 1) ^ (r - 1); let C_lb : ℝ := (m' ^ (r - 1))⁻¹
  let C : ℝ := C_code * C_card_pow * C_lb
  refine ⟨C, by positivity, fun n hn i A hroot hV hsupp ↦ ?_⟩
  have hK_pos : 0 < K n := hC.isSparsityScale.pos hn
  let BigSet : Finset (Fin b → PlantedTree d k n) :=
    (Finset.univ : Finset (TreeCode b r k d)).biUnion fun c ↦
      (validTailSet (S n) i c.1.1 (fun a ↦ (c.2.1.1 a).1)).biUnion fun w ↦
        (decodeTuple i c w).toFinset
  have hA_sub : A ⊆ BigSet := fun Ts hTs ↦ by
    have hV_le : (mergedVertices Ts).card ≤ r := hV Ts hTs
    have hV_pos : 0 < (mergedVertices Ts).card := Finset.card_pos.mpr
      ⟨i, mem_mergedVertices.mpr ⟨⟨0, by omega⟩, none, hroot Ts hTs ⟨0, by omega⟩⟩⟩
    let M : Fin r := ⟨(mergedVertices Ts).card - 1, by omega⟩
    obtain ⟨v, p, hv0, hinj, hvV, hp_step⟩ := exists_dfs_order_of_mergedVertices Ts i
      (hroot Ts hTs) (hsupp Ts hTs) M.1 (by dsimp [M]; omega)
    have hv_img : Finset.univ.image v = mergedVertices Ts :=
      Finset.eq_of_subset_of_card_le (fun _ hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hvV a)
        (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]; dsimp [M]; omega)
    let pFin : Fin M.1 → Fin r := fun a ↦ ⟨p a, by have := (hp_step a).1; have := a.2; omega⟩
    let sh : Fin b → PlantedShape d k := fun t ↦ (Ts t).shape
    have hsl : ∀ t : Fin b, ∀ u : (sh t).NonRoot,
        ∃ j : Fin (M.1 + 1), v j = (Ts t).label (some u) := fun t u ↦ by
      have hmem : (Ts t).label (some u) ∈ Finset.univ.image v := by
        rw [hv_img]; exact mem_mergedVertices.mpr ⟨t, some u, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem; exact ⟨j, hj⟩
    let sl : ∀ t : Fin b, (sh t).NonRoot → Fin (M.1 + 1) := fun t u ↦ (hsl t u).choose
    let c : TreeCode b r k d := ⟨M, ⟨pFin, fun a ↦ (hp_step a).1⟩, ⟨sh, sl⟩⟩
    let w : Fin M.1 → Fin n := fun a ↦ v a.succ
    have hcons : (Fin.cons i w : Fin (M.1 + 1) → Fin n) = v := by
      funext a; cases a using Fin.cases with | zero => exact hv0.symm | succ _ => rfl
    have hw_mem : w ∈ validTailSet (S n) i c.1.1 (fun a ↦ (c.2.1.1 a).1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ by
        obtain ⟨_, hplt, hS_step⟩ := hp_step a
        rw [parentOf_fin_cons i w hplt, hcons]; exact hS_step⟩
    have hdec : decodeTuple i c w = some Ts := by
      let ℓ : ∀ t : Fin b, (sh t).Vertex → Fin n :=
        fun t ↦ Option.elim' i (fun u ↦ (Fin.cons i w : Fin (M.1 + 1) → Fin n) (sl t u))
      have hℓ_eq : ∀ t : Fin b, ℓ t = (Ts t).label := fun t ↦ funext fun x ↦ by
        cases x with | none => exact (hroot Ts hTs t).symm | some u =>
          change (Fin.cons i w : Fin (M.1 + 1) → Fin n) (sl t u) = (Ts t).label (some u)
          rw [hcons]; exact (hsl t u).choose_spec
      have hedges : ∀ (t : Fin b) (u : (sh t).NonRoot), ℓ t (some u) ≠ ℓ t ((sh t).parent u) :=
        fun t u ↦ by rw [hℓ_eq t]; exact (Ts t).edge_ne u
      dsimp only [decodeTuple]; split_ifs with h_if
      · exact congrArg some (funext fun t ↦ plantedTree_eq_of_label_eq (hℓ_eq t))
      · exact absurd hedges h_if
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨w, hw_mem, by simp [hdec]⟩⟩
  have hdeg : ∀ j : Fin n, ((supportSection (S n) j).card : ℝ) ≤ Ccard * K n := fun j ↦ by
    rw [show supportSection (S n) j = Finset.univ.filter fun l : Fin n ↦ 0 < S n j l from by
      ext l; simp [mem_supportSection]]
    exact hC.card_le hn j
  have hBig_card : (BigSet.card : ℝ) ≤ ∑ c : TreeCode b r k d,
      ((validTailSet (S n) i c.1.1 (fun a ↦ (c.2.1.1 a).1)).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun w _ ↦
        (by cases decodeTuple i c w <;> simp : (decodeTuple i c w).toFinset.card ≤ 1)).trans_eq
          (by simp)))
  have hpow_bound : ∀ M : Fin r,
      (Ccard * K n) ^ M.1 ≤ C_card_pow * C_lb * (K n) ^ (r - 1) := fun M ↦ by
    have hM_le : M.1 ≤ r - 1 := by have := M.2; omega
    have hCc_pow : Ccard ^ M.1 ≤ C_card_pow :=
      (pow_le_pow_left₀ hC.ccard_pos.le (le_max_left _ _) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) hM_le)
    have hm'_pow_pos : 0 < m' ^ (r - 1) := pow_pos hm'_pos _
    have hK_pow : (K n) ^ M.1 ≤ C_lb * (K n) ^ (r - 1) := by
      rcases le_or_gt 1 (K n) with hK1 | hK1
      · have hC1 : 1 ≤ C_lb :=
          (one_le_inv₀ hm'_pow_pos).mpr (pow_le_one₀ hm'_pos.le (min_le_right _ _))
        exact (pow_le_pow_right₀ hK1 hM_le).trans
          ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hC1 (pow_nonneg hK_pos.le _)))
      · exact (pow_le_one₀ hK_pos.le hK1.le).trans
          ((inv_mul_cancel₀ hm'_pow_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hm'_pos.le ((min_le_left _ _).trans (hm_lb n hn)) _)
            (by positivity)))
    rw [mul_pow]
    exact (mul_le_mul hCc_pow hK_pow (pow_nonneg hK_pos.le _) (by positivity)).trans_eq (by ring)
  calc (A.card : ℝ) ≤ (BigSet.card : ℝ) := by exact_mod_cast Finset.card_le_card hA_sub
    _ ≤ ∑ c : TreeCode b r k d, (Ccard * K n) ^ c.1.1 :=
        hBig_card.trans (Finset.sum_le_sum fun c _ ↦ card_validTailSet_le
          (mul_nonneg hC.ccard_pos.le hK_pos.le) hdeg i c.1.1
          (fun a ↦ (c.2.1.1 a).1) (fun a ↦ c.2.1.2 a))
    _ ≤ (Fintype.card (TreeCode b r k d) : ℝ) * (C_card_pow * C_lb * (K n) ^ (r - 1)) :=
        (Finset.sum_le_sum fun c _ ↦ hpow_bound c.1).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    _ ≤ C * (K n) ^ (r - 1) := (mul_le_mul_of_nonneg_right
        (show (Fintype.card (TreeCode b r k d) : ℝ) ≤ C_code by dsimp [C_code]; linarith)
        (by positivity)).trans_eq (by dsimp [C]; ring)

/-! ### Tree-weight factorization and Gaussian product expectations -/

private def edgePair {d k n : ℕ} (T : PlantedTree d k n) (u : T.shape.NonRoot) : UpperTriIdx n :=
  let a := T.label (some u); let b := T.label (T.shape.parent u)
  if hlt : a < b then ⟨(a, b), hlt⟩
  else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hlt) (T.edge_ne u).symm⟩

private lemma edgePair_eq_iff {d k n : ℕ} (T : PlantedTree d k n) (u : T.shape.NonRoot)
    (p : UpperTriIdx n) :
    edgePair T u = p ↔ s(T.label (some u), T.label (T.shape.parent u)) = s(p.1.1, p.1.2) := by
  have hsym2 : s((edgePair T u).1.1, (edgePair T u).1.2) =
      s(T.label (some u), T.label (T.shape.parent u)) := by
    dsimp only [edgePair]; split_ifs <;> simp [Sym2.eq_swap]
  constructor
  · intro heq; rw [← heq, hsym2]
  · intro heq; rw [← hsym2, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso; have hp := p.2; have hq := (edgePair T u).2; omega

/-- Upper-triangular factorization of a single planted tree weight
$W(T) = \prod_{j < l} W_{jl}^{\phi(T)_{jl}}$ for symmetric matrices $W$. -/
theorem treeWeightW_eq_prod_upperTriIdx {d k n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (T : PlantedTree d k n) :
    treeWeightW W T = ∏ p : UpperTriIdx n, (W p.1.1 p.1.2) ^ (edgeMult T p.1.1 p.1.2) := by
  rw [treeWeightW_def, ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := edgePair T) (fun u _ ↦ Finset.mem_univ _)
    (fun u ↦ W (T.label (some u)) (T.label (T.shape.parent u)))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hconst : ∀ u ∈ Finset.univ.filter (fun u ↦ edgePair T u = p),
      W (T.label (some u)) (T.label (T.shape.parent u)) = W p.1.1 p.1.2 := fun u hu ↦ by
    have hm : W (T.label (some u)) (T.label (T.shape.parent u)) =
        W (edgePair T u).1.1 (edgePair T u).1.2 := by
      dsimp only [edgePair]; split_ifs <;> [rfl; exact hW.apply _ _]
    rw [hm, (Finset.mem_filter.mp hu).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, edgeMult_def]
  congr 2; ext u; simp [edgePair_eq_iff]

/-- Upper-triangular factorization of a multi-tree product weight
$\prod_{t=1}^b W(T_t) = \prod_{j < l} W_{jl}^{\sum_{t=1}^b \phi(T_t)_{jl}}$ for symmetric
matrices $W$. -/
theorem prod_treeWeightW_eq_prod_upperTriIdx {d k n b : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (Ts : Fin b → PlantedTree d k n) :
    (∏ t : Fin b, treeWeightW W (Ts t)) =
      ∏ p : UpperTriIdx n, (W p.1.1 p.1.2) ^ (tupleEdgeMult Ts p.1.1 p.1.2) := by
  simp_rw [treeWeightW_eq_prod_upperTriIdx hW]; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [Finset.prod_pow_eq_pow_sum, tupleEdgeMult_def]

/-- Total edge multiplicity $\sum_{j < l} \sum_{t=1}^b \phi(T_t)_{jl}$ equals the total number
of edges across $T_1, \ldots, T_b$. -/
theorem sum_tupleEdgeMult_upperTriIdx_eq {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n) :
    (∑ p : UpperTriIdx n, tupleEdgeMult Ts p.1.1 p.1.2) =
      ∑ t : Fin b, Fintype.card (Ts t).shape.NonRoot := by
  simp_rw [tupleEdgeMult_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (fun u _ ↦ Finset.mem_univ (edgePair (Ts t) u))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [edgeMult_def]; congr 2; ext u
  simp [edgePair_eq_iff]

/-- The merged edge count $|E(\boldsymbol{G}(T_1, \ldots, T_b))|$ equals the number of
strict upper-triangular pairs with strictly positive total edge multiplicity. -/
theorem mergedEdges_card_eq_count_pos {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n) :
    (mergedEdges Ts).card =
      (Finset.univ.filter fun p : UpperTriIdx n ↦ 0 < tupleEdgeMult Ts p.1.1 p.1.2).card := by
  let f : UpperTriIdx n → Sym2 (Fin n) := fun p ↦ s(p.1.1, p.1.2)
  let S_pos := Finset.univ.filter fun p : UpperTriIdx n ↦ 0 < tupleEdgeMult Ts p.1.1 p.1.2
  have himg : S_pos.image f = mergedEdges Ts := by
    ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_mergedEdges, S_pos, f]
    refine ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun he ↦ ?_⟩
    induction e using Sym2.ind with | _ j l =>
    simp only [Sym2.lift_mk] at he
    have hne : j ≠ l := fun hjl ↦ by
      subst hjl; have h0 : tupleEdgeMult Ts j j = 0 := by
        rw [tupleEdgeMult_def]; exact Finset.sum_eq_zero fun t _ ↦ edgeMult_self (Ts t) j
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨⟨(j, l), hlt⟩, he, rfl⟩
    · exact ⟨⟨(l, j), hgt⟩, tupleEdgeMult_comm Ts l j ▸ he, Sym2.eq_swap⟩
  have hinj : Set.InjOn f S_pos := fun p₁ _ p₂ _ heq ↦ by
    dsimp only [f] at heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso; have hp₁ := p₁.2; have hp₂ := p₂.2; omega
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- Integrability and exact product formula for the expectation of a multi-tree product weight
$\prod_{t=1}^b W(T_t)$ under `IsSKMatrix`. -/
theorem integrable_and_integral_prod_treeWeightW {d k n b : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    (Ts : Fin b → PlantedTree d k n) :
    Integrable (fun ω ↦ ∏ r : Fin b, treeWeightW (W ω) (Ts r)) P ∧
      ∫ ω, ∏ r : Fin b, treeWeightW (W ω) (Ts r) ∂P =
        ∏ p : UpperTriIdx n,
          (Real.sqrt (t * S p.1.1 p.1.2)) ^ (tupleEdgeMult Ts p.1.1 p.1.2) *
            ∫ x : ℝ, x ^ (tupleEdgeMult Ts p.1.1 p.1.2) ∂gaussianReal 0 1 := by
  let m : UpperTriIdx n → ℕ := fun p ↦ tupleEdgeMult Ts p.1.1 p.1.2
  let Φ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦ ∏ p : UpperTriIdx n, (M p.1.1 p.1.2) ^ (m p)
  have hΦ_m : Measurable Φ := Finset.measurable_prod Finset.univ fun p _ ↦
    ((measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)).pow_const (m p)
  have hcan_eq : (fun g : UpperTriIdx n → ℝ ↦ Φ (canonicalSKMatrix t S g)) =
      fun g ↦ ∏ p : UpperTriIdx n, (Real.sqrt (t * S p.1.1 p.1.2)) ^ (m p) * (g p) ^ (m p) := by
    ext g; refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [canonicalSKMatrix_apply_of_lt t S g p.2, mul_pow]
  have hcan_int : Integrable (fun g ↦ Φ (canonicalSKMatrix t S g))
      (stdUpperGaussianMeasure n) := by
    rw [hcan_eq, stdUpperGaussianMeasure_def]
    exact Integrable.fintype_prod fun p ↦
      (TauCeti.integrable_pow_gaussianReal 0 1 (m p)).const_mul _
  have hlaw := hW.hasLaw_canonical ht hS
  have hΦW_int : Integrable (fun ω ↦ Φ (W ω)) P := by
    have hmap := (integrable_map_measure hΦ_m.aestronglyMeasurable
      (measurable_canonicalSKMatrix t S).aemeasurable).mpr hcan_int
    rw [← hlaw.map_eq] at hmap
    exact (integrable_map_measure hΦ_m.aestronglyMeasurable hlaw.aemeasurable).mp hmap
  have hW_eq : (fun ω ↦ ∏ r : Fin b, treeWeightW (W ω) (Ts r)) = fun ω ↦ Φ (W ω) := by
    ext ω; exact prod_treeWeightW_eq_prod_upperTriIdx (hW.isSymm ω) Ts
  refine ⟨hW_eq ▸ hΦW_int, ?_⟩
  rw [hW_eq, ← integral_map hlaw.aemeasurable hΦ_m.aestronglyMeasurable, hlaw.map_eq,
    integral_map (measurable_canonicalSKMatrix t S).aemeasurable hΦ_m.aestronglyMeasurable,
    hcan_eq, stdUpperGaussianMeasure_def, integral_fintype_prod_eq_prod
      (fun (p : UpperTriIdx n) (x : ℝ) ↦ (Real.sqrt (t * S p.1.1 p.1.2)) ^ (m p) * x ^ (m p))
      (μ := fun _ ↦ gaussianReal 0 1)]
  exact Finset.prod_congr rfl fun p _ ↦ integral_const_mul _ _

/-- Integrability wrapper for `∏ r : Fin b, treeWeightW (W ω) (Ts r)` under `IsSKMatrix`. -/
theorem integrable_prod_treeWeightW {d k n b : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    (Ts : Fin b → PlantedTree d k n) :
    Integrable (fun ω ↦ ∏ r : Fin b, treeWeightW (W ω) (Ts r)) P :=
  (integrable_and_integral_prod_treeWeightW ht hS hW Ts).1

/-- Vanishing of $\mathbb{E}[\prod_{t=1}^b W(T_t)]$ whenever some edge has odd multiplicity. -/
theorem integral_prod_treeWeightW_eq_zero_of_odd {d k n b : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    (Ts : Fin b → PlantedTree d k n)
    (hodd : ∃ p : UpperTriIdx n, Odd (tupleEdgeMult Ts p.1.1 p.1.2)) :
    ∫ ω, ∏ r : Fin b, treeWeightW (W ω) (Ts r) ∂P = 0 := by
  rw [(integrable_and_integral_prod_treeWeightW ht hS hW Ts).2]
  obtain ⟨p₀, s, hs⟩ := hodd
  have hodd_int : ∫ x : ℝ, x ^ (2 * s + 1) ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 s
  refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_; rw [hs, hodd_int, mul_zero]

/-- Vanishing of $\mathbb{E}[\prod_{t=1}^b W(T_t)]$ whenever an active edge has zero variance. -/
theorem integral_prod_treeWeightW_eq_zero_of_zero_var {d k n b : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    (Ts : Fin b → PlantedTree d k n)
    (hzero : ∃ p : UpperTriIdx n, 0 < tupleEdgeMult Ts p.1.1 p.1.2 ∧ S p.1.1 p.1.2 = 0) :
    ∫ ω, ∏ r : Fin b, treeWeightW (W ω) (Ts r) ∂P = 0 := by
  rw [(integrable_and_integral_prod_treeWeightW ht hS hW Ts).2]
  obtain ⟨p₀, hm_pos, hS0⟩ := hzero
  exact Finset.prod_eq_zero (Finset.mem_univ p₀)
    (by rw [hS0, mul_zero, Real.sqrt_zero, zero_pow hm_pos.ne', zero_mul])

/-- Gaussian multi-tree moment bound: when all upper-triangular edge multiplicities are even and
sum to `2 * s ≤ 2 * M_max`, $|\mathbb{E}[\prod_{t=1}^b W(T_t)]| \le C_{\mathrm{mom}}
K_n^{-s}$ for a constant depending only on `t`, `Cs`, and `M_max`. -/
theorem abs_integral_prod_treeWeightW_le {d k n b : ℕ} {t Cs K_n : ℝ} (ht : 0 ≤ t) (hCs : 0 < Cs)
    (hKn_pos : 0 < K_n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    (hS_le : ∀ j l : Fin n, S j l ≤ Cs * K_n⁻¹)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    (Ts : Fin b → PlantedTree d k n)
    (heven : ∀ p : UpperTriIdx n, Even (tupleEdgeMult Ts p.1.1 p.1.2))
    {s M_max : ℕ} (hsum : (∑ p : UpperTriIdx n, tupleEdgeMult Ts p.1.1 p.1.2) = 2 * s)
    (hs_le : s ≤ M_max) :
    |∫ ω, ∏ r : Fin b, treeWeightW (W ω) (Ts r) ∂P| ≤
      (max (t * Cs * ((2 * M_max)! : ℝ)) 1) ^ M_max * (K_n⁻¹) ^ s := by
  rw [(integrable_and_integral_prod_treeWeightW ht hS hW Ts).2]
  let h : UpperTriIdx n → ℕ := fun p ↦ tupleEdgeMult Ts p.1.1 p.1.2 / 2
  have hm_eq : ∀ p : UpperTriIdx n, tupleEdgeMult Ts p.1.1 p.1.2 = 2 * h p := fun p ↦ by
    obtain ⟨q, hq⟩ := heven p; dsimp only [h]; omega
  have hsum_h : (∑ p : UpperTriIdx n, h p) = s := by
    have h2 : 2 * (∑ p : UpperTriIdx n, h p) = 2 * s := by
      rw [Finset.mul_sum, ← hsum]; exact Finset.sum_congr rfl fun p _ ↦ (hm_eq p).symm
    omega
  have hh_le : ∀ p : UpperTriIdx n, h p ≤ M_max := fun p ↦
    (Finset.single_le_sum (f := h) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans
      (hsum_h.symm ▸ hs_le)
  let B : ℝ := t * Cs * ((2 * M_max)! : ℝ); have hB_nn : 0 ≤ B := by positivity
  have heven_int : ∀ u : ℕ, ∫ x : ℝ, x ^ (2 * u) ∂gaussianReal 0 1 = ((2 * u - 1 : ℕ)‼ : ℝ) :=
    fun u ↦ by simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 u
  have hfactor : ∀ p : UpperTriIdx n,
      0 ≤ (Real.sqrt (t * S p.1.1 p.1.2)) ^ (tupleEdgeMult Ts p.1.1 p.1.2) *
          ∫ x : ℝ, x ^ (tupleEdgeMult Ts p.1.1 p.1.2) ∂gaussianReal 0 1 ∧
        (Real.sqrt (t * S p.1.1 p.1.2)) ^ (tupleEdgeMult Ts p.1.1 p.1.2) *
            ∫ x : ℝ, x ^ (tupleEdgeMult Ts p.1.1 p.1.2) ∂gaussianReal 0 1 ≤
          (B * K_n⁻¹) ^ (h p) := fun p ↦ by
    rw [hm_eq p, heven_int (h p)]
    have htS_nn : 0 ≤ t * S p.1.1 p.1.2 := mul_nonneg ht (hS.nonneg p.1.1 p.1.2)
    rw [pow_mul, Real.sq_sqrt htS_nn]
    have hdf_le : ((2 * h p - 1 : ℕ)‼ : ℝ) ≤ ((2 * M_max)! : ℝ) ^ (h p) := by
      rcases Nat.eq_zero_or_pos (h p) with hp0 | hp_pos
      · simp [hp0, Nat.doubleFactorial]
      · have h12 : (2 * h p - 1 : ℕ)‼ ≤ (2 * M_max)! := (Nat.doubleFactorial_le_factorial _).trans
          (Nat.factorial_le (by have := hh_le p; omega))
        have hge1 : (1 : ℝ) ≤ ((2 * M_max)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
        exact (by exact_mod_cast h12 : ((2 * h p - 1 : ℕ)‼ : ℝ) ≤ ((2 * M_max)! : ℝ)).trans
          ((pow_one _).symm.trans_le (pow_le_pow_right₀ hge1 hp_pos))
    refine ⟨mul_nonneg (pow_nonneg htS_nn _) (Nat.cast_nonneg _), ?_⟩
    have hvar : t * S p.1.1 p.1.2 ≤ t * Cs * K_n⁻¹ :=
      (mul_le_mul_of_nonneg_left (hS_le _ _) ht).trans_eq (by ring)
    exact (mul_le_mul (pow_le_pow_left₀ htS_nn hvar _) hdf_le (Nat.cast_nonneg _)
      (by positivity)).trans_eq (by rw [← mul_pow]; congr 1; dsimp only [B]; ring)
  rw [abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ (hfactor p).1)]
  exact ((prod_le_prod_nonneg Finset.univ _ _ (fun p _ ↦ (hfactor p).1)
    fun p _ ↦ (hfactor p).2).trans_eq
      (by rw [Finset.prod_pow_eq_pow_sum, hsum_h, mul_pow])).trans
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hB_nn (le_max_left _ _) s).trans
        (pow_le_pow_right₀ (le_max_right _ _) hs_le)) (by positivity))

/-! ### Proposition 16 and Equation (25) moment bounds -/

private lemma abs_treeGamma_mul_treeCx_le {d k n : ℕ} (f : Polynomial ℝ) (T : PlantedTree d k n) :
    |treeGamma f T * treeCx 0 T| ≤
      (∑ j ∈ Finset.range (d + 1), |f.coeff j| + 1) ^ (∑ r ∈ Finset.range k, d ^ r) := by
  let C_f : ℝ := ∑ j ∈ Finset.range (d + 1), |f.coeff j| + 1
  have hCf_ge1 : 1 ≤ C_f := le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hgamma : |treeGamma f T| ≤ C_f ^ (∑ r ∈ Finset.range k, d ^ r) := by
    rw [treeGamma_def, Finset.abs_prod]
    refine (prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun u _ ↦ ?_).trans
      ((by rw [Finset.prod_const, Finset.card_univ] :
        (∏ _u : T.shape.NonRoot, C_f) = C_f ^ Fintype.card T.shape.NonRoot).trans_le
        (pow_le_pow_right₀ hCf_ge1 (plantedShape_nonRoot_card_le d k T.shape)))
    have hle := Finset.single_le_sum (f := fun j ↦ |f.coeff j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (T.shape.childCount_le u)))
    dsimp [C_f]; linarith
  have hcx : |treeCx 0 T| ≤ 1 := by
    rw [treeCx_def, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun u _ ↦ ?_
    simp only [Pi.zero_apply, abs_pow, abs_zero]; cases T.shape.childCount u <;> norm_num
  rw [abs_mul]; exact (mul_le_mul hgamma hcx (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

private lemma integral_pow_expansion_le_div_K
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (k d m : ℕ) (hm : 1 ≤ m)
    (M_coeff : ℝ) (hM_coeff : 0 ≤ M_coeff) :
    ∃ C > 0, ∀ (n : ℕ), 0 < n → ∀ (i : Fin n)
      (Fset : Finset (PlantedTree d k n)) (α : PlantedTree d k n → ℝ),
      Fset ⊆ barTrees d k n i → (∀ T ∈ Fset, |α T| ≤ M_coeff) →
      (∀ Ts : Fin (2 * m) → PlantedTree d k n, (∀ r : Fin (2 * m), Ts r ∈ Fset) →
        (∀ p : UpperTriIdx n, Even (tupleEdgeMult Ts p.1.1 p.1.2)) →
        (∀ p : UpperTriIdx n, 0 < tupleEdgeMult Ts p.1.1 p.1.2 → 0 < S n p.1.1 p.1.2) →
        2 * (mergedVertices Ts).card ≤ ∑ p : UpperTriIdx n, tupleEdgeMult Ts p.1.1 p.1.2) →
      Integrable (fun ω ↦ (∑ T ∈ Fset, α T * treeWeightW (W n ω) T) ^ (2 * m)) (P n) ∧
      ∫ ω, (∑ T ∈ Fset, α T * treeWeightW (W n ω) T) ^ (2 * m) ∂(P n) ≤ C / K n := by
  classical
  let M_max : ℕ := m * ∑ r ∈ Finset.range k, d ^ r
  let C_mom : ℝ := (max (t * Cs * ((2 * M_max)! : ℝ)) 1) ^ M_max
  let S_range : Finset ℕ := Finset.Icc 2 M_max
  have hcA_fun : ∀ s : {s : ℕ // s ∈ S_range},
      ∃ C_s > 0, ∀ (n : ℕ), 0 < n → ∀ (i : Fin n) (A : Finset (Fin (2 * m) → PlantedTree d k n)),
        (∀ T ∈ A, ∀ r : Fin (2 * m), (T r).rootLabel = i) →
        (∀ T ∈ A, (mergedVertices T).card ≤ s.1) →
        (∀ T ∈ A, ∀ j l : Fin n, 0 < tupleEdgeMult T j l → 0 < S n j l) →
        (A.card : ℝ) ≤ C_s * (K n) ^ (s.1 - 1) :=
    fun s ↦ lemma_cA hC (2 * m) s.1 k d (by omega) (Finset.mem_Icc.mp s.2).1
  choose C_s hCs_pos hCs_bd using hcA_fun
  have hCs_sum_nn : 0 ≤ ∑ s ∈ S_range.attach, C_s s := Finset.sum_nonneg fun s _ ↦ (hCs_pos s).le
  let C_total : ℝ := M_coeff ^ (2 * m) * C_mom * (∑ s ∈ S_range.attach, C_s s) + 1
  refine ⟨C_total, by positivity, fun n hn i Fset α hF_sub hα_bd hgraph ↦ ?_⟩
  have hVP := hC.isVarianceProfile hn; have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
  have hK_pos : 0 < K n := hC.isSparsityScale.pos hn
  let TupleSet := Fintype.piFinset fun _ : Fin (2 * m) ↦ Fset
  have hexpand : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (∑ T ∈ Fset, α T * treeWeightW M T) ^ (2 * m) = ∑ Ts ∈ TupleSet,
        (∏ r : Fin (2 * m), α (Ts r)) * (∏ r : Fin (2 * m), treeWeightW M (Ts r)) := fun M ↦ by
    rw [show (∑ T ∈ Fset, α T * treeWeightW M T) ^ (2 * m) =
        ∏ _r : Fin (2 * m), ∑ T ∈ Fset, α T * treeWeightW M T by simp, Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
  obtain ⟨hint_sum, hint_eq⟩ := integrable_sum_and_integral TupleSet fun Ts _ ↦
    (integrable_prod_treeWeightW ht hVP hWn Ts).const_mul (∏ r : Fin (2 * m), α (Ts r))
  refine ⟨by simp_rw [hexpand]; exact hint_sum, ?_⟩
  let Active := TupleSet.filter fun Ts ↦
    (∀ p : UpperTriIdx n, Even (tupleEdgeMult Ts p.1.1 p.1.2)) ∧
    (∀ p : UpperTriIdx n, 0 < tupleEdgeMult Ts p.1.1 p.1.2 → 0 < S n p.1.1 p.1.2)
  have hint_zero : ∀ Ts ∈ TupleSet, Ts ∉ Active →
      ∫ ω, ∏ r : Fin (2 * m), treeWeightW (W n ω) (Ts r) ∂(P n) = 0 := fun Ts hTs hnot ↦ by
    simp only [Active, Finset.mem_filter, hTs, true_and, not_and] at hnot
    by_cases heven : ∀ p : UpperTriIdx n, Even (tupleEdgeMult Ts p.1.1 p.1.2)
    · obtain ⟨p, hp⟩ := not_forall.mp (hnot heven); push Not at hp
      exact integral_prod_treeWeightW_eq_zero_of_zero_var ht hVP hWn Ts
        ⟨p, hp.1, le_antisymm hp.2 (hVP.nonneg p.1.1 p.1.2)⟩
    · obtain ⟨p, hp⟩ := not_forall.mp heven
      exact integral_prod_treeWeightW_eq_zero_of_odd ht hVP hWn Ts ⟨p, Nat.not_even_iff_odd.mp hp⟩
  have hsum_eq : ∫ ω, (∑ T ∈ Fset, α T * treeWeightW (W n ω) T) ^ (2 * m) ∂(P n) =
      ∑ Ts ∈ Active, (∏ r : Fin (2 * m), α (Ts r)) *
        ∫ ω, ∏ r : Fin (2 * m), treeWeightW (W n ω) (Ts r) ∂(P n) := by
    simp_rw [hexpand]; rw [hint_eq]; simp_rw [integral_const_mul]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun Ts hTs hnot ↦
      by rw [hint_zero Ts hTs hnot, mul_zero]).symm
  have hsum_abs_le : ∫ ω, (∑ T ∈ Fset, α T * treeWeightW (W n ω) T) ^ (2 * m) ∂(P n) ≤
      M_coeff ^ (2 * m) *
        ∑ Ts ∈ Active, |∫ ω, ∏ r : Fin (2 * m), treeWeightW (W n ω) (Ts r) ∂(P n)| := by
    rw [hsum_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun Ts hTs ↦ ?_
    have hprod_le : |∏ r : Fin (2 * m), α (Ts r)| ≤ M_coeff ^ (2 * m) := by
      rw [Finset.abs_prod]
      exact (prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun r _ ↦
        hα_bd (Ts r) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hTs).1 r)).trans_eq (by simp)
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)))
  let sFn : (Fin (2 * m) → PlantedTree d k n) → ℕ :=
    fun Ts ↦ (∑ p : UpperTriIdx n, tupleEdgeMult Ts p.1.1 p.1.2) / 2
  have h2s_eq : ∀ Ts ∈ Active,
      2 * sFn Ts = ∑ p : UpperTriIdx n, tupleEdgeMult Ts p.1.1 p.1.2 := fun Ts hTs ↦ by
    obtain ⟨q, hq⟩ := Finset.even_sum (s := Finset.univ)
      (f := fun p : UpperTriIdx n ↦ tupleEdgeMult Ts p.1.1 p.1.2)
      fun p _ ↦ (Finset.mem_filter.mp hTs).2.1 p
    dsimp only [sFn]; omega
  have hActive_s : ∀ Ts ∈ Active, sFn Ts ∈ S_range := fun Ts hTs ↦ by
    have hmem := Finset.mem_filter.mp hTs; have h2s := h2s_eq Ts hTs
    have hupper : sFn Ts ≤ M_max := by
      have htot := sum_tupleEdgeMult_upperTriIdx_eq Ts
      have hcard_le : (∑ r : Fin (2 * m), Fintype.card (Ts r).shape.NonRoot) ≤ 2 * M_max :=
        (Finset.sum_le_sum fun r _ ↦ plantedShape_nonRoot_card_le d k (Ts r).shape).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring)
      omega
    have hr₀ : Fin (2 * m) := ⟨0, by omega⟩
    have hk_ne : k ≠ 0 := fun hk0 ↦ by subst hk0; exact (Ts hr₀).shape.elim
    obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hV2 : 2 ≤ (mergedVertices Ts).card := by
      refine (Finset.card_pair (Ts hr₀).childLabel_ne_rootLabel.symm).symm.trans_le
        (Finset.card_le_card fun x hx ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact mem_mergedVertices.mpr ⟨hr₀, none, rfl⟩;
        exact mem_mergedVertices.mpr ⟨hr₀, some (Ts hr₀).shape.rootChild, rfl⟩]
    have h2V := hgraph Ts (fun r ↦ Fintype.mem_piFinset.mp hmem.1 r) hmem.2.1 hmem.2.2
    exact Finset.mem_Icc.mpr ⟨by omega, hupper⟩
  let G : (Fin (2 * m) → PlantedTree d k n) → ℝ :=
    fun Ts ↦ |∫ ω, ∏ r : Fin (2 * m), treeWeightW (W n ω) (Ts r) ∂(P n)|
  have hslice_le : ∀ s ∈ S_range.attach,
      (∑ Ts ∈ Active.filter (fun Ts ↦ sFn Ts = s.1), G Ts) ≤ C_mom * C_s s / K n := by
    intro s _; let A_s := Active.filter (fun Ts ↦ sFn Ts = s.1)
    have hcard_As := hCs_bd s n hn i A_s
      (fun Ts hTs r ↦ mem_barTrees.mp (hF_sub (Fintype.mem_piFinset.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hTs).1).1 r)))
      (fun Ts hTs ↦ by
        have hmem := Finset.mem_filter.mp hTs; have hmemA := Finset.mem_filter.mp hmem.1
        have h2V := hgraph Ts (fun r ↦ Fintype.mem_piFinset.mp hmemA.1 r) hmemA.2.1 hmemA.2.2
        have h2s := h2s_eq Ts hmem.1; have hs_eq := hmem.2; omega)
      (fun Ts hTs j l hpos ↦ by
        have hsupp_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hTs).1).2.2
        have hne : j ≠ l := fun hjl ↦ by
          subst hjl; have h0 : tupleEdgeMult Ts j j = 0 := by
            rw [tupleEdgeMult_def]; exact Finset.sum_eq_zero fun r _ ↦ edgeMult_self (Ts r) j
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hsupp_p ⟨(j, l), hlt⟩ hpos
        · rw [← hVP.isSymm.apply j l]
          exact hsupp_p ⟨(l, j), hgt⟩ (tupleEdgeMult_comm Ts l j ▸ hpos))
    have hterm_As : ∀ Ts ∈ A_s, G Ts ≤ C_mom * ((K n)⁻¹) ^ s.1 := fun Ts hTs ↦ by
      have hmem := Finset.mem_filter.mp hTs; have hmemA := Finset.mem_filter.mp hmem.1
      exact abs_integral_prod_treeWeightW_le ht hC.cs_pos hK_pos hVP (hC.entry_le hn) hWn Ts
        hmemA.2.1 (by rw [← h2s_eq Ts hmem.1, hmem.2]) (Finset.mem_Icc.mp s.2).2
    have hs_ge2 : 2 ≤ s.1 := (Finset.mem_Icc.mp s.2).1
    have hK_pow_eq : (K n) ^ (s.1 - 1) * ((K n)⁻¹) ^ s.1 = (K n)⁻¹ := by
      rw [show ((K n)⁻¹) ^ s.1 = ((K n)⁻¹) ^ (s.1 - 1) * (K n)⁻¹ from by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)],
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hK_pos.ne', one_pow, one_mul]
    exact ((Finset.sum_le_sum hterm_As).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (((mul_le_mul_of_nonneg_right hcard_As (by positivity)).trans_eq
        (by rw [show C_s s * (K n) ^ (s.1 - 1) * (C_mom * ((K n)⁻¹) ^ s.1) =
          C_mom * C_s s * ((K n) ^ (s.1 - 1) * ((K n)⁻¹) ^ s.1) by ring,
          hK_pow_eq, div_eq_mul_inv])))
  refine hsum_abs_le.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hActive_s G, ← Finset.sum_attach S_range
    fun s ↦ ∑ Ts ∈ Active.filter (fun Ts ↦ sFn Ts = s), G Ts]
  calc M_coeff ^ (2 * m) * ∑ s ∈ S_range.attach,
          ∑ Ts ∈ Active.filter (fun Ts ↦ sFn Ts = s.1), G Ts
      ≤ M_coeff ^ (2 * m) * ∑ s ∈ S_range.attach, (C_mom * C_s s / K n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslice_le) (by positivity)
    _ = (M_coeff ^ (2 * m) * C_mom * (∑ s ∈ S_range.attach, C_s s)) / K n := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ C_total / K n := div_le_div_of_nonneg_right (by dsimp [C_total]; linarith) hK_pos.le

private lemma two_mul_mergedEdges_add_two_le {d k n b : ℕ}
    (Ts : Fin b → PlantedTree d k n) (bonus : UpperTriIdx n → ℕ)
    (hbd : ∀ p, 0 < tupleEdgeMult Ts p.1.1 p.1.2 → 2 + bonus p ≤ tupleEdgeMult Ts p.1.1 p.1.2) :
    2 * (mergedEdges Ts).card +
        ∑ p ∈ Finset.univ.filter (fun p : UpperTriIdx n ↦ 0 < tupleEdgeMult Ts p.1.1 p.1.2),
          bonus p ≤ ∑ p : UpperTriIdx n, tupleEdgeMult Ts p.1.1 p.1.2 := by
  let P_pos := Finset.univ.filter fun p : UpperTriIdx n ↦ 0 < tupleEdgeMult Ts p.1.1 p.1.2
  rw [mergedEdges_card_eq_count_pos,
    show 2 * P_pos.card = ∑ _p ∈ P_pos, 2 by rw [Finset.sum_const, smul_eq_mul, mul_comm],
    ← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum fun p hp ↦ hbd p (Finset.mem_filter.mp hp).2).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- **Proposition 16** (`arxiv.tex`, lines 1788--1884):
for every polynomial $f$ and every even moment $2m \ge 2$, the differences $\check{x}^k_i -
\check{z}^k_i$ and $\check{z}^k_i - z^k_i$ satisfy uniform $L^{2m}$ bounds $O(K_n^{-1})$ across
all $n > 0$ and $i \in [n]$ under Assumption 3 (`SatisfiesAssCard`) and $t \ge 0$. -/
theorem prop_indep_amp
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f : Polynomial ℝ) (k m : ℕ) (hm : 1 ≤ m) :
    (∃ C > 0, ∀ (n : ℕ), 0 < n → ∀ i : Fin n,
      Integrable (fun ω ↦ (cxIter f (W n ω) k ∅ i - czIter f (W n ω) k i) ^ (2 * m)) (P n) ∧
      ∫ ω, (cxIter f (W n ω) k ∅ i - czIter f (W n ω) k i) ^ (2 * m) ∂(P n) ≤ C / K n) ∧
    (∃ C > 0, ∀ (n : ℕ), 0 < n → ∀ i : Fin n,
      Integrable (fun ω ↦ (czIter f (W n ω) k i - ampZIter f (W n ω) k i) ^ (2 * m)) (P n) ∧
      ∫ ω, (czIter f (W n ω) k i - ampZIter f (W n ω) k i) ^ (2 * m) ∂(P n) ≤ C / K n) := by
  let d : ℕ := f.natDegree
  let M_c : ℝ := (∑ j ∈ Finset.range (d + 1), |f.coeff j| + 1) ^ (∑ r ∈ Finset.range k, d ^ r)
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ :=
    integral_pow_expansion_le_div_K hC ht hW k d m hm M_c (by positivity)
  obtain ⟨M_bt, hMbt_pos, hbt_exp⟩ :=
    czIter_sub_ampZIter_eq_sum_backtrackingTrees (le_rfl : f.natDegree ≤ d) k
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ :=
    integral_pow_expansion_le_div_K hC ht hW k d m hm M_bt hMbt_pos.le
  refine ⟨⟨C₁, hC₁_pos, fun n hn i ↦ ?_⟩, ⟨C₂, hC₂_pos, fun n hn i ↦ ?_⟩⟩
  · have hVP := hC.isVarianceProfile hn; have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
    let Fset := nbtTrees d k n i \ simplePathTreesAvoiding d k n ∅ i
    let α : PlantedTree d k n → ℝ := fun T ↦ treeGamma f T * treeCx 0 T
    have hF_sub : Fset ⊆ barTrees d k n i :=
      Finset.sdiff_subset.trans (nbtTrees_subset_barTrees d k n i)
    obtain ⟨hint, hle⟩ := hbd₁ n hn i Fset α hF_sub (fun T _ ↦ abs_treeGamma_mul_treeCx_le f T)
      fun Ts hTs heven _ ↦ by
        have hr₀ : Fin (2 * m) := ⟨0, by omega⟩; have hmem0 := Finset.mem_sdiff.mp (hTs hr₀)
        have hV_le_E := mergedVertices_card_le_mergedEdges_card_of_nbt_not_simple Ts i
          (fun r ↦ mem_barTrees.mp (hF_sub (hTs r)))
          ⟨hr₀, (mem_nbtTrees.mp hmem0.1).2, fun hsp ↦ hmem0.2 (mem_simplePathTreesAvoiding.mpr
            ⟨(mem_nbtTrees.mp hmem0.1).1, hsp, fun _ ↦ Finset.notMem_empty _⟩)⟩
        have hE_le := two_mul_mergedEdges_add_two_le Ts (fun _ ↦ 0)
          fun p hpos ↦ by obtain ⟨q, hq⟩ := heven p; omega
        simp only [Finset.sum_const_zero, add_zero] at hE_le; omega
    have hae : (fun ω ↦ (∑ T ∈ Fset, α T * treeWeightW (W n ω) T) ^ (2 * m)) =ᵐ[P n]
        fun ω ↦ (cxIter f (W n ω) k ∅ i - czIter f (W n ω) k i) ^ (2 * m) := by
      filter_upwards [hWn.ae_diag_zero hVP.diag_zero] with ω hdiag
      have hdiff : czIter f (W n ω) k i - cxIter f (W n ω) k ∅ i =
          ∑ T ∈ Fset, α T * treeWeightW (W n ω) T := by
        rw [czIter_eq_sum_nbtTrees le_rfl (hWn.isSymm ω) hdiag i,
          cxIter_eq_sum_simplePathTreesAvoiding le_rfl (hWn.isSymm ω) ∅ i,
          ← Finset.sum_sdiff (simplePathTrees_subset_nbtTrees d k n i)
            (f := fun T ↦ treeWeightW (W n ω) T * treeGamma f T * treeCx 0 T),
          add_sub_cancel_right]
        exact Finset.sum_congr rfl fun T _ ↦ by dsimp only [α]; ring
      rw [show cxIter f (W n ω) k ∅ i - czIter f (W n ω) k i =
          -(czIter f (W n ω) k i - cxIter f (W n ω) k ∅ i) by ring,
        (even_two_mul m).neg_pow, hdiff]
    exact ⟨hint.congr hae, (integral_congr_ae hae).symm ▸ hle⟩
  · have hVP := hC.isVarianceProfile hn; have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
    obtain ⟨γ, hγ_bd, hγ_eq⟩ := hbt_exp n
    let Fset := backtrackingTrees d k n i
    have hF_sub : Fset ⊆ barTrees d k n i := backtrackingTrees_subset_barTrees d k n i
    obtain ⟨hint, hle⟩ := hbd₂ n hn i Fset γ hF_sub (fun T _ ↦ hγ_bd T)
      fun Ts hTs heven _ ↦ by
        have hr₀ : Fin (2 * m) := ⟨0, by omega⟩
        obtain ⟨j₀, l₀, hjl, h3⟩ :=
          exists_edgeMult_ge_three_of_backtracking (mem_backtrackingTrees.mp (hTs hr₀)).2
        let p₀ : UpperTriIdx n := ⟨(j₀, l₀), hjl⟩
        have hp₀_ge4 : 4 ≤ tupleEdgeMult Ts p₀.1.1 p₀.1.2 := by
          have h3' : 3 ≤ tupleEdgeMult Ts p₀.1.1 p₀.1.2 := by
            rw [tupleEdgeMult_def]
            exact h3.trans (Finset.single_le_sum (f := fun r ↦ edgeMult (Ts r) p₀.1.1 p₀.1.2)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hr₀))
          obtain ⟨q, hq⟩ := heven p₀; omega
        have hp₀_mem : p₀ ∈ Finset.univ.filter
            fun p : UpperTriIdx n ↦ 0 < tupleEdgeMult Ts p.1.1 p.1.2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have h2E2 := two_mul_mergedEdges_add_two_le Ts
          (fun p ↦ if p = p₀ then 2 else 0) fun p hpos ↦ by
            split_ifs with heqp
            · subst heqp; exact hp₀_ge4
            · obtain ⟨q, hq⟩ := heven p; omega
        simp only [Finset.sum_ite_eq', hp₀_mem, ↓reduceIte] at h2E2
        have hV_le := mergedVertices_card_le_mergedEdges_card_add_one Ts i
          (fun r ↦ mem_barTrees.mp (hF_sub (hTs r)))
        omega
    have hae : (fun ω ↦ (∑ T ∈ Fset, γ T * treeWeightW (W n ω) T) ^ (2 * m)) =ᵐ[P n]
        fun ω ↦ (czIter f (W n ω) k i - ampZIter f (W n ω) k i) ^ (2 * m) := by
      filter_upwards [hWn.ae_diag_zero hVP.diag_zero] with ω hdiag
      rw [hγ_eq (W n ω) (hWn.isSymm ω) hdiag i]
    exact ⟨hint.congr hae, (integral_congr_ae hae).symm ▸ hle⟩

private lemma measurable_matrix_entry {n : ℕ} (i j : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ W i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Matrix-level measurability of `czCavityIter f W l j i`. -/
theorem measurable_czCavityIter {n : ℕ} (f : Polynomial ℝ) (l : ℕ) (j i : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ czCavityIter f W l j i) := by
  induction l generalizing j i with
  | zero => simp only [czCavityIter_zero]; exact measurable_const
  | succ l ih =>
      simp only [czCavityIter_succ]
      exact measurable_finset_sum_fun _ fun r _ ↦
        (measurable_matrix_entry i r).mul (f.continuous.measurable.comp (ih i r))

/-- Matrix-level measurability of `czIter f W k i`. -/
theorem measurable_czIter {n : ℕ} (f : Polynomial ℝ) (k : ℕ) (i : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ czIter f W k i) := by
  cases k with
  | zero => simp only [czIter_zero]; exact measurable_const
  | succ k =>
      simp only [czIter_succ]
      exact measurable_finset_sum_fun _ fun r _ ↦ (measurable_matrix_entry i r).mul
        (f.continuous.measurable.comp (measurable_czCavityIter f k i r))

/-- Matrix-level measurability of `ampZIter f W l i`. -/
theorem measurable_ampZIter {n : ℕ} (f : Polynomial ℝ) :
    ∀ (l : ℕ) (i : Fin n),
      Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ ampZIter f W l i) := by
  intro l; induction l using Nat.strong_induction_on with
  | ind l ih =>
      intro i; rcases l with _ | _ | l
      · rw [show (fun W : Matrix (Fin n) (Fin n) ℝ ↦ ampZIter f W 0 i) = fun _ ↦ 0 by
          ext W; rw [ampZIter_zero, Pi.zero_apply]]
        exact measurable_const
      · simp only [Nat.zero_add, ampZIter_one, Matrix.mulVec, dotProduct]
        exact measurable_finset_sum_fun _ fun r _ ↦
          (measurable_matrix_entry i r).mul measurable_const
      · simp only [ampZIter_succ_succ, Pi.sub_apply, Matrix.mulVec_diagonal]
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hadamardSq_apply]
        exact (measurable_finset_sum_fun _ fun r _ ↦ (measurable_matrix_entry i r).mul
          (f.continuous.measurable.comp (ih (l + 1) (by omega) r))).sub
          ((measurable_finset_sum_fun _ fun r _ ↦ ((measurable_matrix_entry i r).pow_const 2).mul
            (f.derivative.continuous.measurable.comp (ih (l + 1) (by omega) r))).mul
            (f.continuous.measurable.comp (ih l (by omega) i)))

/-- Uniform even-moment integrability and boundedness (Equation (25)) for polynomial AMP
iterates $z^l_i$ across all $n > 0$ and $i \in [n]$. -/
theorem exists_integral_ampZIter_even_pow_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f : Polynomial ℝ) (l m : ℕ) :
    ∃ M > 0, ∀ (n : ℕ), 0 < n → ∀ i : Fin n,
      Integrable (fun ω ↦ (ampZIter f (W n ω) l i) ^ (2 * m)) (P n) ∧
      ∫ ω, (ampZIter f (W n ω) l i) ^ (2 * m) ∂(P n) ≤ M := by
  rcases m with _ | m
  · refine ⟨1, zero_lt_one, fun n hn i ↦ ?_⟩
    have : IsProbabilityMeasure (P n) :=
      ((isSKMatrixSeq_def t S P W).mp hW n hn).isProbabilityMeasure
    simp
  · obtain ⟨K_min, hKmin_pos, hKmin⟩ := hC.isSparsityScale.exists_pos_lower_bound
    obtain ⟨Mx, _, hbd_x⟩ := exists_integral_cxIter_even_pow_le hC.satisfiesAssK ht f l (m + 1)
    obtain ⟨⟨C₁, hC₁, hbd_1⟩, ⟨C₂, hC₂, hbd_2⟩⟩ :=
      prop_indep_amp hC ht hW f l (m + 1) (Nat.succ_pos m)
    refine ⟨3 ^ (2 * (m + 1)) * (Mx + C₁ / K_min + C₂ / K_min) + 1, by positivity,
      fun n hn i ↦ ?_⟩
    have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
    have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
    obtain ⟨hint_x, hle_x⟩ := hbd_x n hn (P n) (W n) hWn ∅ i
    obtain ⟨hint_1, hle_1⟩ := hbd_1 n hn i; obtain ⟨hint_2, hle_2⟩ := hbd_2 n hn i
    have hi12 : Integrable (fun ω ↦ (cxIter f (W n ω) l ∅ i) ^ (2 * (m + 1)) +
        (cxIter f (W n ω) l ∅ i - czIter f (W n ω) l i) ^ (2 * (m + 1))) (P n) :=
      hint_x.add hint_1
    have hi123 : Integrable (fun ω ↦ ((cxIter f (W n ω) l ∅ i) ^ (2 * (m + 1)) +
        (cxIter f (W n ω) l ∅ i - czIter f (W n ω) l i) ^ (2 * (m + 1))) +
        (czIter f (W n ω) l i - ampZIter f (W n ω) l i) ^ (2 * (m + 1))) (P n) :=
      hi12.add hint_2
    have hdom := hi123.const_mul (3 ^ (2 * (m + 1)))
    have hpt : ∀ ω : Ω n, (ampZIter f (W n ω) l i) ^ (2 * (m + 1)) ≤
        3 ^ (2 * (m + 1)) * ((cxIter f (W n ω) l ∅ i) ^ (2 * (m + 1)) +
          (cxIter f (W n ω) l ∅ i - czIter f (W n ω) l i) ^ (2 * (m + 1)) +
          (czIter f (W n ω) l i - ampZIter f (W n ω) l i) ^ (2 * (m + 1))) := fun ω ↦ by
      let a := cxIter f (W n ω) l ∅ i; let b := a - czIter f (W n ω) l i
      let c := czIter f (W n ω) l i - ampZIter f (W n ω) l i
      have hpow_abs : ∀ z : ℝ, |z| ^ (2 * (m + 1)) = z ^ (2 * (m + 1)) := fun z ↦ by
        rw [pow_mul, sq_abs, ← pow_mul]
      have htri : |ampZIter f (W n ω) l i| ≤ |a| + |b| + |c| := by
        have h1 := abs_sub (a - b) c; have h2 := abs_sub a b
        rw [show ampZIter f (W n ω) l i = a - b - c by dsimp [a, b, c]; ring]; linarith
      simpa [hpow_abs] using (pow_le_pow_left₀ (abs_nonneg _) htri (2 * (m + 1))).trans
        (add_three_pow_le (abs_nonneg a) (abs_nonneg b) (abs_nonneg c) (2 * (m + 1)))
    have hint_z : Integrable (fun ω ↦ (ampZIter f (W n ω) l i) ^ (2 * (m + 1))) (P n) :=
      hdom.mono' (((measurable_ampZIter f l i).pow_const _).comp_aemeasurable
        hWn.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ((even_two_mul (m + 1)).pow_nonneg _)]; exact hpt ω)
    refine ⟨hint_z, (integral_mono hint_z hdom hpt).trans ?_⟩
    rw [integral_const_mul, integral_add hi12 hint_2, integral_add hint_x hint_1]
    have h1_le := hle_1.trans (div_le_div_of_nonneg_left hC₁.le hKmin_pos (hKmin n hn))
    have h2_le := hle_2.trans (div_le_div_of_nonneg_left hC₂.le hKmin_pos (hKmin n hn))
    nlinarith [pow_nonneg (zero_le_three : (0 : ℝ) ≤ 3) (2 * (m + 1))]

/-- Uniform $L^b$ moment bound (Equation (25), `arxiv.tex`, lines 1796--1800) on
$\mathbb{E}|z^l_i|^b$ across all $n > 0$ and $i \in [n]$ for any real exponent $b > 0$. -/
theorem exists_integral_abs_ampZIter_rpow_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f : Polynomial ℝ) (l : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ M > 0, ∀ (n : ℕ), 0 < n → ∀ i : Fin n,
      Integrable (fun ω ↦ |ampZIter f (W n ω) l i| ^ b) (P n) ∧
      ∫ ω, |ampZIter f (W n ω) l i| ^ b ∂(P n) ≤ M := by
  let m : ℕ := Nat.ceil b + 1
  have hbm : b ≤ (2 * m : ℕ) := by
    dsimp only [m]; push_cast
    linarith [Nat.le_ceil b, (Nat.cast_nonneg (Nat.ceil b) : (0 : ℝ) ≤ Nat.ceil b)]
  obtain ⟨Mm, _, hMm⟩ := exists_integral_ampZIter_even_pow_le hC ht hW f l m
  refine ⟨1 + Mm, by positivity, fun n hn i ↦ ?_⟩
  have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  obtain ⟨hint_even, hle_even⟩ := hMm n hn i
  have hdom : Integrable (fun ω ↦ 1 + (ampZIter f (W n ω) l i) ^ (2 * m)) (P n) :=
    (integrable_const 1).add hint_even
  have hpt : ∀ x : ℝ, |x| ^ b ≤ 1 + x ^ (2 * m) := fun x ↦ by
    rw [← (by rw [pow_mul, sq_abs, ← pow_mul] : |x| ^ (2 * m) = x ^ (2 * m))]
    exact rpow_le_one_add_pow (abs_nonneg x) hb.le hbm
  have hint_b : Integrable (fun ω ↦ |ampZIter f (W n ω) l i| ^ b) (P n) :=
    hdom.mono' (((continuous_abs.rpow_const fun _ ↦ Or.inr hb.le).measurable.comp
      (measurable_ampZIter f l i)).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt _)
  refine ⟨hint_b, (integral_mono hint_b hdom fun _ ↦ hpt _).trans ?_⟩
  rw [integral_add (integrable_const 1) hint_even, integral_const, probReal_univ, one_smul]
  linarith

/-- Uniform supremum formulation of Equation (25) (`arxiv.tex`, lines 1796--1800):
$\sup_{n > 0} \max_{i \in [n]} \mathbb{E}|z^l_i|^b < \infty$ for every $b > 0$ and $l$. -/
theorem bddAbove_integral_abs_ampZIter_rpow
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f : Polynomial ℝ) (l : ℕ) {b : ℝ} (hb : 0 < b) :
    BddAbove (Set.range fun n : {n : ℕ // 0 < n} ↦
      ⨆ i : Fin n.1, ∫ ω, |ampZIter f (W n.1 ω) l i| ^ b ∂(P n.1)) := by
  obtain ⟨M, hM, hbd⟩ := exists_integral_abs_ampZIter_rpow_le hC ht hW f l hb
  exact ⟨M, by rintro _ ⟨n, rfl⟩; exact Real.iSup_le (fun i ↦ (hbd n.1 n.2 i).2) hM.le⟩

end Papers.arxiv_2604_25535
