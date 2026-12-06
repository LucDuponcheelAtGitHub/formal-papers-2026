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

public import Papers.arxiv_2609_12125.BranchBound
public import Papers.arxiv_2609_12125.InfiniteFixedPoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Infinite-Tree Classification and Full Fixed-Point / Exhaustion Theorems

Completes Section 1 and Section 5.2
(lines 1433–1574) of Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau
Curvature* (`arXiv:2609.12125`), under standard Lean axioms:

* **Lemma 5.4**:
  `finite_branchVertexSet_and_ncard_le_of_llyDistortion_lt_top`, proving that whenever
  `DN_LLY(T) < ∞` on a locally finite tree `T`, the branch-vertex set `B(T)` is finite and
  satisfies `|B(T)| ≤ ⌈DN_LLY(T)⌉`.
* **One-ended finite-branch characterization**:
  `isTreeWithAttachedRay_iff_isOneEnded_and_finite_branchVertexSet`, proving that `T` is obtained
  from a finite tree by attaching a degree-two ray if and only if `T` is one-ended with finitely
  many branch vertices.
* **Theorem 1.7**:
  `llyDistortion_lt_top_iff_xor_doubleRay_attachedRay` and `infinite_tree_classification`, proving
  that a locally finite infinite tree `T` has `DN_LLY(T) < ∞` if and only if `T` is exclusively
  either a double ray or a finite tree with an attached degree-two ray, with finite end space
  `1 ≤ |Ends(T)| ≤ 2` (`|Ends(T)| = 2` precisely in the double-ray case) and
  `|B(T)| ≤ ⌈DN_LLY(T)⌉`.
* **Theorem 1.6**:
  `existsUnique_boundedNormFixedPoint_of_llyDistortion_lt_top`, `canonicalInfTreeWeight`,
  `llyDistortion_eq_weightSupNorm_canonicalInfTreeWeight`,
  `eq_canonicalInfTreeWeight_of_normalized_optimal`,
  `isOptimalWeight_iff_exists_pos_smul_canonicalInfTreeWeight`,
  `canonicalInfTreeWeight_of_isPendantEdge`,
  `edgeWeightedLinLuYau_canonicalInfTreeWeight_of_isNonPendantEdge`,
  `tendsto_canonicalInfTreeWeight_exhaustion`, and `infinite_tree_fixed_exhaustion`.

## Source correspondence

Corresponds to Section 1 (Theorems 1.6 and 1.7) and Section 5.2 (lines 1433–1574) of the staged
source paper (`arXiv:2609.12125`):

* `\label{lem:infinite-branch-set}`, `\label{eq:infinite-branch-bound}`:
  `finite_branchVertexSet_and_ncard_le_of_llyDistortion_lt_top`.
* `\label{thm:ends-intro}`, `\label{eq:infinite-branch-bound-intro}`:
  `isTreeWithAttachedRay_iff_isOneEnded_and_finite_branchVertexSet`,
  `llyDistortion_lt_top_iff_xor_doubleRay_attachedRay`, `infinite_tree_classification`.
* `\label{thm:infinite-fixed-exhaustion-intro}`,
  `\label{eq:exhaustion-intro}`: `existsUnique_boundedNormFixedPoint_of_llyDistortion_lt_top`,
  `canonicalInfTreeWeight`, `isBoundedNormFixedPoint_canonicalInfTreeWeight`,
  `eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint`,
  `llyDistortion_eq_weightSupNorm_canonicalInfTreeWeight`,
  `eq_canonicalInfTreeWeight_of_normalized_optimal`,
  `isOptimalWeight_iff_exists_pos_smul_canonicalInfTreeWeight`,
  `canonicalInfTreeWeight_of_isPendantEdge`,
  `edgeWeightedLinLuYau_canonicalInfTreeWeight_of_isNonPendantEdge`,
  `tendsto_canonicalInfTreeWeight_exhaustion`, `infinite_tree_fixed_exhaustion`.

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph Topology
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. Infinite Branch-Vertex Bound (Lemma 5.4) -/

section InfiniteBranchBound

variable {V : Type*}

/-- For every locally finite tree `T` with `DN_LLY(T) < ∞`, the branch-vertex set `B(T)` is
finite and satisfies `|B(T)| ≤ ⌈DN_LLY(T)⌉`. -/
theorem finite_branchVertexSet_and_ncard_le_of_llyDistortion_lt_top {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    T.branchVertexSet.Finite ∧ T.branchVertexSet.ncard ≤ Nat.ceil (llyDistortion T).toReal := by
  classical
  have hfin_card : ∀ F : Finset V, (F : Set V) ⊆ T.branchVertexSet →
      F.card ≤ Nat.ceil (llyDistortion T).toReal := by
    intro F hF
    obtain ⟨U, hU, hsub⟩ :=
      exists_isTreeExhaustion_of_finite hT (F ∪ F.biUnion fun v ↦ T.neighborFinset v)
    have hU0_fin : (U 0).Finite := hU.finite 0
    have hU0_tree : (T.induce (U 0)).IsTree := hU.isTree 0
    have : Finite (U 0) := hU0_fin.to_subtype
    have hF_U0 : ∀ v ∈ F, v ∈ U 0 := fun v hv ↦
      hsub (by simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]; exact Or.inl hv)
    let S₀ : Finset (U 0) :=
      F.attach.map ⟨fun v ↦ ⟨v.1, hF_U0 v.1 v.2⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
    have hS₀_sub : (S₀ : Set (U 0)) ⊆ (T.induce (U 0)).branchVertexSet := by
      rintro ⟨v, hv⟩ hvS
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists, S₀] at hvS
      obtain ⟨w, hwF, hweq⟩ := hvS
      have hweq' : w = v := congrArg Subtype.val hweq
      subst hweq'
      obtain ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ := (T.isBranchVertex_iff).1 (hF hwF)
      have hnbr_U0 : ∀ u : V, T.Adj w u → u ∈ U 0 := fun u hwu ↦ hsub (by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion,
          mem_neighborFinset]
        exact Or.inr ⟨w, hwF, hwu⟩)
      rw [mem_branchVertexSet_iff, isBranchVertex_iff]
      refine ⟨⟨u₁, hnbr_U0 u₁ h1⟩, ⟨u₂, hnbr_U0 u₂ h2⟩, ⟨u₃, hnbr_U0 u₃ h3⟩, h1, h2, h3,
        fun h ↦ h12 (congrArg Subtype.val h), fun h ↦ h13 (congrArg Subtype.val h),
        fun h ↦ h23 (congrArg Subtype.val h)⟩
    have hcard_le : F.card ≤ (T.induce (U 0)).branchVertexSet.ncard := by
      have hS₀_card : F.card = S₀.card := by simp [S₀]
      rw [hS₀_card, ← Set.ncard_coe_finset S₀]
      exact Set.ncard_le_ncard hS₀_sub (Set.toFinite _)
    have hceil_U0 : (T.induce (U 0)).branchVertexSet.ncard ≤
        Nat.ceil (llyDistortion (T.induce (U 0))).toReal :=
      card_branchVertexSet_le_ceil_llyDistortion hU0_tree
    have hD_le : llyDistortion (T.induce (U 0)) ≤ llyDistortion T :=
      llyDistortion_induce_le hT hU0_tree
    have hD_bot : llyDistortion (T.induce (U 0)) ≠ ⊥ := by
      have h1 := one_le_llyDistortion (T.induce (U 0))
      intro hbot
      rw [hbot] at h1
      exact not_le_of_gt (EReal.bot_lt_coe 1) h1
    have htoReal : (llyDistortion (T.induce (U 0))).toReal ≤ (llyDistortion T).toReal :=
      EReal.toReal_le_toReal hD_le hD_bot hfin.ne
    exact hcard_le.trans (hceil_U0.trans (Nat.ceil_mono htoReal))
  have hB_fin : T.branchVertexSet.Finite := by
    by_contra hB_inf
    obtain ⟨F, hF_sub, hF_card⟩ :=
      Set.Infinite.exists_subset_card_eq hB_inf (Nat.ceil (llyDistortion T).toReal + 1)
    have hle := hfin_card F hF_sub
    omega
  refine ⟨hB_fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hB_fin]
  exact hfin_card hB_fin.toFinset (by simp)

end InfiniteBranchBound

/-! ### 2. One-Ended Finite-Branch Characterization -/

section AttachedRayEquivalence

variable {V : Type*}

private lemma neighborFinset_ray_succ_eq_pair {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] {r : ℕ → V} (hr : G.IsRay r) (n : ℕ) (hdeg : G.degree (r (n + 1)) = 2) :
    G.neighborFinset (r (n + 1)) = {r n, r (n + 2)} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset _ _).2 (hr.2 n).symm
    · exact (G.mem_neighborFinset _ _).2 (hr.2 (n + 1))
  · have hne : r n ≠ r (n + 2) := hr.1.ne (by omega)
    rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hdeg]

private lemma degree_eq_two_of_isRay_not_branchVertex {T : SimpleGraph V} [T.LocallyFinite]
    {r : ℕ → V} (hr : T.IsRay r) {m : ℕ} (hnot : ¬ T.IsBranchVertex (r (m + 1))) :
    T.degree (r (m + 1)) = 2 := by
  classical
  have hlt3 : T.degree (r (m + 1)) < 3 := by
    by_contra hge3
    exact hnot ((T.isBranchVertex_iff_three_le_degree).2 (not_lt.1 hge3))
  have hne : r m ≠ r (m + 2) := hr.1.ne (by omega)
  have h2le : 2 ≤ T.degree (r (m + 1)) := by
    have hpair : ({r m, r (m + 2)} : Finset V) ⊆ T.neighborFinset (r (m + 1)) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact (hr.2 m).symm
      · exact hr.2 (m + 1)
    rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne]
    exact Finset.card_le_card hpair
  omega

private lemma bridgeReachSet_ray_one_zero {T : SimpleGraph V} [T.LocallyFinite]
    {r : ℕ → V} (hr : IsDegreeTwoRay T r) :
    T.bridgeReachSet (r 1) (r 0) = Set.range (fun k ↦ r (k + 1)) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨p⟩ := mem_bridgeReachSet.1 hz
    suffices hwalk : ∀ {a b : V}, (T.deleteEdges {s(r 1, r 0)}).Walk a b →
        a ∈ Set.range (fun k ↦ r (k + 1)) → b ∈ Set.range (fun k ↦ r (k + 1)) from
      hwalk p ⟨0, rfl⟩
    intro a b q
    induction q with
    | nil => exact id
    | @cons a m b hadj q ih =>
      rintro ⟨k, rfl⟩
      obtain ⟨hadjT, hne_edge⟩ := deleteEdges_adj.1 hadj
      have hnbr := neighborFinset_ray_succ_eq_pair hr.isRay k (hr.degree_eq_two (k + 1))
      have hm_mem : m ∈ T.neighborFinset (r (k + 1)) := (T.mem_neighborFinset _ _).2 hadjT
      rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hm_mem
      refine ih ?_
      rcases hm_mem with rfl | rfl
      · cases k with
        | zero => exact False.elim (hne_edge rfl)
        | succ k' => exact ⟨k', rfl⟩
      · exact ⟨k + 1, rfl⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact T.self_mem_bridgeReachSet (r 1) (r 0)
    | succ k ih =>
      have hadj : T.Adj (r (k + 1)) (r (k + 2)) := hr.isRay.2 (k + 1)
      have hne_edge : s(r (k + 1), r (k + 2)) ≠ s(r 1, r 0) := by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have := hr.isRay.1 h2; omega
        · have := hr.isRay.1 h1; omega
      exact (hadj.mem_bridgeReachSet_iff hne_edge).1 ih

/-- A locally finite tree `T` is obtained from a finite tree by attaching a degree-two ray if and
only if `T` is one-ended with finitely many branch vertices. -/
theorem isTreeWithAttachedRay_iff_isOneEnded_and_finite_branchVertexSet {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) :
    IsTreeWithAttachedRay T ↔ T.IsOneEnded ∧ T.branchVertexSet.Finite := by
  classical
  refine ⟨fun h ↦ ⟨h.isOneEnded, h.finite_branchVertexSet⟩, fun ⟨hOne, hB⟩ ↦ ?_⟩
  obtain ⟨u⟩ := hOne
  let ω₀ : T.GraphEnd := u.default
  obtain ⟨q, hq⟩ : ∃ q : T.Ray, q.toEnd = ω₀ := by
    induction ω₀ using GraphEnd.ind with
    | h q => exact ⟨q, rfl⟩
  obtain ⟨N, hN⟩ := q.eventually_notMem_of_finite hB
  let M : ℕ := N + 1
  let r : ℕ → V := fun n ↦ q.1 (M + n)
  have hr_ray : T.IsRay r :=
    ⟨q.injective.comp (add_right_injective M), fun n ↦ by
      simpa [r, add_assoc] using q.adj (M + n)⟩
  have hr_deg2 : IsDegreeTwoRay T r := by
    refine (isDegreeTwoRay_iff T r).2 ⟨hr_ray, fun n ↦ ?_⟩
    have hnot_br : ¬ T.IsBranchVertex (q.1 (N + n + 1)) := hN (N + n + 1) (by omega)
    have hdeg := degree_eq_two_of_isRay_not_branchVertex q.2 hnot_br
    rwa [show r n = q.1 (N + n + 1) from congrArg q.1 (by omega)]
  let K : Set V := T.bridgeReachSet (r 0) (r 1)
  have hbr : T.IsBridge s(r 0, r 1) := hT.isBridge_of_adj (hr_ray.2 0)
  have hK_compl : Kᶜ = Set.range (fun k ↦ r (k + 1)) := by
    rw [show Kᶜ = T.bridgeReachSet (r 1) (r 0) from
      hT.connected.preconnected.compl_bridgeReachSet hbr]
    exact bridgeReachSet_ray_one_zero hr_deg2
  have huniv : K ∪ Set.range r = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · obtain ⟨k, rfl⟩ : x ∈ Set.range (fun k ↦ r (k + 1)) := by rwa [← hK_compl]
      exact Or.inr ⟨k + 1, rfl⟩
  have hinter : K ∩ Set.range r = {r 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxK, k, rfl⟩
      cases k with
      | zero => rfl
      | succ k =>
        have hnot : r (k + 1) ∈ Kᶜ := hK_compl ▸ ⟨k, rfl⟩
        exact False.elim (hnot hxK)
    · rintro rfl
      exact ⟨T.self_mem_bridgeReachSet (r 0) (r 1), 0, rfl⟩
  have hK_tree : (T.induce K).IsTree := hT.isTree_induce_bridgeReachSet (r 0) (r 1)
  have hK_fin : K.Finite := by
    by_contra hK_inf
    have hInfK : Infinite K := Set.Infinite.to_subtype hK_inf
    rcases hK_tree.connected.exists_infinite_neighborSet_or_exists_isRay with
      ⟨v, hv_inf⟩ | ⟨sK, hsK⟩
    · exact hv_inf (Set.toFinite _)
    · let s : T.Ray :=
        ⟨fun n ↦ (sK n).1, Subtype.val_injective.comp hsK.1, fun n ↦ hsK.2 n⟩
      let rRay : T.Ray := ⟨r, hr_ray⟩
      have : Unique T.GraphEnd := u
      have heq_end : s.toEnd = rRay.toEnd := Subsingleton.elim s.toEnd rRay.toEnd
      have hS_fin : ({r 0} : Set V).Finite := Set.finite_singleton (r 0)
      have hcomp : s.endComponent hS_fin = rRay.endComponent hS_fin :=
        (Ray.toEnd_eq_iff.1 heq_end) hS_fin
      obtain ⟨N₁, hN₁⟩ := s.eventually_mem_endComponent hS_fin
      obtain ⟨N₂, hN₂⟩ := rRay.eventually_mem_endComponent hS_fin
      let m : ℕ := max (max N₁ N₂) 1
      obtain ⟨_, hc1⟩ := hN₁ m (le_trans (le_max_left _ _) (le_max_left _ _))
      obtain ⟨_, hc2⟩ := hcomp ▸ hN₂ m (le_trans (le_max_right _ _) (le_max_left _ _))
      obtain ⟨p⟩ := ConnectedComponent.exact (hc1.trans hc2.symm)
      let pT := p.map (Embedding.induce (G := T) ({r 0}ᶜ : Set V)).toHom
      have hr0_not_supp : r 0 ∉ pT.support := by
        intro hmem
        dsimp only [pT] at hmem
        rw [Walk.support_map, List.mem_map] at hmem
        obtain ⟨z, _, hz⟩ := hmem
        exact z.2 hz
      have hedge_not : s(r 0, r 1) ∉ pT.edges := fun hmem ↦
        hr0_not_supp (Walk.fst_mem_support_of_mem_edges pT hmem)
      have hreach_del : (T.deleteEdges {s(r 0, r 1)}).Reachable (s.1 m) (rRay.1 m) :=
        reachable_deleteEdges_iff_exists_walk.2 ⟨pT, hedge_not⟩
      have hsm_K : s.1 m ∈ K := (sK m).2
      have hrm_K : rRay.1 m ∈ K :=
        mem_bridgeReachSet.2 ((mem_bridgeReachSet.1 hsm_K).trans hreach_del)
      have hm1 : 1 ≤ m := le_max_right _ _
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hrm_compl : rRay.1 m ∈ Kᶜ := hK_compl ▸ ⟨j, by simp [rRay, hj]⟩
      exact hrm_compl hrm_K
  rw [isTreeWithAttachedRay_iff]
  exact ⟨K, r, hK_fin, hK_tree, hr_deg2, huniv, hinter⟩

end AttachedRayEquivalence

/-! ### 3. Structural Helpers and Forward Direction of Theorem 1.7 -/

section ClassificationForward

variable {V : Type*}

private lemma degree_pos_of_infinite {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.Connected) (v : V) : 1 ≤ T.degree v := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hT v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hvw _ =>
    rw [← card_neighborFinset_eq_degree, Finset.one_le_card]
    exact ⟨w, (T.mem_neighborFinset v w).2 hvw⟩

private lemma dist_getVert_le_sub {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba
      simp
    · have hab' : a ≤ b := by omega
      have hadj : G.Adj (p.getVert b) (p.getVert (b + 1)) := p.adj_getVert_succ (by omega)
      have h1 := ih hab' (by omega)
      have h2 : G.dist (p.getVert b) (p.getVert (b + 1)) = 1 := dist_eq_one_iff_adj.2 hadj
      have htri : G.dist (p.getVert a) (p.getVert (b + 1)) ≤
          G.dist (p.getVert a) (p.getVert b) + G.dist (p.getVert b) (p.getVert (b + 1)) :=
        hG.dist_triangle
      omega

private lemma dist_getVert_eq_sub_of_length {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (p : G.Walk u v) (hlen : p.length = G.dist u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have h1 : G.dist u (p.getVert a) ≤ a := by
    simpa using dist_getVert_le_sub hG p (Nat.zero_le a) (hab.trans hb)
  have h2 : G.dist (p.getVert a) (p.getVert b) ≤ b - a := dist_getVert_le_sub hG p hab hb
  have h3 : G.dist (p.getVert b) v ≤ p.length - b := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub hG p hb le_rfl
  have htri₁ : G.dist u v ≤ G.dist u (p.getVert b) + G.dist (p.getVert b) v := hG.dist_triangle
  have htri₂ : G.dist u (p.getVert b) ≤
      G.dist u (p.getVert a) + G.dist (p.getVert a) (p.getVert b) := hG.dist_triangle
  omega

private lemma dist_treeParent_eq_sub_one {T : SimpleGraph V} (hT : T.IsTree) {o y : V}
    (hy : y ≠ o) : T.dist o (hT.treeParent o y) = T.dist o y - 1 := by
  have h := hT.vertexLength_treeParent_add_one hy
  rw [vertexLength_def, vertexLength_def] at h
  omega

private lemma children_subsingleton_of_no_branch {T : SimpleGraph V}
    (hT : T.IsTree) (hB : T.branchVertexSet = ∅) (o z : V) (hzo : z ≠ o) :
    (hT.children o z).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  by_contra hne
  let p := hT.treeParent o z
  have hp : hT.IsChild o p z := hT.isChild_treeParent hzo
  have hp_ne₁ : p ≠ c₁ := fun heq ↦ by
    have h1 := hp.vertexLength_eq; have h2 := hc₁.vertexLength_eq; rw [heq] at h1; omega
  have hp_ne₂ : p ≠ c₂ := fun heq ↦ by
    have h1 := hp.vertexLength_eq; have h2 := hc₂.vertexLength_eq; rw [heq] at h1; omega
  have hbr : z ∈ T.branchVertexSet := by
    rw [mem_branchVertexSet_iff, isBranchVertex_iff]
    exact ⟨p, c₁, c₂, hp.adj.symm, hc₁.adj, hc₂.adj, hp_ne₁, hp_ne₂, hne⟩
  rw [hB] at hbr
  exact hbr

private lemma isTreeWithAttachedRay_of_no_branch_exists_leaf {T : SimpleGraph V} [T.LocallyFinite]
    [Infinite V] (hT : T.IsTree) (hB : T.branchVertexSet = ∅) {v₀ : V} (hv₀ : T.degree v₀ = 1) :
    IsTreeWithAttachedRay T := by
  classical
  have hchild_sub : ∀ z : V, (hT.children v₀ z).Subsingleton := by
    intro z
    by_cases hzv : z = v₀
    · subst hzv
      exact fun c₁ hc₁ c₂ hc₂ ↦ ((T.isLeaf_iff_degree_eq_one).2 hv₀).eq_of_adj hc₁.adj hc₂.adj
    · exact children_subsingleton_of_no_branch hT hB v₀ z hzv
  have hlevel_sub : ∀ n : ℕ, {y : V | T.dist v₀ y = n}.Subsingleton := by
    intro n
    induction n with
    | zero =>
      intro y₁ hy₁ y₂ hy₂
      simp only [Set.mem_ofPred_eq, hT.connected.dist_eq_zero_iff] at hy₁ hy₂
      exact hy₁.symm.trans hy₂
    | succ n ih =>
      intro y₁ hy₁ y₂ hy₂
      simp only [Set.mem_ofPred_eq] at hy₁ hy₂
      have hy₁_ne : y₁ ≠ v₀ := by rintro rfl; simp at hy₁
      have hy₂_ne : y₂ ≠ v₀ := by rintro rfl; simp at hy₂
      have hp₁ : T.dist v₀ (hT.treeParent v₀ y₁) = n := by
        rw [dist_treeParent_eq_sub_one hT hy₁_ne, hy₁]; rfl
      have hp₂ : T.dist v₀ (hT.treeParent v₀ y₂) = n := by
        rw [dist_treeParent_eq_sub_one hT hy₂_ne, hy₂]; rfl
      have hpeq := ih hp₁ hp₂
      exact hchild_sub (hT.treeParent v₀ y₁) (hT.isChild_treeParent hy₁_ne)
        (hpeq ▸ hT.isChild_treeParent hy₂_ne)
  have hlevel_ne : ∀ n : ℕ, ∃ y : V, T.dist v₀ y = n := by
    intro n
    have hball_fin : (hT.ballFinset v₀ n : Set V).Finite := Finset.finite_toSet _
    have hex : ∃ z : V, z ∉ (hT.ballFinset v₀ n : Set V) := by
      by_contra hall; push Not at hall
      exact Set.infinite_univ (hball_fin.subset fun z _ ↦ hall z)
    obtain ⟨z, hz⟩ := hex
    simp only [Finset.mem_coe, IsTree.mem_ballFinset_iff, vertexLength_def, not_le] at hz
    let p := hT.uniquePath v₀ z
    have hlen : p.length = T.dist v₀ z := hT.uniquePath_length_eq_dist v₀ z
    refine ⟨p.getVert n, ?_⟩
    simpa [Walk.getVert_zero] using
      dist_getVert_eq_sub_of_length hT.connected p hlen (Nat.zero_le n) (by omega)
  let u : ℕ → V := fun n ↦ (hlevel_ne n).choose
  have hu_dist : ∀ n : ℕ, T.dist v₀ (u n) = n := fun n ↦ (hlevel_ne n).choose_spec
  have hu_inj : Function.Injective u := fun m n hmn ↦ by
    have h1 := hu_dist m; rw [hmn, hu_dist n] at h1; exact h1.symm
  have hu_surj : Function.Surjective u := fun x ↦
    ⟨T.dist v₀ x, hlevel_sub (T.dist v₀ x) (hu_dist (T.dist v₀ x)) rfl⟩
  have hu_adj : ∀ n : ℕ, T.Adj (u n) (u (n + 1)) := by
    intro n
    have hne : u (n + 1) ≠ v₀ := fun h ↦ by
      have hd := hu_dist (n + 1); rw [h, SimpleGraph.dist_self] at hd; omega
    have hp_dist : T.dist v₀ (hT.treeParent v₀ (u (n + 1))) = n := by
      rw [dist_treeParent_eq_sub_one hT hne, hu_dist (n + 1)]; rfl
    have hpeq : hT.treeParent v₀ (u (n + 1)) = u n := hlevel_sub n hp_dist (hu_dist n)
    simpa [hpeq] using hT.adj_treeParent hne
  have hu_deg2 : ∀ j ≥ 1, T.degree (u j) = 2 := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact degree_eq_two_of_isRay_not_branchVertex ⟨hu_inj, hu_adj⟩
      fun hbr ↦ by rw [← mem_branchVertexSet_iff, hB] at hbr; exact hbr
  let r : ℕ → V := fun n ↦ u (n + 1)
  rw [isTreeWithAttachedRay_iff]
  refine ⟨{u 0, u 1}, r, (Set.finite_singleton (u 1)).insert (u 0), ?_, ?_, ?_, ?_⟩
  · refine ⟨(connected_iff _).2 ⟨?_, ⟨⟨u 0, by simp⟩⟩⟩, hT.isAcyclic.induce _⟩
    have h01 : (T.induce ({u 0, u 1} : Set V)).Adj ⟨u 0, by simp⟩ ⟨u 1, by simp⟩ := hu_adj 0
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [.refl _, h01.reachable, h01.symm.reachable, .refl _]
  · refine (isDegreeTwoRay_iff T r).2
      ⟨⟨fun _ _ h ↦ by have := hu_inj h; omega, fun n ↦ hu_adj (n + 1)⟩,
       fun n ↦ hu_deg2 (n + 1) (by omega)⟩
  · ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Set.mem_univ, iff_true]
    obtain ⟨k, rfl⟩ := hu_surj x
    cases k with
    | zero => exact Or.inl (Or.inl rfl)
    | succ k => exact Or.inr ⟨k, rfl⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨rfl | rfl, m, hm⟩
      · have := hu_inj hm; omega
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, 0, rfl⟩

private lemma exists_sector_ray_of_no_branch {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hB : T.branchVertexSet = ∅) {o c : V} (hoc : T.Adj o c)
    (hinf : (T.bridgeReachSet c o).Infinite) :
    ∃ seq : ℕ → V, seq 0 = c ∧
      (∀ n : ℕ, seq n ∈ T.bridgeReachSet c o) ∧
      (∀ n : ℕ, T.dist o (seq n) = n + 1) ∧
      (∀ n : ℕ, T.Adj (seq n) (seq (n + 1))) ∧
      (∀ y ∈ T.bridgeReachSet c o, ∀ n : ℕ, T.dist o y = n + 1 → y = seq n) := by
  classical
  have hsec_eq : T.bridgeReachSet c o = hT.sector o c := hT.bridgeReachSet_eq_sector hoc
  have hc_dist : T.dist o c = 1 := dist_eq_one_iff_adj.2 hoc
  have hsub : ∀ n : ℕ, {y ∈ hT.sector o c | T.dist o y = n + 1}.Subsingleton := by
    intro n
    induction n with
    | zero =>
      have h_eq_c : ∀ y : V, y ∈ hT.sector o c ∧ T.dist o y = 1 → y = c := by
        rintro y ⟨hy_sec, hy_dist⟩
        have hoy : T.Adj o y := dist_eq_one_iff_adj.1 hy_dist
        have hp₀ : (Walk.cons hoy .nil).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hoy.ne])
        have hc_supp : c ∈ (Walk.cons hoy .nil).support :=
          hT.uniquePath_eq_of_isPath hp₀ ▸ hy_sec
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hc_supp
        exact (hc_supp.resolve_left hoc.ne.symm).symm
      exact fun y₁ hy₁ y₂ hy₂ ↦ (h_eq_c y₁ hy₁).trans (h_eq_c y₂ hy₂).symm
    | succ n ih =>
      intro y₁ hy₁ y₂ hy₂
      simp only [Set.mem_ofPred_eq] at hy₁ hy₂
      have hy₁_ne : y₁ ≠ o := by rintro rfl; simp at hy₁
      have hy₂_ne : y₂ ≠ o := by rintro rfl; simp at hy₂
      have hpy₁_ne : hT.treeParent o y₁ ≠ o := fun heq ↦ by
        have h := dist_treeParent_eq_sub_one hT hy₁_ne; rw [heq, SimpleGraph.dist_self] at h
        omega
      have hp₁_sec : hT.treeParent o y₁ ∈ hT.sector o c := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hy₁_ne).1 hy₁.1 with heq | hanc
        · exfalso; rw [heq, hy₁.2] at hc_dist; omega
        · exact hanc
      have hp₂_sec : hT.treeParent o y₂ ∈ hT.sector o c := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hy₂_ne).1 hy₂.1 with heq | hanc
        · exfalso; rw [heq, hy₂.2] at hc_dist; omega
        · exact hanc
      have hp₁_dist : T.dist o (hT.treeParent o y₁) = n + 1 := by
        rw [dist_treeParent_eq_sub_one hT hy₁_ne, hy₁.2]; rfl
      have hp₂_dist : T.dist o (hT.treeParent o y₂) = n + 1 := by
        rw [dist_treeParent_eq_sub_one hT hy₂_ne, hy₂.2]; rfl
      have hpeq := ih ⟨hp₁_sec, hp₁_dist⟩ ⟨hp₂_sec, hp₂_dist⟩
      exact children_subsingleton_of_no_branch hT hB o (hT.treeParent o y₁) hpy₁_ne
        (hT.isChild_treeParent hy₁_ne) (hpeq ▸ hT.isChild_treeParent hy₂_ne)
  have hne : ∀ n : ℕ, ∃ y : V, y ∈ hT.sector o c ∧ T.dist o y = n + 1 := by
    intro n
    have hball_fin : (hT.ballFinset o (n + 1) : Set V).Finite := Finset.finite_toSet _
    have hex : ∃ z ∈ hT.sector o c, z ∉ (hT.ballFinset o (n + 1) : Set V) := by
      by_contra hno; push Not at hno
      exact (hsec_eq ▸ hinf) (hball_fin.subset hno)
    obtain ⟨z, hz_sec, hz_out⟩ := hex
    simp only [Finset.mem_coe, IsTree.mem_ballFinset_iff, vertexLength_def, not_le] at hz_out
    let q := hT.uniquePath c z
    have hq_len : q.length = T.dist c z := hT.uniquePath_length_eq_dist c z
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.1 hz_sec
    let y : V := q.getVert n
    have hcy : T.dist c y = n := by
      simpa [Walk.getVert_zero] using
        dist_getVert_eq_sub_of_length hT.connected q hq_len (Nat.zero_le n) (by omega)
    have hoy : T.dist o y = n + 1 := by
      have hsplit : (hT.uniquePath o c).append q = hT.uniquePath o z :=
        hT.uniquePath_append_of_mem_support hz_sec
      have hp_len : (hT.uniquePath o z).length = T.dist o z := hT.uniquePath_length_eq_dist o z
      have hoc_len : (hT.uniquePath o c).length = 1 := by
        rw [hT.uniquePath_length_eq_dist, hc_dist]
      have hy_eq : y = (hT.uniquePath o z).getVert (n + 1) := by
        rw [← hsplit, Walk.getVert_append]
        have hlt : ¬ (n + 1 < 1) := by omega
        simp [y, hoc_len, hlt]
      rw [hy_eq]
      simpa [Walk.getVert_zero] using dist_getVert_eq_sub_of_length hT.connected
        (hT.uniquePath o z) hp_len (Nat.zero_le (n + 1)) (by omega)
    have hy_sec : y ∈ hT.sector o c := by
      rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, hc_dist, hcy, hoy]; omega
    exact ⟨y, hy_sec, hoy⟩
  let seq : ℕ → V := fun n ↦ (hne n).choose
  have hseq_mem : ∀ n : ℕ, seq n ∈ T.bridgeReachSet c o := fun n ↦
    hsec_eq ▸ (hne n).choose_spec.1
  have hseq_dist : ∀ n : ℕ, T.dist o (seq n) = n + 1 := fun n ↦ (hne n).choose_spec.2
  have hseq0 : seq 0 = c :=
    hsub 0 ⟨hsec_eq ▸ hseq_mem 0, hseq_dist 0⟩ ⟨hT.self_mem_sector o c, hc_dist⟩
  have hseq_adj : ∀ n : ℕ, T.Adj (seq n) (seq (n + 1)) := by
    intro n
    have hne_o : seq (n + 1) ≠ o := fun h ↦
      (hT.isBridge_of_adj hoc).notMem_bridgeReachSet_swap (h ▸ hseq_mem (n + 1))
    have hp_dist : T.dist o (hT.treeParent o (seq (n + 1))) = n + 1 := by
      rw [dist_treeParent_eq_sub_one hT hne_o, hseq_dist (n + 1)]; rfl
    have hp_sec : hT.treeParent o (seq (n + 1)) ∈ hT.sector o c := by
      have hanc : hT.IsAncestor o c (seq (n + 1)) :=
        hT.mem_sector_iff.1 (hsec_eq ▸ hseq_mem (n + 1))
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hne_o).1 hanc with heq | hanc'
      · exfalso; rw [heq, hseq_dist (n + 1)] at hc_dist; omega
      · exact hanc'
    have hpeq := hsub n ⟨hp_sec, hp_dist⟩ ⟨hsec_eq ▸ hseq_mem n, hseq_dist n⟩
    simpa [hpeq] using hT.adj_treeParent hne_o
  exact ⟨seq, hseq0, hseq_mem, hseq_dist, hseq_adj, fun y hy n hn ↦
    hsub n ⟨hsec_eq ▸ hy, hn⟩ ⟨hsec_eq ▸ hseq_mem n, hseq_dist n⟩⟩

private lemma isDoubleRay_of_no_branch_no_leaf {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) (hB : T.branchVertexSet = ∅) (hnol : ∀ v : V, T.degree v ≠ 1) :
    IsDoubleRay T := by
  classical
  have hdeg2 : ∀ v : V, T.degree v = 2 := fun v ↦ by
    have h1 := degree_pos_of_infinite hT.connected v
    have hne1 := hnol v
    have hlt3 : T.degree v < 3 := by
      by_contra hge3
      have hmem : v ∈ T.branchVertexSet :=
        (T.isBranchVertex_iff_three_le_degree).2 (not_lt.1 hge3)
      rw [hB] at hmem; exact hmem
    omega
  obtain ⟨o⟩ := hT.connected.nonempty
  have hcard2 : (T.neighborFinset o).card = 2 := by rw [card_neighborFinset_eq_degree, hdeg2 o]
  obtain ⟨a, b, hab_ne, hnbr_o⟩ := Finset.card_eq_two.1 hcard2
  have hoa : T.Adj o a := (T.mem_neighborFinset o a).1 (hnbr_o ▸ by simp)
  have hob : T.Adj o b := (T.mem_neighborFinset o b).1 (hnbr_o ▸ by simp)
  let A : Set V := T.bridgeReachSet a o
  let B : Set V := T.bridgeReachSet b o
  have hdisj : Disjoint A B :=
    hT.pairwise_disjoint_bridgeReachSet_neighborSet o (i := ⟨a, hoa⟩) (j := ⟨b, hob⟩)
      (fun h ↦ hab_ne (congrArg Subtype.val h))
  have hAB_compl : A ∪ B = ({o} : Set V)ᶜ := by
    rw [← hT.biUnion_bridgeReachSet_neighborSet o]
    ext v
    simp only [Set.mem_union, Set.mem_iUnion, mem_neighborSet, ← mem_neighborFinset, hnbr_o,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (ha | hb)
      exacts [⟨a, Or.inl rfl, ha⟩, ⟨b, Or.inr rfl, hb⟩]
    · rintro ⟨_, rfl | rfl, hmem⟩
      exacts [Or.inl hmem, Or.inr hmem]
  have hbranch_inf : ∀ {c : V} (hoc : T.Adj o c), (T.bridgeReachSet c o).Infinite := by
    intro c hoc hfin
    let S : Finset V := hfin.toFinset
    have hS_ne : S.Nonempty := ⟨c, hfin.mem_toFinset.2 (T.self_mem_bridgeReachSet c o)⟩
    obtain ⟨z, hzS, hz_max⟩ := Finset.exists_max_image S (fun v ↦ T.dist o v) hS_ne
    have hz_mem : z ∈ T.bridgeReachSet c o := hfin.mem_toFinset.1 hzS
    have hzo : z ≠ o := fun h ↦ (hT.isBridge_of_adj hoc).notMem_bridgeReachSet_swap (h ▸ hz_mem)
    have hno_child : ∀ w : V, ¬ hT.IsChild o z w := fun w hcw ↦ by
      have hz_anc := hT.mem_sector_iff.1 (hT.bridgeReachSet_eq_sector hoc ▸ hz_mem)
      have hwS : w ∈ S := hfin.mem_toFinset.2
        ((hT.bridgeReachSet_eq_sector hoc).symm ▸ hT.isAncestor_trans hz_anc hcw.isAncestor)
      have hw_le : T.dist o w ≤ T.dist o z := hz_max w hwS
      have hlen := hcw.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at hlen; omega
    have hnbr_sub : T.neighborFinset z ⊆ {hT.treeParent o z} := fun w hw ↦ by
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).1 ((T.mem_neighborFinset _ _).1 hw) with
        hc | hp
      · exact (hno_child w hc).elim
      · rw [Finset.mem_singleton]; exact ((hT.treeParent_eq_iff hzo).2 hp).symm
    have hdeg_le : T.degree z ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hnbr_sub).trans (by simp)
    have hz2 := hdeg2 z; omega
  obtain ⟨posSeq, hpos0, hpos_mem, hpos_dist, hpos_adj, hpos_uniq⟩ :=
    exists_sector_ray_of_no_branch hT hB hoa (hbranch_inf hoa)
  obtain ⟨negSeq, hneg0, hneg_mem, hneg_dist, hneg_adj, hneg_uniq⟩ :=
    exists_sector_ray_of_no_branch hT hB hob (hbranch_inf hob)
  let f : ℤ → V := fun i ↦
    if i = 0 then o else if 0 < i then posSeq (i.toNat - 1) else negSeq ((-i).toNat - 1)
  have hf0 : f 0 = o := by simp [f]
  have hf_pos : ∀ n : ℕ, f ((n : ℤ) + 1) = posSeq n := fun n ↦ by
    dsimp only [f]; split_ifs <;> first | omega | congr 1
  have hf_neg : ∀ n : ℕ, f (-((n : ℤ) + 1)) = negSeq n := fun n ↦ by
    dsimp only [f]; split_ifs <;> first | omega | congr 1
  have hf_mem_pos : ∀ i : ℤ, 0 < i → f i ∈ A := fun i hi ↦ by
    dsimp only [f]; split_ifs <;> first | omega | exact hpos_mem _
  have hf_mem_neg : ∀ i : ℤ, i < 0 → f i ∈ B := fun i hi ↦ by
    dsimp only [f]; split_ifs <;> first | omega | exact hneg_mem _
  have hf_dist : ∀ i : ℤ, T.dist o (f i) = i.natAbs := fun i ↦ by
    dsimp only [f]; split_ifs
    · subst_vars; simp [SimpleGraph.dist_self]
    · rw [hpos_dist]; omega
    · rw [hneg_dist]; omega
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hd : i.natAbs = j.natAbs := by rw [← hf_dist i, hij, hf_dist j]
    rcases lt_trichotomy i 0 with hi | rfl | hi <;> rcases lt_trichotomy j 0 with hj | rfl | hj
    all_goals first | omega |
      exact False.elim (Set.disjoint_left.1 hdisj (hf_mem_pos j hj) (hij ▸ hf_mem_neg i hi)) |
      exact False.elim (Set.disjoint_left.1 hdisj (hf_mem_pos i hi) (hij ▸ hf_mem_neg j hj))
  have hf_surj : Function.Surjective f := fun v ↦ by
    by_cases hvo : v = o
    · exact ⟨0, hvo ▸ hf0⟩
    · have hpos_d : 0 < T.dist o v := hT.connected.pos_dist_of_ne (Ne.symm hvo)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.dist o v ≠ 0)
      rcases (hAB_compl ▸ hvo : v ∈ A ∪ B) with hvA | hvB
      · exact ⟨(n : ℤ) + 1, (hf_pos n).trans (hpos_uniq v hvA n hn).symm⟩
      · exact ⟨-((n : ℤ) + 1), (hf_neg n).trans (hneg_uniq v hvB n hn).symm⟩
  have hf_step : ∀ i : ℤ, T.Adj (f i) (f (i + 1)) := by
    intro i
    rcases lt_trichotomy i (-1) with hi_lt | rfl | hi_gt
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i - 2 by omega)
      rw [show i = -(((m + 1 : ℕ) : ℤ) + 1) from by omega,
        show -(((m + 1 : ℕ) : ℤ) + 1) + 1 = -((m : ℤ) + 1) from by omega,
        hf_neg (m + 1), hf_neg m]
      exact (hneg_adj m).symm
    · rw [show (-1 : ℤ) + 1 = 0 by norm_num, hf0,
        show (-1 : ℤ) = -((0 : ℕ) + 1 : ℤ) by norm_num, hf_neg 0, hneg0]
      exact hob.symm
    · by_cases hi0 : i = 0
      · subst hi0; rw [hf0, zero_add, show (1 : ℤ) = (0 : ℕ) + 1 by norm_num, hf_pos 0, hpos0]
        exact hoa
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
        rw [show i = (m : ℤ) + 1 from by omega,
          show ((m : ℤ) + 1) + 1 = ((m + 1 : ℕ) : ℤ) + 1 from by omega,
          hf_pos m, hf_pos (m + 1)]
        exact hpos_adj m
  have hf_adj : ∀ i j : ℤ, T.Adj (f i) (f j) ↔ (hasse ℤ).Adj i j := by
    intro i j
    constructor
    · intro hadj
      have hne_pair : f (i + 1) ≠ f (i - 1) := hf_inj.ne (by omega)
      have hpair : ({f (i + 1), f (i - 1)} : Finset V) = T.neighborFinset (f i) := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hf_step i
          · have h := hf_step (i - 1); rw [sub_add_cancel] at h; exact h.symm
        · rw [card_neighborFinset_eq_degree, hdeg2 (f i), Finset.card_pair hne_pair]
      have hmem : f j ∈ T.neighborFinset (f i) := (T.mem_neighborFinset _ _).2 hadj
      rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [adj_hasse_int_iff]
      exact hmem.elim (fun h1 ↦ Or.inl (hf_inj h1).symm)
        (fun h2 ↦ Or.inr (by have := hf_inj h2; omega))
    · intro hadj; rw [adj_hasse_int_iff] at hadj
      exact hadj.elim (fun h ↦ h ▸ hf_step i) (fun h ↦ (h ▸ hf_step j).symm)
  let φ : hasse ℤ ≃g T :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, map_rel_iff' := fun {i j} ↦ hf_adj i j }
  rw [isDoubleRay_iff]; exact ⟨φ.symm⟩

private lemma attach_ray_to_last_branchVertex {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hB_fin : T.branchVertexSet.Finite) {b₀ : V} (hb₀ : b₀ ∈ T.branchVertexSet)
    (q : T.Ray) :
    ∃ r : T.Ray,
      r.toEnd = q.toEnd ∧ r.1 0 ∈ T.branchVertexSet ∧ ∀ j ≥ 1, T.degree (r.1 j) = 2 := by
  classical
  have hex_child : ∃ k : ℕ, hT.IsChild b₀ (q.1 k) (q.1 (k + 1)) := by
    by_contra hno; push Not at hno
    have hdown : ∀ n : ℕ, T.dist b₀ (q.1 n) + n = T.dist b₀ (q.1 0) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hc := ((hT.adj_iff_isChild_or_isChild (o := b₀)).1 (q.adj n)).resolve_left (hno n)
        have hlen := hc.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at hlen; omega
    have := hdown (T.dist b₀ (q.1 0) + 1); omega
  obtain ⟨kStar, hkStar⟩ := hex_child
  have hup : ∀ d : ℕ, hT.IsChild b₀ (q.1 (kStar + d)) (q.1 (kStar + d + 1)) := fun d ↦ by
    induction d with
    | zero => simpa using hkStar
    | succ d ih =>
      rcases (hT.adj_iff_isChild_or_isChild (o := b₀)).1 (q.adj (kStar + d + 1)) with h1 | h2
      · simpa [add_assoc] using h1
      · exfalso; have := q.injective (h2.unique_parent ih); omega
  let p := hT.uniquePath b₀ (q.1 kStar)
  let L : ℕ := p.length
  have hL : L = T.dist b₀ (q.1 kStar) := hT.uniquePath_length_eq_dist b₀ (q.1 kStar)
  let q' : ℕ → V := fun n ↦ if n ≤ L then p.getVert n else q.1 (kStar + (n - L))
  have hq'_tail : ∀ d : ℕ, q' (L + d) = q.1 (kStar + d) := fun d ↦ by
    cases d with
    | zero => simp only [q', add_zero, le_rfl, ↓reduceIte, L]; exact Walk.getVert_length p
    | succ d =>
      have hgt : ¬ (L + (d + 1) ≤ L) := by omega
      simp only [q', hgt, ↓reduceIte]; rw [Nat.add_sub_cancel_left]
  have htail_dist : ∀ d : ℕ, T.dist b₀ (q' (L + d)) = L + d := fun d ↦ by
    rw [hq'_tail d]
    induction d with
    | zero => simpa using hL.symm
    | succ d ih =>
      have hlen := (hup d).vertexLength_eq
      rw [vertexLength_def, vertexLength_def] at hlen
      rw [show kStar + (d + 1) = kStar + d + 1 by omega, hlen, ih]; omega
  have hq'_dist : ∀ n : ℕ, T.dist b₀ (q' n) = n := fun n ↦ by
    by_cases hn : n ≤ L
    · simp only [q', hn, ↓reduceIte]
      have hd := dist_getVert_eq_sub_of_length hT.connected p hL (Nat.zero_le n) hn
      simpa [Walk.getVert_zero] using hd
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
      exact htail_dist d
  have hq'_inj : Function.Injective q' := fun m n hmn ↦ by
    have h1 := hq'_dist m; rw [hmn, hq'_dist n] at h1; exact h1.symm
  have hq'_adj : ∀ n : ℕ, T.Adj (q' n) (q' (n + 1)) := fun n ↦ by
    by_cases hn : n + 1 ≤ L
    · have hn0 : n ≤ L := by omega
      simp only [q', hn0, hn, ↓reduceIte]; exact p.adj_getVert_succ hn
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show L ≤ n by omega)
      rw [hd, hq'_tail d, add_assoc, hq'_tail (d + 1)]
      simpa [add_assoc] using q.adj (kStar + d)
  let q'Ray : T.Ray := ⟨q', hq'_inj, hq'_adj⟩
  have hmk_eq : ∀ {x y : V} (hxy : x = y) {K : Set V} (hx : x ∉ K) (hy : y ∉ K),
      T.componentComplMk hx = T.componentComplMk hy := by
    rintro x y rfl _ _ _; rfl
  have hq'_end : q'Ray.toEnd = q.toEnd := by
    rw [Ray.toEnd_eq_iff]; intro K hK
    obtain ⟨N₁, hN₁⟩ := q'Ray.eventually_mem_endComponent hK
    obtain ⟨N₂, hN₂⟩ := q.eventually_mem_endComponent hK
    let m : ℕ := max N₁ (L + N₂)
    have hm_ge : L + N₂ ≤ m := le_max_right _ _
    obtain ⟨_, hc1⟩ := hN₁ m (le_max_left _ _)
    obtain ⟨_, hc2⟩ := hN₂ (kStar + (m - L)) (by omega)
    have hm_eq : q'Ray.1 m = q.1 (kStar + (m - L)) := by
      change q' m = _; conv_lhs => rw [show m = L + (m - L) by omega, hq'_tail (m - L)]
    exact hc1.symm.trans ((hmk_eq hm_eq _ _).trans hc2)
  obtain ⟨N_B, hN_B⟩ := q'Ray.eventually_notMem_of_finite hB_fin
  have hq'0 : q'Ray.1 0 = b₀ := by
    change (if 0 ≤ L then p.getVert 0 else q.1 (kStar + (0 - L))) = b₀
    simp [Walk.getVert_zero]
  have hN_B_pos : 0 < N_B := by
    by_contra h0; exact hN_B 0 (not_lt.1 h0) (hq'0 ▸ hb₀)
  let S_B : Finset ℕ := (Finset.range N_B).filter fun n ↦ q'Ray.1 n ∈ T.branchVertexSet
  have hS_B_ne : S_B.Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hN_B_pos, hq'0 ▸ hb₀⟩⟩
  let nLast : ℕ := S_B.max' hS_B_ne
  let r : T.Ray :=
    ⟨fun n ↦ q'Ray.1 (nLast + n), q'Ray.injective.comp (add_right_injective nLast),
      fun n ↦ by simpa [add_assoc] using q'Ray.adj (nLast + n)⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ hq'_end
    rw [Ray.toEnd_eq_iff]; intro K hK
    obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hK
    obtain ⟨N₂, hN₂⟩ := q'Ray.eventually_mem_endComponent hK
    let m : ℕ := max N₁ N₂
    obtain ⟨_, hc1⟩ := hN₁ m (le_max_left _ _)
    obtain ⟨_, hc2⟩ := hN₂ (nLast + m) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
    exact hc1.symm.trans ((hmk_eq rfl _ _).trans hc2)
  · simpa [r] using (Finset.mem_filter.1 (S_B.max'_mem hS_B_ne)).2
  · intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    refine degree_eq_two_of_isRay_not_branchVertex r.2 fun hbr ↦ ?_
    by_cases hlt : nLast + (m + 1) < N_B
    · have hle :=
        S_B.le_max' (nLast + (m + 1)) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hbr⟩)
      change nLast + (m + 1) ≤ nLast at hle; omega
    · exact hN_B (nLast + (m + 1)) (not_lt.1 hlt) hbr

private lemma eq_of_degreeTwoRay_start_eq {T : SimpleGraph V} [T.LocallyFinite]
    {r₁ r₂ : T.Ray} (hdeg₁ : ∀ j ≥ 1, T.degree (r₁.1 j) = 2)
    (h0 : r₁.1 0 = r₂.1 0) (h1 : r₁.1 1 = r₂.1 1) : r₁ = r₂ := by
  classical
  have hall : ∀ j : ℕ, r₁.1 j = r₂.1 j := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · exact h0
      · rcases j with _ | j
        · exact h1
        · have hj0 := ih j (by omega); have hj1 := ih (j + 1) (by omega)
          have hnbr := neighborFinset_ray_succ_eq_pair r₁.2 j (hdeg₁ (j + 1) (by omega))
          have hadj : r₂.1 (j + 2) ∈ T.neighborFinset (r₁.1 (j + 1)) := by
            rw [mem_neighborFinset, hj1]; exact r₂.adj (j + 1)
          rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hadj
          rcases hadj with h_back | h_fwd
          · exfalso; have := r₂.injective (h_back.trans hj0); omega
          · exact h_fwd.symm
  exact Subtype.ext (funext hall)

private lemma add_edgeWeightFun_lt_edgeWeightedDegree_of_branchVertex {T : SimpleGraph V}
    [T.LocallyFinite] {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w) {u v₁ v₂ : V}
    (hu : T.IsBranchVertex u) (hv₁ : T.Adj u v₁) (hv₂ : T.Adj u v₂) (hne : v₁ ≠ v₂) :
    T.edgeWeightFun w u v₁ + T.edgeWeightFun w u v₂ < T.edgeWeightedDegree w u := by
  classical
  have h3 : 3 ≤ (T.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]; exact (T.isBranchVertex_iff_three_le_degree).1 hu
  have hsdiff : ((T.neighborFinset u) \ {v₁, v₂}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
    have h2 : ({v₁, v₂} : Finset V).card = 2 := Finset.card_pair hne
    omega
  obtain ⟨y, hy⟩ := hsdiff
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have hsub : insert y ({v₁, v₂} : Finset V) ⊆ T.neighborFinset u := fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_neighborFinset]
    rcases ha with rfl | rfl | rfl
    exacts [hy.1, hv₁, hv₂]
  have hsum_le : T.edgeWeightFun w u y + (T.edgeWeightFun w u v₁ + T.edgeWeightFun w u v₂) ≤
      T.edgeWeightedDegree w u := by
    rw [edgeWeightedDegree_def, ← Finset.sum_pair hne,
      ← Finset.sum_insert (by simp [hy.2.1, hy.2.2])]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ T.edgeWeightFun_nonneg hw u _
  linarith [T.edgeWeightFun_pos hw hy.1]

private lemma not_two_ties_at_branchVertex {T : SimpleGraph V} [T.LocallyFinite]
    {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w) {u v₁ v₂ : V}
    (hu : T.IsBranchVertex u) (hv₁ : T.Adj u v₁) (hv₂ : T.Adj u v₂) (hne : v₁ ≠ v₂)
    (htie₁ : T.edgeWeightedDegree w u = 2 * T.edgeWeightFun w u v₁)
    (htie₂ : T.edgeWeightedDegree w u = 2 * T.edgeWeightFun w u v₂) : False := by
  linarith [add_edgeWeightFun_lt_edgeWeightedDegree_of_branchVertex hw hu hv₁ hv₂ hne]

private lemma lt_weightedDegree_of_tie_adj_ne {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w)
    (hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau w e = 0)
    {u v_tie z : V} (hu_br : T.IsBranchVertex u) (htie_adj : T.Adj u v_tie)
    (hz_adj : T.Adj u z) (hne : z ≠ v_tie) (hnp : IsNonPendantEdge T ⟨s(u, z), hz_adj⟩)
    (htie : T.edgeWeightedDegree w u = 2 * T.edgeWeightFun w u v_tie) :
    T.edgeWeightedDegree w z < T.edgeWeightedDegree w u := by
  have hlt := add_edgeWeightFun_lt_edgeWeightedDegree_of_branchVertex hw hu_br htie_adj hz_adj
    hne.symm
  have hwuz_lt : T.edgeWeightFun w u z < T.edgeWeightedDegree w u / 2 := by linarith
  have hdu := T.edgeWeightedDegree_pos_of_adj hw hz_adj
  have hdz := T.edgeWeightedDegree_pos_of_adj hw hz_adj.symm
  have htle := T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic hz_adj
  have hzero' : T.edgeWeightedLinLuYau w ⟨s(u, z), hz_adj⟩ = 0 := hzero ⟨s(u, z), hz_adj⟩ hnp
  have huz_eq := harmonic_edge_eq_of_zero_curvature hw htle
    (by simpa [T.edgeWeightedLinLuYau_mk w hz_adj] using hzero')
  rw [huz_eq, div_lt_div_iff₀ (add_pos hdu hdz) two_pos] at hwuz_lt
  nlinarith

private lemma path_getVert_inj {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
    (heq : p.getVert a = p.getVert b) : a = b := by
  rw [p.getVert_eq_support_getElem ha, p.getVert_eq_support_getElem hb] at heq
  have hinj : Function.Injective fun k : Fin p.support.length ↦ p.support[k] :=
    List.nodup_iff_injective_getElem.1 hp.support_nodup
  have hfin := hinj (a₁ := ⟨a, by rw [Walk.length_support]; omega⟩)
    (a₂ := ⟨b, by rw [Walk.length_support]; omega⟩) heq
  simpa using congrArg Fin.val hfin

private lemma path_getVert_one_ne_ray_one {T : SimpleGraph V} [T.LocallyFinite]
    {r₁ r₂ : T.Ray} (hdeg₁ : ∀ j ≥ 1, T.degree (r₁.1 j) = 2)
    (hbr₂ : T.IsBranchVertex (r₂.1 0))
    {p : T.Walk (r₁.1 0) (r₂.1 0)} (hp : p.IsPath) (hp_len : 1 ≤ p.length) :
    p.getVert 1 ≠ r₁.1 1 := by
  classical
  intro h1
  have hmatch : ∀ j ≤ p.length, p.getVert j = r₁.1 j := fun j hj ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · simp [Walk.getVert_zero]
      · rcases j with _ | j
        · exact h1
        · have hj0 := ih j (by omega) (by omega); have hj1 := ih (j + 1) (by omega) (by omega)
          have hnbr := neighborFinset_ray_succ_eq_pair r₁.2 j (hdeg₁ (j + 1) (by omega))
          have hmem : p.getVert (j + 2) ∈ T.neighborFinset (r₁.1 (j + 1)) := by
            rw [mem_neighborFinset, ← hj1]; exact p.adj_getVert_succ (by omega)
          rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hback | hfwd
          · exfalso; have := path_getVert_inj hp (by omega) (by omega) (hback.trans hj0.symm)
            omega
          · exact hfwd
  have hend := hmatch p.length le_rfl
  rw [Walk.getVert_length] at hend
  have hdeg_r1 := hdeg₁ p.length hp_len
  have h3 := (T.isBranchVertex_iff_three_le_degree).1 hbr₂
  rw [hend] at h3; omega

private lemma isOneEnded_of_nonempty_branchVertexSet_boundedNormFixedPoint {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (hB_fin : T.branchVertexSet.Finite)
    (hB_ne : T.branchVertexSet.Nonempty) {w : T.edgeSet → ℝ}
    (hw : IsBoundedNormFixedPoint T w) : T.IsOneEnded := by
  classical
  have hne_E : Nonempty T.edgeSet := nonempty_edgeSet_of_infinite hT.connected
  have hprop := hw.fixedPoint.admissible_and_zero_on_nonPendant hT.isAcyclic
  have hw_pos : T.IsPosEdgeSetWeight w := hprop.1.pos
  have hw_inf : 0 < sInf (Set.range w) := by
    rw [hw.normalized.sInf_eq_one hne_E]; exact zero_lt_one
  have hw_sup : BddAbove (Set.range w) := hw.bddAbove
  have hw_zero := hprop.2.2
  rcases hT.connected.exists_infinite_neighborSet_or_exists_isRay with ⟨v, hv⟩ | ⟨q₀, hq₀⟩
  · exact False.elim (hv (Set.toFinite _))
  · rw [isOneEnded_iff_nonempty_and_subsingleton]
    refine ⟨⟨Ray.toEnd ⟨q₀, hq₀⟩⟩, ⟨fun ω₁ ω₂ ↦ ?_⟩⟩
    by_contra hne_end
    obtain ⟨b₀, hb₀⟩ := hB_ne
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : T.Ray, q₁.toEnd = ω₁ := by
      induction ω₁ using GraphEnd.ind with | h q => exact ⟨q, rfl⟩
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : T.Ray, q₂.toEnd = ω₂ := by
      induction ω₂ using GraphEnd.ind with | h q => exact ⟨q, rfl⟩
    obtain ⟨r₁, hr₁_end, hr₁_br, hr₁_deg⟩ := attach_ray_to_last_branchVertex hT hB_fin hb₀ q₁
    obtain ⟨r₂, hr₂_end, hr₂_br, hr₂_deg⟩ := attach_ray_to_last_branchVertex hT hB_fin hb₀ q₂
    have hr_ne_end : r₁.toEnd ≠ r₂.toEnd := by rwa [hr₁_end, hr₂_end, hq₁, hq₂]
    have htie₁ := isTie_first_edge_of_isBranchVertex_degreeTwoRay hT hw_pos hw_inf hw_sup hw_zero
      r₁.2 hr₁_deg hr₁_br
    have htie₂ := isTie_first_edge_of_isBranchVertex_degreeTwoRay hT hw_pos hw_inf hw_sup hw_zero
      r₂.2 hr₂_deg hr₂_br
    have hne0 : r₁.1 0 ≠ r₂.1 0 := by
      intro heq0
      by_cases heq1 : r₁.1 1 = r₂.1 1
      · exact hr_ne_end (congrArg Ray.toEnd (eq_of_degreeTwoRay_start_eq hr₁_deg heq0 heq1))
      · have hadj2 : T.Adj (r₁.1 0) (r₂.1 1) := heq0 ▸ r₂.adj 0
        have htie2' : T.edgeWeightedDegree w (r₁.1 0) =
            2 * T.edgeWeightFun w (r₁.1 0) (r₂.1 1) := heq0 ▸ htie₂.1
        exact not_two_ties_at_branchVertex hw_pos hr₁_br (r₁.adj 0) hadj2 heq1 htie₁.1 htie2'
    let p := hT.uniquePath (r₁.1 0) (r₂.1 0)
    have hp : p.IsPath := hT.uniquePath_isPath (r₁.1 0) (r₂.1 0)
    have hp_len : 1 ≤ p.length := by
      by_contra h0; exact hne0 (Walk.eq_of_length_eq_zero (by omega : p.length = 0))
    let u : ℕ → V := fun i ↦ p.getVert i
    let s : ℕ → ℝ := fun i ↦ T.edgeWeightedDegree w (u i)
    have hu_adj : ∀ i : ℕ, i < p.length → T.Adj (u i) (u (i + 1)) := fun i hi ↦
      p.adj_getVert_succ hi
    have hu_not_leaf : ∀ i ≤ p.length, ¬ T.IsLeaf (u i) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa [u, Walk.getVert_zero] using (hr₁_br : T.IsBranchVertex _).not_isLeaf
      · by_cases hip : i = p.length
        · subst hip
          simpa [u, Walk.getVert_length] using (hr₂_br : T.IsBranchVertex _).not_isLeaf
        · have hadj_prev : T.Adj (u i) (u (i - 1)) := by
            have h := p.adj_getVert_succ (by omega : i - 1 < p.length)
            rw [show i - 1 + 1 = i by omega] at h; exact h.symm
          have hadj_next : T.Adj (u i) (u (i + 1)) := p.adj_getVert_succ (by omega)
          have hne_pn : u (i - 1) ≠ u (i + 1) := fun heq ↦ by
            have := path_getVert_inj hp (by omega) (by omega) heq; omega
          exact IsNonLeaf.not_isLeaf ⟨u (i - 1), hadj_prev, u (i + 1), hadj_next, hne_pn⟩
    have hnp_edge : ∀ i : ℕ, (hi : i < p.length) →
        IsNonPendantEdge T ⟨s(u i, u (i + 1)), hu_adj i hi⟩ := fun i hi ↦
      (isNonPendantEdge_mk_iff T (hu_adj i hi)).2 ⟨hu_not_leaf i hi.le, hu_not_leaf (i + 1) hi⟩
    have hu1_ne : u 1 ≠ r₁.1 1 := path_getVert_one_ne_ray_one hr₁_deg hr₂_br hp hp_len
    have hs1_lt_s0 : s 1 < s 0 := by
      have hu0 : u 0 = r₁.1 0 := Walk.getVert_zero p
      exact lt_weightedDegree_of_tie_adj_ne hT hw_pos hw_zero (hu0 ▸ hr₁_br)
        (hu0 ▸ r₁.adj 0) (hu_adj 0 hp_len) hu1_ne (hnp_edge 0 hp_len) (hu0 ▸ htie₁.1)
    have hs_end_lt : s (p.length - 1) < s p.length := by
      have hprev_eq : p.reverse.getVert 1 = u (p.length - 1) := Walk.getVert_reverse p 1
      have hne_prev : u (p.length - 1) ≠ r₂.1 1 := by
        rw [← hprev_eq]
        exact path_getVert_one_ne_ray_one hr₂_deg hr₁_br hp.reverse (by simpa using hp_len)
      have huk : u p.length = r₂.1 0 := Walk.getVert_length p
      have hadj_k : T.Adj (u p.length) (u (p.length - 1)) := by
        have h := hu_adj (p.length - 1) (by omega)
        rw [show p.length - 1 + 1 = p.length by omega] at h; exact h.symm
      have hnp_k := (isNonPendantEdge_mk_iff T hadj_k).2
        ⟨hu_not_leaf p.length le_rfl, hu_not_leaf (p.length - 1) (by omega)⟩
      exact lt_weightedDegree_of_tie_adj_ne hT hw_pos hw_zero (by rw [huk]; exact hr₂_br)
        (by rw [huk]; exact r₂.adj 0) hadj_k hne_prev hnp_k (by rw [huk]; exact htie₂.1)
    by_cases hp1 : p.length = 1
    · rw [hp1] at hs_end_lt; simp only [Nat.sub_self] at hs_end_lt; linarith
    · have hp2 : 2 ≤ p.length := by omega
      let T_gt : Finset ℕ := (Finset.Icc 1 (p.length - 1)).filter fun r ↦ s r < s (r + 1)
      have hT_gt_ne : T_gt.Nonempty := ⟨p.length - 1, Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, by rwa [show p.length - 1 + 1 = p.length by omega]⟩⟩
      let j : ℕ := T_gt.min' hT_gt_ne
      have hj_mem := Finset.mem_filter.1 (T_gt.min'_mem hT_gt_ne)
      have hj_icc := Finset.mem_Icc.1 hj_mem.1
      have hj_gt : s j < s (j + 1) := hj_mem.2
      have hj_le_prev : s j ≤ s (j - 1) := by
        by_cases hj1 : j = 1
        · rw [hj1, Nat.sub_self]; exact hs1_lt_s0.le
        · by_contra hnot; push Not at hnot
          have hmem : j - 1 ∈ T_gt := Finset.mem_filter.2
            ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by rwa [show j - 1 + 1 = j by omega]⟩
          have hle := T_gt.min'_le (j - 1) hmem; change j ≤ j - 1 at hle; omega
      have hadj_prev : T.Adj (u j) (u (j - 1)) := by
        have h := hu_adj (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at h; exact h.symm
      have hadj_next : T.Adj (u j) (u (j + 1)) := hu_adj j (by omega)
      have hne_pn : u (j - 1) ≠ u (j + 1) := fun heq ↦ by
        have := path_getVert_inj hp (by omega) (by omega) heq; omega
      have hnp_prev := (isNonPendantEdge_mk_iff T hadj_prev).2
        ⟨hu_not_leaf j (by omega), hu_not_leaf (j - 1) (by omega)⟩
      have hnp_next := hnp_edge j (by omega)
      rcases lt_or_eq_of_le hj_le_prev with hlt_prev | heq_prev
      · exact not_two_strict_outgoing hT.isAcyclic hw_pos hw_zero hadj_prev hadj_next hne_pn
          hnp_prev hnp_next hlt_prev hj_gt
      · exact not_strict_outgoing_and_tie hT.isAcyclic hw_pos hw_zero hadj_next hadj_prev hne_pn
          hnp_next hnp_prev hj_gt heq_prev

private lemma isDoubleRay_or_isTreeWithAttachedRay_of_llyDistortion_lt_top {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    IsDoubleRay T ∨ IsTreeWithAttachedRay T := by
  obtain ⟨w, hw⟩ := (llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint hT).1 hfin
  obtain ⟨hB_fin, _⟩ := finite_branchVertexSet_and_ncard_le_of_llyDistortion_lt_top hT hfin
  rcases Set.eq_empty_or_nonempty T.branchVertexSet with hB_empty | hB_ne
  · by_cases hleaf : ∃ v₀ : V, T.degree v₀ = 1
    · obtain ⟨v₀, hv₀⟩ := hleaf
      exact Or.inr (isTreeWithAttachedRay_of_no_branch_exists_leaf hT hB_empty hv₀)
    · push Not at hleaf
      exact Or.inl (isDoubleRay_of_no_branch_no_leaf hT hB_empty hleaf)
  · exact Or.inr ((isTreeWithAttachedRay_iff_isOneEnded_and_finite_branchVertexSet hT).2
      ⟨isOneEnded_of_nonempty_branchVertexSet_boundedNormFixedPoint hT hB_fin hB_ne hw, hB_fin⟩)

end ClassificationForward

/-! ### 4. Full Theorem 1.7: Infinite-Tree Classification -/

section InfiniteTreeClassification

variable {V : Type*}

/-- A locally finite infinite tree `T` has finite Lin–Lu–Yau curvature-distortion number
`DN_LLY(T) < ∞` if and only if exclusively either `T` is a double ray or `T` is obtained from a
finite tree by attaching a degree-two ray. -/
theorem llyDistortion_lt_top_iff_xor_doubleRay_attachedRay {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) :
    llyDistortion T < ⊤ ↔ Xor (IsDoubleRay T) (IsTreeWithAttachedRay T) := by
  constructor
  · intro hfin
    rcases isDoubleRay_or_isTreeWithAttachedRay_of_llyDistortion_lt_top hT hfin with hdr | hatt
    · exact Or.inl ⟨hdr, fun hatt ↦ not_isDoubleRay_and_isTreeWithAttachedRay ⟨hdr, hatt⟩⟩
    · exact Or.inr ⟨hatt, fun hdr ↦ not_isDoubleRay_and_isTreeWithAttachedRay ⟨hdr, hatt⟩⟩
  · intro hxor
    rcases hxor with ⟨hdr, _⟩ | ⟨hatt, _⟩
    · exact llyDistortion_lt_top_of_isDoubleRay hdr
    · exact llyDistortion_lt_top_of_isTreeWithAttachedRay hT hatt

/-- Complete classification of finite-distortion locally finite infinite trees by double rays,
attached-ray trees, one-endedness with finitely many branch vertices, the branch-vertex bound
`|B(T)| ≤ ⌈DN_LLY(T)⌉`, and end-space cardinality. -/
theorem infinite_tree_classification {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) :
    (llyDistortion T < ⊤ ↔ Xor (IsDoubleRay T) (IsTreeWithAttachedRay T)) ∧
    (IsTreeWithAttachedRay T ↔ T.IsOneEnded ∧ T.branchVertexSet.Finite) ∧
    (llyDistortion T < ⊤ →
      T.branchVertexSet.Finite ∧
      T.branchVertexSet.ncard ≤ Nat.ceil (llyDistortion T).toReal ∧
      Finite T.GraphEnd ∧
      1 ≤ Nat.card T.GraphEnd ∧
      Nat.card T.GraphEnd ≤ 2 ∧
      (Nat.card T.GraphEnd = 2 ↔ IsDoubleRay T) ∧
      (Nat.card T.GraphEnd = 1 ↔ IsTreeWithAttachedRay T)) := by
  refine ⟨llyDistortion_lt_top_iff_xor_doubleRay_attachedRay hT,
    isTreeWithAttachedRay_iff_isOneEnded_and_finite_branchVertexSet hT, fun hfin ↦ ?_⟩
  obtain ⟨hB_fin, hB_le⟩ := finite_branchVertexSet_and_ncard_le_of_llyDistortion_lt_top hT hfin
  have hxor := (llyDistortion_lt_top_iff_xor_doubleRay_attachedRay hT).1 hfin
  have hEnd : Finite T.GraphEnd ∧ 1 ≤ Nat.card T.GraphEnd ∧ Nat.card T.GraphEnd ≤ 2 ∧
      (Nat.card T.GraphEnd = 2 ↔ IsDoubleRay T) ∧
      (Nat.card T.GraphEnd = 1 ↔ IsTreeWithAttachedRay T) := by
    rcases hxor with ⟨hdr, hn⟩ | ⟨hatt, hn⟩
    · obtain ⟨e⟩ := hdr.nonempty_graphEnd_equiv_bool
      have hc := hdr.card_graphEnd
      refine ⟨Finite.of_equiv Bool e.symm, by omega, by omega,
        ⟨fun _ ↦ hdr, fun _ ↦ hc⟩, ⟨fun h ↦ by omega, fun h ↦ absurd h hn⟩⟩
    · obtain ⟨u⟩ := hatt.isOneEnded
      have : Unique T.GraphEnd := u
      have hc : Nat.card T.GraphEnd = 1 := Nat.card_unique
      refine ⟨@Finite.of_subsingleton _ u.instSubsingleton, by omega, by omega,
        ⟨fun h ↦ by omega, fun h ↦ absurd h hn⟩, ⟨fun _ ↦ hatt, fun _ ↦ hc⟩⟩
  exact ⟨hB_fin, hB_le, hEnd⟩

end InfiniteTreeClassification

/-! ### 5. Full Theorem 1.6: Canonical Weight, Uniqueness, and Exhaustion -/

section InfiniteFixedPointAndExhaustion

variable {V : Type*}

/-- Every locally finite tree `T` with `DN_LLY(T) < ∞` admits a unique bounded normalized fixed
point of `distortionMap T`. -/
theorem existsUnique_boundedNormFixedPoint_of_llyDistortion_lt_top {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    ∃! wStar : T.edgeSet → ℝ, IsBoundedNormFixedPoint T wStar := by
  by_cases hInf : Infinite V
  · exact existsUnique_boundedNormFixedPoint_of_class hT
      (isDoubleRay_or_isTreeWithAttachedRay_of_llyDistortion_lt_top hT hfin)
  · have : Finite V := not_infinite_iff_finite.1 hInf
    obtain ⟨w₀, hw₀_fp, hw₀_uniq⟩ := existsUnique_distortionFixedPoint hT
    have heq : w₀ = canonicalTreeWeight T hT :=
      eq_canonicalTreeWeight_of_isDistortionFixedPoint hT hw₀_fp
    have hw₀_bnfp : IsBoundedNormFixedPoint T w₀ :=
      (isBoundedNormFixedPoint_iff T w₀).2
        ⟨hw₀_fp, (Set.finite_range w₀).bddAbove, heq ▸ isNormalizedWeight_canonicalTreeWeight hT⟩
    exact ⟨w₀, hw₀_bnfp, fun y hy ↦ hw₀_uniq y hy.fixedPoint⟩

/-- The **canonical weight** `w_T^\star` of a locally finite tree `T` with `DN_LLY(T) < ∞`:
the unique bounded normalized fixed point of `distortionMap T`. -/
noncomputable def canonicalInfTreeWeight (T : SimpleGraph V) [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) : T.edgeSet → ℝ :=
  (existsUnique_boundedNormFixedPoint_of_llyDistortion_lt_top hT hfin).choose

/-- `canonicalInfTreeWeight T hT hfin` is a bounded normalized fixed point of
`distortionMap T`. -/
theorem isBoundedNormFixedPoint_canonicalInfTreeWeight {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    IsBoundedNormFixedPoint T (canonicalInfTreeWeight T hT hfin) :=
  (existsUnique_boundedNormFixedPoint_of_llyDistortion_lt_top hT hfin).choose_spec.1

/-- Uniqueness of `canonicalInfTreeWeight`: any bounded normalized fixed point of
`distortionMap T` equals `canonicalInfTreeWeight T hT hfin`. -/
theorem eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) {x : T.edgeSet → ℝ}
    (hx : IsBoundedNormFixedPoint T x) :
    x = canonicalInfTreeWeight T hT hfin :=
  (existsUnique_boundedNormFixedPoint_of_llyDistortion_lt_top hT hfin).choose_spec.2 x hx

/-- Every coordinate of `canonicalInfTreeWeight` is at least `1`. -/
theorem one_le_canonicalInfTreeWeight {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) (e : T.edgeSet) :
    1 ≤ canonicalInfTreeWeight T hT hfin e :=
  (isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin).fixedPoint.one_le e

/-- `canonicalInfTreeWeight` is a positive edge-set weight. -/
theorem isPosEdgeSetWeight_canonicalInfTreeWeight {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    T.IsPosEdgeSetWeight (canonicalInfTreeWeight T hT hfin) :=
  (isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin).normalized.pos

/-- `canonicalInfTreeWeight` is admissible on `T`. -/
theorem isAdmissibleWeight_canonicalInfTreeWeight {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    IsAdmissibleWeight T (canonicalInfTreeWeight T hT hfin) :=
  (isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin).admissible hT.isAcyclic

/-- `canonicalInfTreeWeight` is normalized (`inf_e w_T^\star(e) = 1`). -/
theorem isNormalizedWeight_canonicalInfTreeWeight {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    IsNormalizedWeight T (canonicalInfTreeWeight T hT hfin) :=
  (isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin).normalized

/-- Every pendant edge of `T` has canonical weight `1`. -/
theorem canonicalInfTreeWeight_of_isPendantEdge {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) {e : T.edgeSet} (hp : IsPendantEdge T e) :
    canonicalInfTreeWeight T hT hfin e = 1 :=
  ((isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin).fixedPoint
    |>.admissible_and_zero_on_nonPendant hT.isAcyclic).2.1 e hp

/-- Every non-pendant edge of `T` has zero Lin–Lu–Yau curvature under
`canonicalInfTreeWeight T hT hfin`. -/
theorem edgeWeightedLinLuYau_canonicalInfTreeWeight_of_isNonPendantEdge {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) {e : T.edgeSet}
    (hnp : IsNonPendantEdge T e) :
    T.edgeWeightedLinLuYau (canonicalInfTreeWeight T hT hfin) e = 0 :=
  ((isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin).fixedPoint
    |>.admissible_and_zero_on_nonPendant hT.isAcyclic).2.2 e hnp

/-- For every locally finite tree `T` with at least one edge and `DN_LLY(T) < ∞`,
`DN_LLY(T) = ‖canonicalInfTreeWeight T hT hfin‖_∞`. -/
theorem llyDistortion_eq_weightSupNorm_canonicalInfTreeWeight_of_nonempty {T : SimpleGraph V}
    [T.LocallyFinite] [Nonempty T.edgeSet] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    llyDistortion T = ((weightSupNorm T (canonicalInfTreeWeight T hT hfin) : ℝ) : EReal) :=
  llyDistortion_eq_weightSupNorm_of_existsUnique hT
    (isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin)
    (fun _ hy ↦ eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint hT hfin hy)

/-- For every locally finite infinite tree `T` with `DN_LLY(T) < ∞`,
`DN_LLY(T) = sup_{e ∈ E(T)} canonicalInfTreeWeight T hT hfin e`. -/
theorem llyDistortion_eq_weightSupNorm_canonicalInfTreeWeight {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    llyDistortion T = ((weightSupNorm T (canonicalInfTreeWeight T hT hfin) : ℝ) : EReal) := by
  have : Nonempty T.edgeSet := nonempty_edgeSet_of_infinite hT.connected
  exact llyDistortion_eq_weightSupNorm_canonicalInfTreeWeight_of_nonempty hT hfin

/-- `canonicalInfTreeWeight T hT hfin` is an optimal edge weight on `T`. -/
theorem isOptimalWeight_canonicalInfTreeWeight {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) :
    IsOptimalWeight T (canonicalInfTreeWeight T hT hfin) := by
  by_cases hne : Nonempty T.edgeSet
  · exact isOptimalWeight_of_isBoundedNormFixedPoint_unique hT
      (isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin)
      (fun _ hy ↦ eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint hT hfin hy)
  · rw [isOptimalWeight_iff]
    refine ⟨isAdmissibleWeight_canonicalInfTreeWeight hT hfin, ?_⟩
    have hemp : IsEmpty T.edgeSet := not_nonempty_iff.1 hne
    rw [weightDistortion_of_isEmpty hemp, llyDistortion_of_isEmpty hemp]

/-- `canonicalInfTreeWeight T hT hfin` is coordinatewise minimal among bounded normalized
admissible weights on `T`. -/
theorem canonicalInfTreeWeight_le_of_normalized_admissible {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) {z : T.edgeSet → ℝ}
    (hzn : IsNormalizedWeight T z) (hza : IsAdmissibleWeight T z)
    (hz_bdd : BddAbove (Set.range z)) (e : T.edgeSet) :
    canonicalInfTreeWeight T hT hfin e ≤ z e := by
  have hz_feas : IsDistortionFeasible T z :=
    (isDistortionFeasible_iff_admissible hT.isAcyclic (fun f ↦ hzn.one_le f)).2 hza
  obtain ⟨xStar, _, _, hxStar_fp, hxStar_bdd, hxStar_le, hxStar_norm⟩ :=
    monotone_iteration_converges hz_feas hz_bdd
  have hxStar_bnfp : IsBoundedNormFixedPoint T xStar :=
    (isBoundedNormFixedPoint_iff T xStar).2 ⟨hxStar_fp, hxStar_bdd, hxStar_norm hzn⟩
  rw [← eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint hT hfin hxStar_bnfp]
  exact hxStar_le e

/-- `canonicalInfTreeWeight T hT hfin` is the unique normalized optimal edge weight on `T`. -/
theorem eq_canonicalInfTreeWeight_of_normalized_optimal {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hfin : llyDistortion T < ⊤) {z : T.edgeSet → ℝ}
    (hzn : IsNormalizedWeight T z) (hzo : IsOptimalWeight T z) :
    z = canonicalInfTreeWeight T hT hfin := by
  by_cases hInf : Infinite V
  · exact eq_of_isNormalizedWeight_isOptimalWeight_of_class hT
      (isDoubleRay_or_isTreeWithAttachedRay_of_llyDistortion_lt_top hT hfin)
      (isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin) hzn hzo
  · have : Finite V := not_infinite_iff_finite.1 hInf
    have h1 := eq_canonicalTreeWeight_of_normalized_optimal hT hzn hzo
    have h2 := eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint hT hfin
      ((isBoundedNormFixedPoint_iff T (canonicalTreeWeight T hT)).2
        ⟨isDistortionFixedPoint_canonicalTreeWeight hT, (Set.finite_range _).bddAbove,
          isNormalizedWeight_canonicalTreeWeight hT⟩)
    exact h1.trans h2

/-- An edge weight `z` on a locally finite tree `T` with `DN_LLY(T) < ∞` is optimal if and only
if `z` is a positive scalar multiple of `canonicalInfTreeWeight T hT hfin`. -/
theorem isOptimalWeight_iff_exists_pos_smul_canonicalInfTreeWeight {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) (z : T.edgeSet → ℝ) :
    IsOptimalWeight T z ↔ ∃ c : ℝ, 0 < c ∧ z = c • canonicalInfTreeWeight T hT hfin := by
  by_cases hInf : Infinite V
  · exact isOptimalWeight_iff_exists_pos_smul_of_class hT
      (isDoubleRay_or_isTreeWithAttachedRay_of_llyDistortion_lt_top hT hfin)
      (isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin) z
  · have : Finite V := not_infinite_iff_finite.1 hInf
    have h2 := eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint hT hfin
      ((isBoundedNormFixedPoint_iff T (canonicalTreeWeight T hT)).2
        ⟨isDistortionFixedPoint_canonicalTreeWeight hT, (Set.finite_range _).bddAbove,
          isNormalizedWeight_canonicalTreeWeight hT⟩)
    rw [← h2]; exact isOptimalWeight_iff_exists_pos_smul_canonicalTreeWeight hT z

/-- For every finite-subtree exhaustion `U` of a locally finite infinite tree `T` with
`DN_LLY(T) < ∞`, the finite-subtree canonical weights `w_{T_n}^\star` converge pointwise on
`E(T)` to `canonicalInfTreeWeight T hT hfin`. -/
theorem tendsto_canonicalInfTreeWeight_exhaustion {T : SimpleGraph V} [T.LocallyFinite]
    [Infinite V] (hT : T.IsTree) (hfin : llyDistortion T < ⊤) {U : ℕ → Set V}
    (hU : IsTreeExhaustion T U) (e : T.edgeSet) :
    Tendsto (fun n ↦
      @dite ℝ (∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e)
        (Classical.propDecidable _)
        (fun h ↦ let _ : Finite (U n) := (hU.finite n).to_subtype
          canonicalTreeWeight (T.induce (U n)) (hU.isTree n) h.choose)
        (fun _ ↦ 1)) atTop (nhds (canonicalInfTreeWeight T hT hfin e)) :=
  tendsto_canonicalTreeWeight_exhaustion_of_existsUnique hT hfin
    (fun _ hy ↦ eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint hT hfin hy) hU e

/-- Complete unconditional fixed-point, uniqueness, optimal-weight, curvature, and exhaustion
convergence theorem for locally finite infinite trees. -/
theorem infinite_tree_fixed_exhaustion {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) :
    (llyDistortion T < ⊤ ↔ ∃ x : T.edgeSet → ℝ, IsBoundedNormFixedPoint T x) ∧
    (∀ (U : ℕ → Set V), IsTreeExhaustion T U →
      Monotone (fun n ↦ llyDistortion (T.induce (U n))) ∧
        Tendsto (fun n ↦ llyDistortion (T.induce (U n))) atTop (nhds (llyDistortion T))) ∧
    (∀ hfin : llyDistortion T < ⊤,
      (∃! wStar : T.edgeSet → ℝ, IsBoundedNormFixedPoint T wStar) ∧
      IsBoundedNormFixedPoint T (canonicalInfTreeWeight T hT hfin) ∧
      llyDistortion T = ((weightSupNorm T (canonicalInfTreeWeight T hT hfin) : ℝ) : EReal) ∧
      IsOptimalWeight T (canonicalInfTreeWeight T hT hfin) ∧
      (∀ z : T.edgeSet → ℝ, IsNormalizedWeight T z → IsOptimalWeight T z →
        z = canonicalInfTreeWeight T hT hfin) ∧
      (∀ z : T.edgeSet → ℝ, IsOptimalWeight T z ↔
        ∃ c : ℝ, 0 < c ∧ z = c • canonicalInfTreeWeight T hT hfin) ∧
      (∀ e : T.edgeSet, IsPendantEdge T e → canonicalInfTreeWeight T hT hfin e = 1) ∧
      (∀ e : T.edgeSet, IsNonPendantEdge T e →
        T.edgeWeightedLinLuYau (canonicalInfTreeWeight T hT hfin) e = 0) ∧
      (∀ (U : ℕ → Set V) (hU : IsTreeExhaustion T U) (e : T.edgeSet),
        Tendsto (fun n ↦
          @dite ℝ (∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e)
            (Classical.propDecidable _)
            (fun h ↦ let _ : Finite (U n) := (hU.finite n).to_subtype
              canonicalTreeWeight (T.induce (U n)) (hU.isTree n) h.choose)
            (fun _ ↦ 1)) atTop (nhds (canonicalInfTreeWeight T hT hfin e)))) := by
  refine ⟨llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint hT,
    fun U hU ↦
      tendsto_llyDistortion_exhaustion hT hU.finite hU.isTree hU.monotone hU.iUnion_eq_univ,
    fun hfin ↦ ⟨existsUnique_boundedNormFixedPoint_of_llyDistortion_lt_top hT hfin,
      isBoundedNormFixedPoint_canonicalInfTreeWeight hT hfin,
      llyDistortion_eq_weightSupNorm_canonicalInfTreeWeight hT hfin,
      isOptimalWeight_canonicalInfTreeWeight hT hfin,
      fun _ hzn hzo ↦ eq_canonicalInfTreeWeight_of_normalized_optimal hT hfin hzn hzo,
      isOptimalWeight_iff_exists_pos_smul_canonicalInfTreeWeight hT hfin,
      fun _ hp ↦ canonicalInfTreeWeight_of_isPendantEdge hT hfin hp,
      fun _ hnp ↦ edgeWeightedLinLuYau_canonicalInfTreeWeight_of_isNonPendantEdge hT hfin hnp,
      fun U hU e ↦ tendsto_canonicalInfTreeWeight_exhaustion hT hfin hU e⟩⟩

end InfiniteFixedPointAndExhaustion

end Papers.arxiv_2609_12125
