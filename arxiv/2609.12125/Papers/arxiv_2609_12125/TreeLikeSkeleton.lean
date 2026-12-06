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

public import Papers.arxiv_2609_12125.InfiniteEnds
public import Papers.arxiv_2609_12125.TreeLikeComparison

import Mathlib.Tactic.Linarith

/-!
# Canonical Weight Domination and Structural Consequences on the Tree-Like Skeleton

Completes Section 6 (lines 1722–1807) of Qing Xia, *Curvature-Distortion Numbers of Graphs:
Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`), under standard Lean axioms:

* **Proposition 6.3**: for any locally finite graph
  `G`, any finite-distortion admissible edge weight `w` on `G`, and any nontrivial tree component
  `C` of `treeLikeSkeleton G`, the component infimum `m_C(w) = inf_{e ∈ E(C)} w_e` is strictly
  positive (`compInfWeight_pos`), `DN_LLY(C) < ∞`, the canonical weight `w_C^\star` of `C`
  satisfies `m_C(w) * w_C^\star(e) ≤ w_e` for every `e ∈ E(C)`, and
  `DN_LLY(C) ≤ Dist(w|_{E(C)}) ≤ Dist(w)` (`skeleton_comp_domination`,
  `skeleton_comp_domination_of_isBoundedNormFixedPoint`, `skeleton_comp_domination_finite`,
  `skeleton_comp_domination_infinite`).
* **Corollary 6.5**: if `G` is connected and
  locally finite with `DN_LLY(G) < ∞` and `G ≄ C_n` for all `n ≥ 6`, then every connected
  component `C` of `treeLikeSkeleton G` is a tree with finite branch-vertex set satisfying
  `|B(C)| ≤ ⌈DN_LLY(G)⌉`, and every infinite component `C` is exclusively either a double ray or a
  one-ended tree obtained from a finite tree by attaching a degree-two ray
  (`finite_distortion_skeleton_structure`).
* **Corollary 6.7**: if `G` is connected, locally finite, and
  infinite with girth at least `6`, then `DN_LLY(G) < ∞` if and only if `G` is exclusively either
  a double ray or a finite tree with an attached degree-two ray
  (`infinite_high_girth_llyDistortion_lt_top_iff`).

## Source correspondence

Corresponds to Section 6 (lines 1722–1807) of `arXiv:2609.12125`:

* `\label{thm:canonical-skeleton-domination}`, `\label{eq:component-distortion-domination}`:
  `compInfWeight`, `compInfWeight_def`, `compInfWeight_pos`, `skeleton_comp_domination`,
  `skeleton_comp_domination_of_isBoundedNormFixedPoint`, `skeleton_comp_domination_finite`,
  `skeleton_comp_domination_infinite`.
* `\label{cor:finite-distortion-skeleton-structure}`: `finite_distortion_skeleton_structure`.
* `\label{cor:infinite-high-girth}`: `IsTreeWithAttachedRay.isTree`,
  `infinite_high_girth_llyDistortion_lt_top_iff`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators Pointwise Papers.arxiv_2609_12125

namespace Papers.arxiv_2609_12125

/-! ### 1. Componentwise Canonical Weight Domination (Proposition 6.3) -/

section CanonicalSkeletonDomination

variable {V : Type*}

/-- Componentwise infimum `m_C(w) := inf_{e ∈ E(C)} w_e` of an edge weight `w` on `G` restricted
to a connected component `C` of `treeLikeSkeleton G`. -/
noncomputable def compInfWeight (G : SimpleGraph V) (C : (treeLikeSkeleton G).ConnectedComponent)
    (w : G.edgeSet → ℝ) : ℝ :=
  sInf (Set.range (w ∘ compEdgeMap G C))

lemma compInfWeight_def (G : SimpleGraph V) (C : (treeLikeSkeleton G).ConnectedComponent)
    (w : G.edgeSet → ℝ) :
    compInfWeight G C w = sInf (Set.range (w ∘ compEdgeMap G C)) := by rfl

/-- On any nontrivial component `C` of `treeLikeSkeleton G`, a positive finite-distortion weight
`w` on `G` has strictly positive component infimum `m_C(w) > 0`. -/
theorem compInfWeight_pos {G : SimpleGraph V} (C : (treeLikeSkeleton G).ConnectedComponent)
    [Nonempty C.toSimpleGraph.edgeSet] {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w)
    (hfin : weightDistortion G w < ⊤) : 0 < compInfWeight G C w := by
  have hC_fin : weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) < ⊤ :=
    lt_of_le_of_lt (weightDistortion_comp_le C hw hfin) hfin
  exact (weightDistortion_lt_top_iff.1 hC_fin).2

/-- **Proposition 6.3**: on any nontrivial tree
component `C` of `treeLikeSkeleton G`, any finite-distortion admissible weight `w` on `G` has
`0 < m_C(w)`, satisfies `DN_LLY(C) < ∞`, dominates `m_C(w) * w_C^\star` edgewise on `E(C)`, and
obeys `DN_LLY(C) ≤ Dist(w|_{E(C)}) ≤ Dist(w)`. -/
theorem skeleton_comp_domination {G : SimpleGraph V} [G.LocallyFinite]
    (C : (treeLikeSkeleton G).ConnectedComponent) [Nonempty C.toSimpleGraph.edgeSet]
    (hC_tree : C.toSimpleGraph.IsTree) {w : G.edgeSet → ℝ} (hw : IsAdmissibleWeight G w)
    (hfin : weightDistortion G w < ⊤) :
    0 < compInfWeight G C w ∧
    ∃ hC_fin : llyDistortion C.toSimpleGraph < ⊤,
      (∀ e : C.toSimpleGraph.edgeSet,
        compInfWeight G C w * canonicalInfTreeWeight C.toSimpleGraph hC_tree hC_fin e ≤
          w (compEdgeMap G C e)) ∧
      llyDistortion C.toSimpleGraph ≤ weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ∧
      weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ≤ weightDistortion G w := by
  have hwC_adm : IsAdmissibleWeight C.toSimpleGraph (w ∘ compEdgeMap G C) :=
    isAdmissibleWeight_comp_of_isAdmissibleWeight C hw
  have hwC_le : weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ≤ weightDistortion G w :=
    weightDistortion_comp_le C hw.pos hfin
  have hwC_fin : weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) < ⊤ :=
    lt_of_le_of_lt hwC_le hfin
  have hC_le : llyDistortion C.toSimpleGraph ≤
      weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) :=
    llyDistortion_le_of_admissible hwC_adm
  have hC_fin : llyDistortion C.toSimpleGraph < ⊤ := lt_of_le_of_lt hC_le hwC_fin
  obtain ⟨hwC_bdd, hm_pos⟩ := weightDistortion_lt_top_iff.1 hwC_fin
  have hm_pos' : 0 < compInfWeight G C w := hm_pos
  set m : ℝ := compInfWeight G C w
  set z : C.toSimpleGraph.edgeSet → ℝ := m⁻¹ • (w ∘ compEdgeMap G C)
  have hza : IsAdmissibleWeight C.toSimpleGraph z := hwC_adm.smul (inv_pos.2 hm_pos')
  have hzn : IsNormalizedWeight C.toSimpleGraph z := by
    rw [isNormalizedWeight_iff]
    refine ⟨hza.pos, fun _ ↦ ?_⟩
    have hrange : Set.range z = m⁻¹ • Set.range (w ∘ compEdgeMap G C) := by
      ext r
      simp only [z, Set.mem_range, Pi.smul_apply, Set.mem_smul_set, Function.comp_apply]
      exact ⟨fun ⟨e, he⟩ ↦ ⟨w (compEdgeMap G C e), ⟨e, rfl⟩, he⟩,
        fun ⟨_, ⟨e, rfl⟩, he⟩ ↦ ⟨e, he⟩⟩
    rw [hrange, Real.sInf_smul_of_nonneg (inv_nonneg.2 hm_pos'.le), smul_eq_mul,
      ← compInfWeight_def, inv_mul_cancel₀ hm_pos'.ne']
  have hz_bdd : BddAbove (Set.range z) := by
    obtain ⟨M, hM⟩ := hwC_bdd
    refine ⟨m⁻¹ * M, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM ⟨e, rfl⟩) (inv_nonneg.2 hm_pos'.le)
  refine ⟨hm_pos', hC_fin, fun e ↦ ?_, hC_le, hwC_le⟩
  have hle := canonicalInfTreeWeight_le_of_normalized_admissible hC_tree hC_fin hzn hza hz_bdd e
  have hmul := mul_le_mul_of_nonneg_left hle hm_pos'.le
  simpa [z, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hm_pos'.ne'] using hmul

/-- **Proposition 6.3 (`\label{thm:canonical-skeleton-domination}`, fixed-point form)**:
the unique bounded normalized fixed point `wStar` on a nontrivial tree component `C` of
`treeLikeSkeleton G` satisfies `m_C(w) * wStar e ≤ w (compEdgeMap G C e)` for every `e ∈ E(C)`. -/
theorem skeleton_comp_domination_of_isBoundedNormFixedPoint {G : SimpleGraph V} [G.LocallyFinite]
    (C : (treeLikeSkeleton G).ConnectedComponent) [Nonempty C.toSimpleGraph.edgeSet]
    (hC_tree : C.toSimpleGraph.IsTree) {w : G.edgeSet → ℝ} (hw : IsAdmissibleWeight G w)
    (hfin : weightDistortion G w < ⊤) {wStar : C.toSimpleGraph.edgeSet → ℝ}
    (hwStar : IsBoundedNormFixedPoint C.toSimpleGraph wStar) :
    0 < compInfWeight G C w ∧
    llyDistortion C.toSimpleGraph < ⊤ ∧
    (∀ e : C.toSimpleGraph.edgeSet, compInfWeight G C w * wStar e ≤ w (compEdgeMap G C e)) ∧
    llyDistortion C.toSimpleGraph ≤ weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ∧
    weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ≤ weightDistortion G w := by
  obtain ⟨hm_pos, hC_fin, hdom, hle1, hle2⟩ := skeleton_comp_domination C hC_tree hw hfin
  have heq : wStar = canonicalInfTreeWeight C.toSimpleGraph hC_tree hC_fin :=
    eq_canonicalInfTreeWeight_of_isBoundedNormFixedPoint hC_tree hC_fin hwStar
  exact ⟨hm_pos, hC_fin, heq ▸ hdom, hle1, hle2⟩

/-- **Proposition 6.3 (`\label{thm:canonical-skeleton-domination}`, finite component form)**:
explicit formulation using `canonicalTreeWeight` on a finite nontrivial tree component `C`. -/
theorem skeleton_comp_domination_finite {G : SimpleGraph V} [G.LocallyFinite]
    (C : (treeLikeSkeleton G).ConnectedComponent) [Finite C] [Nonempty C.toSimpleGraph.edgeSet]
    (hC_tree : C.toSimpleGraph.IsTree) {w : G.edgeSet → ℝ} (hw : IsAdmissibleWeight G w)
    (hfin : weightDistortion G w < ⊤) :
    0 < compInfWeight G C w ∧
    llyDistortion C.toSimpleGraph < ⊤ ∧
    (∀ e : C.toSimpleGraph.edgeSet,
      compInfWeight G C w * canonicalTreeWeight C.toSimpleGraph hC_tree e ≤
        w (compEdgeMap G C e)) ∧
    llyDistortion C.toSimpleGraph ≤ weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ∧
    weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ≤ weightDistortion G w := by
  have hbnfp :
      IsBoundedNormFixedPoint C.toSimpleGraph (canonicalTreeWeight C.toSimpleGraph hC_tree) :=
    (isBoundedNormFixedPoint_iff C.toSimpleGraph _).2
      ⟨isDistortionFixedPoint_canonicalTreeWeight hC_tree, (Set.finite_range _).bddAbove,
        isNormalizedWeight_canonicalTreeWeight hC_tree⟩
  exact skeleton_comp_domination_of_isBoundedNormFixedPoint C hC_tree hw hfin hbnfp

/-- **Proposition 6.3 (`\label{thm:canonical-skeleton-domination}`, infinite component form)**:
explicit formulation using `canonicalInfTreeWeight` on an infinite tree component `C`. -/
theorem skeleton_comp_domination_infinite {G : SimpleGraph V} [G.LocallyFinite]
    (C : (treeLikeSkeleton G).ConnectedComponent) [Infinite C]
    (hC_tree : C.toSimpleGraph.IsTree) {w : G.edgeSet → ℝ} (hw : IsAdmissibleWeight G w)
    (hfin : weightDistortion G w < ⊤) :
    0 < compInfWeight G C w ∧
    ∃ hC_fin : llyDistortion C.toSimpleGraph < ⊤,
      (∀ e : C.toSimpleGraph.edgeSet,
        compInfWeight G C w * canonicalInfTreeWeight C.toSimpleGraph hC_tree hC_fin e ≤
          w (compEdgeMap G C e)) ∧
      llyDistortion C.toSimpleGraph ≤ weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ∧
      weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ≤ weightDistortion G w := by
  have : Nonempty C.toSimpleGraph.edgeSet := nonempty_edgeSet_of_infinite hC_tree.connected
  exact skeleton_comp_domination C hC_tree hw hfin

end CanonicalSkeletonDomination

/-! ### 2. Structural Consequences on the Tree-Like Skeleton (Corollaries 6.5 and 6.7) -/

section SkeletonStructure

variable {V : Type*}

private lemma isTree_connectedComponent_of_isAcyclic {H : SimpleGraph V} (hH : H.IsAcyclic)
    (C : H.ConnectedComponent) : C.toSimpleGraph.IsTree := by
  refine ⟨C.connected_toSimpleGraph, fun v p hp ↦ ?_⟩
  exact hH (p.map C.toSimpleGraph_hom) (hp.map Subtype.val_injective)

/-- **Corollary 6.5**: if `G` is connected
and locally finite with `DN_LLY(G) < ∞` and `G ≄ C_n` for all `n ≥ 6`, then every connected
component `C` of `treeLikeSkeleton G` is a tree with finite branch-vertex set satisfying
`|B(C)| ≤ ⌈DN_LLY(G)⌉`, and if `C` is infinite then `C` is exclusively either a double ray or a
one-ended tree obtained from a finite tree by attaching a degree-two ray. -/
theorem finite_distortion_skeleton_structure {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hfin : llyDistortion G < ⊤)
    (hnotcyc : ∀ n ≥ 6, IsEmpty (G ≃g cycleGraph n))
    (C : (treeLikeSkeleton G).ConnectedComponent) :
    C.toSimpleGraph.IsTree ∧
    C.toSimpleGraph.branchVertexSet.Finite ∧
    C.toSimpleGraph.branchVertexSet.ncard ≤ Nat.ceil (llyDistortion G).toReal ∧
    (Infinite C →
      Xor (IsDoubleRay C.toSimpleGraph) (IsTreeWithAttachedRay C.toSimpleGraph) ∧
      (IsTreeWithAttachedRay C.toSimpleGraph ↔
        C.toSimpleGraph.IsOneEnded ∧ C.toSimpleGraph.branchVertexSet.Finite)) := by
  have hacyc : (treeLikeSkeleton G).IsAcyclic := by
    rcases forest_or_cycle_of_llyDistortion_lt_top hG hfin with ⟨n, hn, ⟨φ⟩⟩ | hacyc
    · exact False.elim ((hnotcyc n hn).false φ)
    · exact hacyc
  have hC_tree : C.toSimpleGraph.IsTree := isTree_connectedComponent_of_isAcyclic hacyc C
  have hC_le : llyDistortion C.toSimpleGraph ≤ llyDistortion G :=
    llyDistortion_treeLikeSkeleton_component_le C
  have hC_fin : llyDistortion C.toSimpleGraph < ⊤ := lt_of_le_of_lt hC_le hfin
  obtain ⟨hB_fin, hB_card⟩ :=
    finite_branchVertexSet_and_ncard_le_of_llyDistortion_lt_top hC_tree hC_fin
  have hC_ne_bot : llyDistortion C.toSimpleGraph ≠ ⊥ := by
    have h1 := one_le_llyDistortion C.toSimpleGraph
    intro hbot
    rw [hbot] at h1
    exact absurd h1 (by decide)
  have htoReal : (llyDistortion C.toSimpleGraph).toReal ≤ (llyDistortion G).toReal :=
    EReal.toReal_le_toReal hC_le hC_ne_bot hfin.ne
  refine ⟨hC_tree, hB_fin, hB_card.trans (Nat.ceil_mono htoReal), fun hInf ↦ ?_⟩
  have hclass := infinite_tree_classification hC_tree
  exact ⟨hclass.1.1 hC_fin, hclass.2.1⟩

private lemma neighborFinset_ray_succ_eq_pair {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
    {r : ℕ → V} (hr : IsDegreeTwoRay G r) (n : ℕ) :
    G.neighborFinset (r (n + 1)) = {r n, r (n + 2)} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset _ _).2 (hr.isRay.2 n).symm
    · exact (G.mem_neighborFinset _ _).2 (hr.isRay.2 (n + 1))
  · have hne : r n ≠ r (n + 2) := hr.isRay.1.ne (by omega)
    rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hr.degree_eq_two (n + 1)]

/-- Every locally finite graph obtained from a finite tree by attaching a degree-two ray is a
tree. -/
theorem IsTreeWithAttachedRay.isTree {G : SimpleGraph V} [G.LocallyFinite]
    (h : IsTreeWithAttachedRay G) : G.IsTree := by
  classical
  obtain ⟨K, r, _, hK_tree, hr_deg2, huniv, hinter⟩ := (isTreeWithAttachedRay_iff G).1 h
  have hr0_mem : r 0 ∈ K := by
    have h0 : r 0 ∈ K ∩ Set.range r := by rw [hinter]; rfl
    exact h0.1
  have hr_reach : ∀ n : ℕ, G.Reachable (r n) (r 0) := by
    intro n
    induction n with
    | zero => exact .refl _
    | succ n ih => exact (hr_deg2.isRay.2 n).symm.reachable.trans ih
  have hconn : G.Connected := by
    refine (connected_iff G).2 ⟨fun u v ↦ ?_, ⟨r 0⟩⟩
    have hto0 : ∀ x : V, G.Reachable x (r 0) := fun x ↦ by
      rcases huniv ▸ Set.mem_univ x with hxK | ⟨n, rfl⟩
      · exact (hK_tree.connected ⟨x, hxK⟩ ⟨r 0, hr0_mem⟩).map (Embedding.induce K).toHom
      · exact hr_reach n
    exact (hto0 u).trans (hto0 v).symm
  refine ⟨hconn, fun u p hp ↦ ?_⟩
  have hno_pos_ray : ∀ m : ℕ, r (m + 1) ∉ p.support := by
    by_contra hex
    push Not at hex
    have hS_fin : {m : ℕ | r (m + 1) ∈ p.support}.Finite := by
      have hsub : {m : ℕ | r (m + 1) ∈ p.support} ⊆
          (fun m : ℕ ↦ r (m + 1)) ⁻¹' {x : V | x ∈ p.support} := fun _ hm ↦ hm
      exact (p.support.finite_toSet.preimage
        ((hr_deg2.isRay.1.comp (fun _ _ h ↦ Nat.succ.inj h)).injOn)).subset hsub
    obtain ⟨M, hM_mem, hM_max⟩ := hS_fin.exists_maximal hex
    let q : G.Walk (r (M + 1)) (r (M + 1)) := p.rotate (r (M + 1)) hM_mem
    have hq_cyc : q.IsCycle := hp.rotate hM_mem
    have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
    have hq_supp : ∀ x ∈ q.support, x ∈ p.support := fun x hx ↦
      (Walk.mem_support_rotate_iff p (r (M + 1)) hM_mem).1 hx
    cases hq_eq : q with
    | nil =>
      rw [hq_eq] at hq_len
      simp at hq_len
    | @cons _ b _ h1 q₁ =>
      rw [hq_eq] at hq_cyc hq_len hq_supp
      have hb_mem : b ∈ p.support := hq_supp b (by simp)
      cases hqrev : q₁.reverse with
      | nil =>
        have hlen0 : q₁.length = 0 := by
          rw [← Walk.length_reverse, hqrev, Walk.length_nil]
        rw [Walk.length_cons, hlen0] at hq_len
        omega
      | @cons _ c _ h2 q₂ =>
        have hc_mem_q₁ : c ∈ q₁.support := by
          have hmem : c ∈ q₁.reverse.support := by
            rw [hqrev]
            simp
          rwa [Walk.support_reverse, List.mem_reverse] at hmem
        have hc_mem : c ∈ p.support := hq_supp c (by simp [hc_mem_q₁])
        have hbc_ne : b ≠ c := by
          intro hbc
          have hfirst : s(r (M + 1), b) ∈ q₁.edges := by
            have hmem_rev : s(r (M + 1), c) ∈ q₁.reverse.edges := by
              rw [hqrev]
              simp
            rw [Walk.edges_reverse, List.mem_reverse, ← hbc] at hmem_rev
            exact hmem_rev
          have hnd := hq_cyc.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 hfirst
        have hnbr := neighborFinset_ray_succ_eq_pair hr_deg2 M
        have hb_pair : b ∈ ({r M, r (M + 2)} : Finset V) :=
          hnbr ▸ (G.mem_neighborFinset _ _).2 h1
        have hc_pair : c ∈ ({r M, r (M + 2)} : Finset V) :=
          hnbr ▸ (G.mem_neighborFinset _ _).2 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_pair hc_pair
        have hM2_mem : r (M + 2) ∈ p.support := by
          rcases hb_pair with rfl | rfl
          · rcases hc_pair with rfl | rfl
            · exact False.elim (hbc_ne rfl)
            · exact hc_mem
          · exact hb_mem
        have hM1_in : M + 1 ∈ {m : ℕ | r (m + 1) ∈ p.support} := hM2_mem
        exact absurd (hM_max hM1_in (Nat.le_succ M)) (by omega)
  have hp_in_K : ∀ v ∈ p.support, v ∈ K := fun v hv ↦ by
    rcases huniv ▸ Set.mem_univ v with hvK | ⟨n, rfl⟩
    · exact hvK
    · cases n with
      | zero => exact hr0_mem
      | succ m => exact False.elim (hno_pos_ray m hv)
  let pK : (G.induce K).Walk ⟨u, hp_in_K u p.start_mem_support⟩
      ⟨u, hp_in_K u p.start_mem_support⟩ :=
    p.induce K hp_in_K
  have hpK_cyc : pK.IsCycle := by
    have hmap : pK.map (Embedding.induce K).toHom = p := by
      simp [pK]
    rw [← hmap] at hp
    exact hp.of_map
  exact hK_tree.isAcyclic pK hpK_cyc

/-- **Corollary 6.7**: a connected, locally finite, infinite
graph `G` with girth at least `6` satisfies `DN_LLY(G) < ∞` if and only if `G` is exclusively
either a double ray or obtained from a finite tree by attaching a degree-two ray. -/
theorem infinite_high_girth_llyDistortion_lt_top_iff {G : SimpleGraph V} [G.LocallyFinite]
    [Infinite V] (hG : G.Connected) (hg : 6 ≤ G.egirth) :
    llyDistortion G < ⊤ ↔ Xor (IsDoubleRay G) (IsTreeWithAttachedRay G) := by
  constructor
  · intro hfin
    have hacyc : G.IsAcyclic := by
      rcases forest_or_cycle_of_llyDistortion_lt_top hG hfin with ⟨n, _, ⟨φ⟩⟩ | hacyc
      · have hfinV : Finite V := Finite.of_equiv (Fin n) φ.toEquiv.symm
        exact False.elim (not_finite V)
      · rwa [treeLikeSkeleton_eq_self_of_six_le_egirth hg] at hacyc
    exact (llyDistortion_lt_top_iff_xor_doubleRay_attachedRay ⟨hG, hacyc⟩).1 hfin
  · rintro (⟨hdr, _⟩ | ⟨hatt, _⟩)
    · exact llyDistortion_lt_top_of_isDoubleRay hdr
    · exact llyDistortion_lt_top_of_isTreeWithAttachedRay hatt.isTree hatt

end SkeletonStructure

end Papers.arxiv_2609_12125
