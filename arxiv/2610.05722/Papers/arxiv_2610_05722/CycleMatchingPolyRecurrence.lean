module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.CycleMatchingPoly
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Cycle-Matching Polynomial Vertex Recurrence and Cycle Derivative

This module proves the vertex-deletion recurrence and partial derivative with respect to the cycle
parameter $t$ for the two-variable cycle-matching polynomial $P_G(x, t)$ defined in
`Papers.«arxiv-2610.05722».CycleMatchingPoly`, together with an explicit witness on $K_3$.

## Main declarations

- **Vertex recurrence**:
  `Papers.«arxiv-2610.05722».cycleMatchingPolyX_vertex_recurrence`,
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_vertex_recurrence`.
- **Cycle derivative**:
  `Papers.«arxiv-2610.05722».derivative_cycleMatchingPolyX`,
  `Papers.«arxiv-2610.05722».hasDerivAt_cycleMatchingPoly_t`,
  `Papers.«arxiv-2610.05722».deriv_cycleMatchingPoly_t`.
- **Explicit witness**:
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_top_fin_three`.

## Source correspondence

Corresponds to the vertex recurrence and cycle derivative lemmas (Section 2,
`lem:vertex-recurrence` and `lem:cycle-derivative`) in `arXiv:2610.05722`
(`arXiv:2610.05722`
`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`).

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph

/-! ### Induced-Subgraph Pair Bijection, Vertex Recurrence, and Cycle Derivative -/

section RecurrenceAndDerivative

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cycleMatchingPolyX_induce (G : SimpleGraph V) (P : Set V) [DecidablePred (· ∈ P)]
    (x : ℝ) :
    cycleMatchingPolyX (G.induce P) x =
      ∑ p ∈ (validCycleMatchingPairs G).filter (fun p ↦
          (∀ v ∈ p.1.biUnion Sym2.toFinset, v ∈ P) ∧
          (∀ v ∈ p.2.biUnion simpleCycleVertexFinset, v ∈ P)),
        Polynomial.monomial p.2.card
          ((-2 : ℝ) ^ (p.1.card + p.2.card) *
            x ^ (Fintype.card P - 2 * p.1.card - ∑ C ∈ p.2, C.length)) := by
  let emb : P ↪ V := (Embedding.induce (G := G) P).toEmbedding
  let cycEmb : SimpleCycle (G.induce P) ↪ SimpleCycle G :=
    ⟨mapSimpleCycleEmbedding (Embedding.induce (G := G) P),
      mapSimpleCycleEmbedding_injective (Embedding.induce (G := G) P)⟩
  rw [cycleMatchingPolyX_def]
  refine Finset.sum_nbij
    (fun p ↦ (p.1.map emb.sym2Map, p.2.map cycEmb))
    (fun p hp ↦ by
      rw [mem_validCycleMatchingPairs_iff] at hp
      rw [Finset.mem_filter, mem_validCycleMatchingPairs_iff]
      refine ⟨(isValidCycleMatchingPair_mapEmbedding_iff
          (Embedding.induce (G := G) P) p.1 p.2).mpr hp, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · obtain ⟨_, he, hve⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
        obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hve)
        exact u.2
      · obtain ⟨_, hC, hvC⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨C', _, rfl⟩ := Finset.mem_map.mp hC
        change v ∈ simpleCycleVertexFinset
          (mapSimpleCycleEmbedding (Embedding.induce (G := G) P) C') at hvC
        rw [vertexFinset_mapSimpleCycleEmbedding, Finset.mem_map] at hvC
        obtain ⟨u, _, rfl⟩ := hvC
        exact u.2)
    (fun p₁ _ p₂ _ heq ↦ Prod.ext
      (Finset.map_injective _ (congrArg Prod.fst heq))
      (Finset.map_injective _ (congrArg Prod.snd heq)))
    (fun p hp ↦ by
      obtain ⟨hpv, hMP, hQP⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      rw [mem_validCycleMatchingPairs_iff] at hpv
      let M' : Finset (Sym2 P) := p.1.preimage emb.sym2Map emb.sym2Map.injective.injOn
      let Q' : Finset (SimpleCycle (G.induce P)) := p.2.preimage cycEmb cycEmb.injective.injOn
      have hM'_map : M'.map emb.sym2Map = p.1 := by
        ext e
        simp only [M', Finset.mem_map, Finset.mem_preimage, Function.Embedding.sym2Map_apply]
        refine ⟨fun ⟨_, he', heq⟩ ↦ heq ▸ he', fun he ↦ ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨s(⟨a, hMP a (Finset.mem_biUnion.mpr ⟨_, he, by simp⟩)⟩,
            ⟨b, hMP b (Finset.mem_biUnion.mpr ⟨_, he, by simp⟩)⟩), he, rfl⟩
      have hQ'_map : Q'.map cycEmb = p.2 := by
        ext C
        simp only [Q', Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨_, hC', heq⟩ ↦ heq ▸ hC', fun hC ↦ ?_⟩
        have hCP : (simpleCycleVertexFinset C : Set V) ⊆ P := fun v hv ↦
          hQP v (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩)
        have hcoe : cycEmb ((induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩) =
            ((induceSimpleCycleEquiv G P) ((induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩)).1 :=
          SimpleCycle.ext <| by
            simp only [cycEmb, Function.Embedding.coeFn_mk, edges_mapSimpleCycleEmbedding,
              induceSimpleCycleEquiv_apply_edges]
        have heq : cycEmb ((induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩) = C := by
          rw [hcoe, (induceSimpleCycleEquiv G P).apply_symm_apply]
        have hmemC : cycEmb ((induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩) ∈ p.2 := by
          rw [heq]; exact hC
        exact ⟨(induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩, hmemC, heq⟩
      refine ⟨(M', Q'), Finset.mem_coe.mpr (mem_validCycleMatchingPairs_iff.mpr
        ((isValidCycleMatchingPair_mapEmbedding_iff (Embedding.induce (G := G) P) M' Q').mp
          (by rw [hM'_map, hQ'_map]; exact hpv))),
        Prod.ext hM'_map hQ'_map⟩)
    (fun p _ ↦ by
      rw [Finset.card_map, Finset.card_map, Finset.sum_map]
      have hsum : ∑ C' ∈ p.2, C'.length = ∑ C' ∈ p.2, (cycEmb C').length :=
        Finset.sum_congr rfl fun C' _ ↦
          (length_mapSimpleCycleEmbedding (Embedding.induce (G := G) P) C').symm
      rw [hsum])

private lemma card_subtype_ne (v : V) : Fintype.card {w : V | w ≠ v} + 1 = Fintype.card V := by
  have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hc : Fintype.card {w : V | w ≠ v} = (Finset.univ.erase v).card := by
    rw [Fintype.card_subtype]; congr 1; ext w; simp
  rw [hc, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega

private lemma card_subtype_ne_and_ne {v u : V} (hne : v ≠ u) :
    Fintype.card {w : V | w ≠ v ∧ w ≠ u} + 2 = Fintype.card V := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, u, hne⟩
  have hc : Fintype.card {w : V | w ≠ v ∧ w ≠ u} = ((Finset.univ.erase v).erase u).card := by
    rw [Fintype.card_subtype]; congr 1; ext w; simp [and_comm]
  rw [hc, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u⟩),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega

private lemma card_subtype_notMem_vertexFinset {G : SimpleGraph V} (C : SimpleCycle G) :
    Fintype.card {w : V | w ∉ simpleCycleVertexFinset C} + C.length = Fintype.card V := by
  have hc : Fintype.card {w : V | w ∉ simpleCycleVertexFinset C} =
      (Finset.univ \ simpleCycleVertexFinset C).card := by
    rw [Fintype.card_subtype]; congr 1; ext w; simp
  have hle := C.length_le_card
  rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_simpleCycleVertexFinset C]
  omega

private lemma cycleMatchingPolyX_induce_ne (G : SimpleGraph V) (v : V) (x : ℝ) :
    Polynomial.C x * cycleMatchingPolyX (G.induce {w : V | w ≠ v}) x =
      ∑ p ∈ (validCycleMatchingPairs G).filter (fun p ↦
          v ∉ p.1.biUnion Sym2.toFinset ∧ v ∉ p.2.biUnion simpleCycleVertexFinset),
        Polynomial.monomial p.2.card
          ((-2 : ℝ) ^ (p.1.card + p.2.card) *
            x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length)) := by
  rw [cycleMatchingPolyX_induce, Finset.mul_sum]
  refine Finset.sum_nbij id
    (fun p hp ↦ by
      obtain ⟨hpv, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hpv, fun hv ↦ h1 v hv rfl, fun hv ↦ h2 v hv rfl⟩))
    (fun _ _ _ _ h ↦ h)
    (fun p hp ↦ by
      obtain ⟨hpv, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      exact ⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hpv,
        fun w hw hweq ↦ h1 (hweq ▸ hw), fun w hw hweq ↦ h2 (hweq ▸ hw)⟩), rfl⟩)
    (fun p hp ↦ by
      obtain ⟨hpv, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hcard_le :
          2 * p.1.card + ∑ C ∈ p.2, C.length ≤ Fintype.card {w : V | w ≠ v} := by
        have hp_valid := mem_validCycleMatchingPairs_iff.mp hpv
        rw [← hp_valid.card_matching_biUnion, ← hp_valid.card_cycles_biUnion,
          ← Finset.card_union_of_disjoint hp_valid.disjoint, Fintype.card_subtype]
        exact Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          (Finset.mem_union.mp hw).elim (h1 w) (h2 w)⟩
      have hexp : Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length =
          (Fintype.card {w : V | w ≠ v} - 2 * p.1.card - ∑ C ∈ p.2, C.length) + 1 := by
        have hcv := card_subtype_ne v; omega
      dsimp only [id_eq]
      rw [hexp, pow_succ, Polynomial.C_mul_monomial]
      congr 1; ring)

private lemma cycleMatchingPolyX_induce_ne_pair (G : SimpleGraph V) {v u : V} (hadj : G.Adj v u)
    (x : ℝ) :
    (-2 : ℤ) • cycleMatchingPolyX (G.induce {w : V | w ≠ v ∧ w ≠ u}) x =
      ∑ p ∈ (validCycleMatchingPairs G).filter (fun p ↦ s(v, u) ∈ p.1),
        Polynomial.monomial p.2.card
          ((-2 : ℝ) ^ (p.1.card + p.2.card) *
            x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length)) := by
  rw [cycleMatchingPolyX_induce, Finset.smul_sum]
  refine Finset.sum_nbij (fun p ↦ (insert s(v, u) p.1, p.2))
    (fun p hp ↦ by
      obtain ⟨hpv, hM, hQ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hp_valid := mem_validCycleMatchingPairs_iff.mp hpv
      have hdisj_M : ∀ e ∈ p.1, Disjoint (s(v, u) : Set V) (e : Set V) := fun e he ↦ by
        rw [Set.disjoint_left]; intro w hwu hwe
        have hne := hM w (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hwe⟩)
        rcases Sym2.mem_iff.mp hwu with rfl | rfl <;> simp at hne
      have hM' : G.IsMatchingSet ((insert s(v, u) p.1 : Finset (Sym2 V)) : Set _) := by
        rw [Finset.coe_insert, isMatchingSet_iff]
        exact ⟨Set.insert_subset_iff.mpr ⟨hadj, hp_valid.isMatchingSet.1⟩,
          Set.pairwise_insert.mpr ⟨hp_valid.isMatchingSet.2,
            fun e he _ ↦ ⟨hdisj_M e he, (hdisj_M e he).symm⟩⟩⟩
      have hdisj' : Disjoint ((insert s(v, u) p.1).biUnion Sym2.toFinset)
          (p.2.biUnion simpleCycleVertexFinset) := by
        rw [Finset.biUnion_insert, Finset.disjoint_union_left]
        refine ⟨Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_, hp_valid.disjoint⟩
        have hne := hQ w hw2
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw1) with rfl | rfl <;> simp at hne
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨mem_validCycleMatchingPairs_iff.mpr
          ((isValidCycleMatchingPair_iff _ _ _).mpr ⟨hM', hp_valid.pairwiseDisjoint, hdisj'⟩),
          Finset.mem_insert_self _ _⟩))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hnot₁ : s(v, u) ∉ p₁.1 := fun hmem ↦
        ((Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.1 v
          (Finset.mem_biUnion.mpr ⟨_, hmem, by simp⟩)).1 rfl
      have hnot₂ : s(v, u) ∉ p₂.1 := fun hmem ↦
        ((Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.1 v
          (Finset.mem_biUnion.mpr ⟨_, hmem, by simp⟩)).1 rfl
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have h1' := congrArg (fun s ↦ Finset.erase s s(v, u)) h1
      rw [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at h1'
      exact Prod.ext h1' h2)
    (fun p hp ↦ by
      obtain ⟨hpv, hmem⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hp_valid := mem_validCycleMatchingPairs_iff.mp hpv
      let M' := p.1.erase s(v, u)
      have hM' : G.IsMatchingSet (M' : Set (Sym2 V)) :=
        hp_valid.isMatchingSet.mono (Finset.erase_subset _ _)
      have hdisj' : Disjoint (M'.biUnion Sym2.toFinset) (p.2.biUnion simpleCycleVertexFinset) :=
        hp_valid.disjoint.mono_left (Finset.biUnion_subset_biUnion_of_subset_left _
          (Finset.erase_subset _ _))
      have hMP : ∀ w ∈ M'.biUnion Sym2.toFinset, w ∈ ({w : V | w ≠ v ∧ w ≠ u} : Set V) :=
        fun w hw ↦ by
          obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw
          obtain ⟨hne, heM⟩ := Finset.mem_erase.mp he
          have hd := hp_valid.isMatchingSet.2 heM hmem hne
          dsimp only at hd; rw [Set.disjoint_left] at hd
          have hnot : w ∉ s(v, u) := fun hwsu ↦ hd (Sym2.mem_toFinset.mp hwe) hwsu
          simp only [Sym2.mem_iff, not_or] at hnot; exact hnot
      have hQP : ∀ w ∈ p.2.biUnion simpleCycleVertexFinset,
          w ∈ ({w : V | w ≠ v ∧ w ≠ u} : Set V) := fun w hw ↦ by
        have hd := Finset.disjoint_right.mp hp_valid.disjoint hw
        have hnot : w ∉ (s(v, u).toFinset : Finset V) := fun hws ↦
          hd (Finset.mem_biUnion.mpr ⟨s(v, u), hmem, hws⟩)
        simp only [Sym2.mem_toFinset, Sym2.mem_iff, not_or] at hnot; exact hnot
      refine ⟨(M', p.2), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨mem_validCycleMatchingPairs_iff.mpr
          ((isValidCycleMatchingPair_iff _ _ _).mpr ⟨hM', hp_valid.pairwiseDisjoint, hdisj'⟩),
          hMP, hQP⟩), Prod.ext (Finset.insert_erase hmem) rfl⟩)
    (fun p hp ↦ by
      have hnot : s(v, u) ∉ p.1 := fun hmem ↦
        ((Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1 v
          (Finset.mem_biUnion.mpr ⟨_, hmem, by simp⟩)).1 rfl
      have hsub := card_subtype_ne_and_ne (G.ne_of_adj hadj)
      have hexp : Fintype.card V - 2 * (insert s(v, u) p.1).card - ∑ C ∈ p.2, C.length =
          Fintype.card {w : V | w ≠ v ∧ w ≠ u} - 2 * p.1.card - ∑ C ∈ p.2, C.length := by
        rw [Finset.card_insert_of_notMem hnot]; omega
      dsimp only
      rw [Finset.card_insert_of_notMem hnot] at hexp
      rw [Finset.card_insert_of_notMem hnot, hexp,
        show p.1.card + 1 + p.2.card = (p.1.card + p.2.card) + 1 by omega, pow_succ',
        Polynomial.smul_monomial, zsmul_eq_mul]
      congr 1; norm_num; ring)

private lemma cycleMatchingPolyX_induce_compl_cycle (G : SimpleGraph V) (C : SimpleCycle G)
    (x : ℝ) :
    (-2 : ℤ) • cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x =
      ∑ p ∈ (validCycleMatchingPairs G).filter (fun p ↦ C ∈ p.2),
        Polynomial.monomial (p.2.card - 1)
          ((-2 : ℝ) ^ (p.1.card + p.2.card) *
            x ^ (Fintype.card V - 2 * p.1.card - ∑ C' ∈ p.2, C'.length)) := by
  rw [cycleMatchingPolyX_induce, Finset.smul_sum]
  refine Finset.sum_nbij (fun p ↦ (p.1, insert C p.2))
    (fun p hp ↦ by
      obtain ⟨hpv, hM, hQ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hp_valid := mem_validCycleMatchingPairs_iff.mp hpv
      have hpd' : ((insert C p.2 : Finset (SimpleCycle G)) : Set (SimpleCycle G)).PairwiseDisjoint
          simpleCycleVertexFinset := by
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hp_valid.pairwiseDisjoint, fun C' hC' _ ↦
          Finset.disjoint_left.mpr fun w hwC hwC' ↦
            hQ w (Finset.mem_biUnion.mpr ⟨C', hC', hwC'⟩) hwC⟩
      have hdisj' : Disjoint (p.1.biUnion Sym2.toFinset)
          ((insert C p.2).biUnion simpleCycleVertexFinset) := by
        rw [Finset.biUnion_insert, Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_left.mpr fun w hwM hwC ↦ hM w hwM hwC, hp_valid.disjoint⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨mem_validCycleMatchingPairs_iff.mpr
          ((isValidCycleMatchingPair_iff _ _ _).mpr ⟨hp_valid.isMatchingSet, hpd', hdisj'⟩),
          Finset.mem_insert_self _ _⟩))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      obtain ⟨v, hv⟩ := simpleCycleVertexFinset_nonempty C
      have hnot₁ : C ∉ p₁.2 := fun hmem ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.2 v
          (Finset.mem_biUnion.mpr ⟨C, hmem, hv⟩) hv
      have hnot₂ : C ∉ p₂.2 := fun hmem ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.2 v
          (Finset.mem_biUnion.mpr ⟨C, hmem, hv⟩) hv
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have h2' := congrArg (fun s ↦ Finset.erase s C) h2
      rw [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at h2'
      exact Prod.ext h1 h2')
    (fun p hp ↦ by
      obtain ⟨hpv, hmem⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hp_valid := mem_validCycleMatchingPairs_iff.mp hpv
      let Q' := p.2.erase C
      have hpd' : (Q' : Set (SimpleCycle G)).PairwiseDisjoint simpleCycleVertexFinset :=
        hp_valid.pairwiseDisjoint.subset (Finset.erase_subset _ _)
      have hdisj' : Disjoint (p.1.biUnion Sym2.toFinset) (Q'.biUnion simpleCycleVertexFinset) :=
        hp_valid.disjoint.mono_right (Finset.biUnion_subset_biUnion_of_subset_left _
          (Finset.erase_subset _ _))
      have hMP : ∀ w ∈ p.1.biUnion Sym2.toFinset,
          w ∈ ({w : V | w ∉ simpleCycleVertexFinset C} : Set V) :=
        fun w hw hwC ↦ Finset.disjoint_left.mp hp_valid.disjoint hw
          (Finset.mem_biUnion.mpr ⟨C, hmem, hwC⟩)
      have hQP : ∀ w ∈ Q'.biUnion simpleCycleVertexFinset,
          w ∈ ({w : V | w ∉ simpleCycleVertexFinset C} : Set V) := fun w hw hwC ↦ by
        obtain ⟨C', hC', hwC'⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨hne, hC'Q⟩ := Finset.mem_erase.mp hC'
        exact Finset.disjoint_left.mp (hp_valid.pairwiseDisjoint hC'Q hmem hne) hwC' hwC
      refine ⟨(p.1, Q'), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨mem_validCycleMatchingPairs_iff.mpr
          ((isValidCycleMatchingPair_iff _ _ _).mpr ⟨hp_valid.isMatchingSet, hpd', hdisj'⟩),
          hMP, hQP⟩), Prod.ext rfl (Finset.insert_erase hmem)⟩)
    (fun p hp ↦ by
      obtain ⟨v, hv⟩ := simpleCycleVertexFinset_nonempty C
      have hnot : C ∉ p.2 := fun hmem ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.2 v
          (Finset.mem_biUnion.mpr ⟨C, hmem, hv⟩) hv
      have hsub := card_subtype_notMem_vertexFinset C
      have hsum_ins : ∑ C' ∈ insert C p.2, C'.length = C.length + ∑ C' ∈ p.2, C'.length :=
        Finset.sum_insert hnot
      have hexp : Fintype.card V - 2 * p.1.card - ∑ C' ∈ insert C p.2, C'.length =
          Fintype.card {w : V | w ∉ simpleCycleVertexFinset C} - 2 * p.1.card -
            ∑ C' ∈ p.2, C'.length := by
        rw [hsum_ins]; omega
      dsimp only
      rw [Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel, hexp,
        show p.1.card + (p.2.card + 1) = (p.1.card + p.2.card) + 1 by omega, pow_succ',
        Polynomial.smul_monomial, zsmul_eq_mul]
      congr 1; norm_num; ring)

/-- **Vertex Recurrence (Polynomial Form)**: splitting valid cycle-matching pairs according to
whether vertex `v` is uncovered, covered by a matching edge, or covered by a cycle. -/
theorem cycleMatchingPolyX_vertex_recurrence (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (x : ℝ) :
    cycleMatchingPolyX G x =
      Polynomial.C x * cycleMatchingPolyX (G.induce {w : V | w ≠ v}) x
        - 2 • ∑ u ∈ G.neighborFinset v,
            cycleMatchingPolyX (G.induce {w : V | w ≠ v ∧ w ≠ u}) x
        - (2 • Polynomial.X) *
            ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
              cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x := by
  let term : Finset (Sym2 V) × Finset (SimpleCycle G) → Polynomial ℝ := fun p ↦
    Polynomial.monomial p.2.card
      ((-2 : ℝ) ^ (p.1.card + p.2.card) *
        x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length))
  let S₁ := (validCycleMatchingPairs G).filter fun p ↦
    v ∉ p.1.biUnion Sym2.toFinset ∧ v ∉ p.2.biUnion simpleCycleVertexFinset
  let S₂ := (validCycleMatchingPairs G).filter fun p ↦ v ∈ p.1.biUnion Sym2.toFinset
  let S₃ := (validCycleMatchingPairs G).filter fun p ↦ v ∈ p.2.biUnion simpleCycleVertexFinset
  have hS₁ : Polynomial.C x * cycleMatchingPolyX (G.induce {w : V | w ≠ v}) x =
      ∑ p ∈ S₁, term p :=
    cycleMatchingPolyX_induce_ne G v x
  have hneg2 : ∀ P : Polynomial ℝ, -(2 • P) = (-2 : ℤ) • P := fun P ↦ by simp [two_smul]
  have hS₂ : -(2 • ∑ u ∈ G.neighborFinset v,
        cycleMatchingPolyX (G.induce {w : V | w ≠ v ∧ w ≠ u}) x) = ∑ p ∈ S₂, term p := by
    rw [hneg2, Finset.smul_sum]
    have hcongr : ∑ u ∈ G.neighborFinset v,
        ((-2 : ℤ) • cycleMatchingPolyX (G.induce {w : V | w ≠ v ∧ w ≠ u}) x) =
        ∑ u ∈ G.neighborFinset v,
          ∑ p ∈ (validCycleMatchingPairs G).filter (fun p ↦ s(v, u) ∈ p.1), term p :=
      Finset.sum_congr rfl fun u hu ↦
        cycleMatchingPolyX_induce_ne_pair G ((G.mem_neighborFinset v u).mp hu) x
    have hpd : ((G.neighborFinset v : Set V)).PairwiseDisjoint
        (fun u ↦ (validCycleMatchingPairs G).filter (fun p ↦ s(v, u) ∈ p.1)) := by
      intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨hpv, h1⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, h2⟩ := Finset.mem_filter.mp hp₂
      have hm := (mem_validCycleMatchingPairs_iff.mp hpv).isMatchingSet
      have hene : s(v, u₁) ≠ s(v, u₂) := fun heq ↦
        (Sym2.eq_iff.mp heq).elim (fun ⟨_, h⟩ ↦ hne h) (fun ⟨h₁, h₂⟩ ↦ hne (h₂.trans h₁))
      exact Set.disjoint_left.mp (hm.2 h1 h2 hene)
        (Sym2.mem_mk_left v u₁) (Sym2.mem_mk_left v u₂)
    have hbi : (G.neighborFinset v).biUnion
        (fun u ↦ (validCycleMatchingPairs G).filter (fun p ↦ s(v, u) ∈ p.1)) = S₂ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, G.mem_neighborFinset]
      refine ⟨fun ⟨u, _, hpv, hsu⟩ ↦ Finset.mem_filter.mpr
          ⟨hpv, Finset.mem_biUnion.mpr ⟨s(v, u), hsu, by simp⟩⟩,
        fun hp ↦ ?_⟩
      obtain ⟨hpv, hv⟩ := Finset.mem_filter.mp hp
      obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hve)
      exact ⟨u, (mem_validCycleMatchingPairs_iff.mp hpv).isMatchingSet.1 he, hpv, he⟩
    rw [hcongr, ← Finset.sum_biUnion hpd, hbi]
  have hS₃ : -((2 • Polynomial.X) *
        ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
          cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x) =
      ∑ p ∈ S₃, term p := by
    have hmul : -((2 • Polynomial.X) *
        ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
          cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x) =
        ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
          Polynomial.X *
            ((-2 : ℤ) • cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x) :=
      by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [smul_mul_assoc, hneg2, mul_smul_comm]
    have hcongr : ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
        Polynomial.X *
          ((-2 : ℤ) • cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x) =
        ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
          ∑ p ∈ (validCycleMatchingPairs G).filter (fun p ↦ C ∈ p.2), term p := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [cycleMatchingPolyX_induce_compl_cycle, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpos : 1 ≤ p.2.card := Finset.card_pos.mpr ⟨C, (Finset.mem_filter.mp hp).2⟩
      rw [Polynomial.X_mul_monomial, Nat.sub_add_cancel hpos]
    have hpd : ((G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C) :
        Set (SimpleCycle G))).PairwiseDisjoint
        (fun C ↦ (validCycleMatchingPairs G).filter (fun p ↦ C ∈ p.2)) := by
      intro C₁ hC₁ C₂ hC₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨hpv, h1⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, h2⟩ := Finset.mem_filter.mp hp₂
      have hpd_Q := (mem_validCycleMatchingPairs_iff.mp hpv).pairwiseDisjoint
      exact Finset.disjoint_left.mp (hpd_Q h1 h2 hne)
        (Finset.mem_filter.mp (Finset.mem_coe.mp hC₁)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hC₂)).2
    have hbi : (G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C)).biUnion
        (fun C ↦ (validCycleMatchingPairs G).filter (fun p ↦ C ∈ p.2)) = S₃ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_allSimpleCycles, true_and]
      refine ⟨fun ⟨C, hvC, hpv, hCp⟩ ↦
          Finset.mem_filter.mpr ⟨hpv, Finset.mem_biUnion.mpr ⟨C, hCp, hvC⟩⟩,
        fun hp ↦ ?_⟩
      obtain ⟨hpv, hv⟩ := Finset.mem_filter.mp hp
      obtain ⟨C, hCp, hvC⟩ := Finset.mem_biUnion.mp hv
      exact ⟨C, hvC, hpv, hCp⟩
    rw [hmul, hcongr, ← Finset.sum_biUnion hpd, hbi]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦
    (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
  have hd13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun p h1 h3 ↦
    (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h3).2
  have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun p h2 h3 ↦ by
    have hpv := mem_validCycleMatchingPairs_iff.mp (Finset.mem_filter.mp h2).1
    exact Finset.disjoint_left.mp hpv.disjoint
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h3).2
  have hunion : S₁ ∪ S₂ ∪ S₃ = validCycleMatchingPairs G := by
    ext p; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]; tauto
  rw [cycleMatchingPolyX_def, ← hunion,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.sum_union hd12, ← hS₁, ← hS₂, ← hS₃]
  abel

/-- **Vertex Recurrence**: for any vertex `v` of `G`, `P_G(x, t)` satisfies
`P_G(x, t) = x P_{G-v}(x, t) - 2 ∑_{u ∈ N_G(v)} P_{G-{v,u}}(x, t) - 2 t ∑_{C ∋ v} P_{G-V(C)}(x, t)`.
-/
theorem cycleMatchingPoly_vertex_recurrence (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (x t : ℝ) :
    cycleMatchingPoly G x t =
      x * cycleMatchingPoly (G.induce {w : V | w ≠ v}) x t
        - 2 * ∑ u ∈ G.neighborFinset v,
            cycleMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x t
        - 2 * t * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
            cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x t := by
  have heval2 : ∀ P : Polynomial ℝ, (2 • P).eval t = 2 * P.eval t := fun P ↦ by
    simp [two_smul, two_mul]
  rw [cycleMatchingPoly_eq_eval, cycleMatchingPolyX_vertex_recurrence G v x]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_finsetSum, heval2]
  simp_rw [cycleMatchingPoly_eq_eval]

/-- **Cycle Derivative (Polynomial Form)**: differentiating `cycleMatchingPolyX` with respect to
the cycle parameter `t` equals
`-2 • ∑ C ∈ G.allSimpleCycles, cycleMatchingPolyX (G.induce {w | w ∉ simpleCycleVertexFinset C}) x`.
-/
theorem derivative_cycleMatchingPolyX (G : SimpleGraph V) (x : ℝ) :
    (cycleMatchingPolyX G x).derivative =
      -2 • ∑ C ∈ G.allSimpleCycles,
        cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x := by
  rw [cycleMatchingPolyX_def, map_sum]
  have hderiv : ∀ p ∈ validCycleMatchingPairs G,
      (Polynomial.monomial p.2.card
        ((-2 : ℝ) ^ (p.1.card + p.2.card) *
          x ^ (Fintype.card V - 2 * p.1.card - ∑ C ∈ p.2, C.length))).derivative =
        ∑ C ∈ p.2, Polynomial.monomial (p.2.card - 1)
          ((-2 : ℝ) ^ (p.1.card + p.2.card) *
            x ^ (Fintype.card V - 2 * p.1.card - ∑ C' ∈ p.2, C'.length)) := by
    intro p _
    rw [Polynomial.derivative_monomial, Finset.sum_const, nsmul_eq_mul]
    ext k
    simp only [Polynomial.coeff_monomial, Polynomial.coeff_natCast_mul]
    by_cases hk : p.2.card - 1 = k <;> simp [hk, mul_comm]
  rw [Finset.sum_congr rfl hderiv]
  have hswap : (∑ p ∈ validCycleMatchingPairs G, ∑ C ∈ p.2,
      Polynomial.monomial (p.2.card - 1)
        ((-2 : ℝ) ^ (p.1.card + p.2.card) *
          x ^ (Fintype.card V - 2 * p.1.card - ∑ C' ∈ p.2, C'.length))) =
      ∑ C ∈ G.allSimpleCycles, ∑ p ∈ (validCycleMatchingPairs G).filter (fun p ↦ C ∈ p.2),
        Polynomial.monomial (p.2.card - 1)
          ((-2 : ℝ) ^ (p.1.card + p.2.card) *
            x ^ (Fintype.card V - 2 * p.1.card - ∑ C' ∈ p.2, C'.length)) := by
    have h1 : ∀ p ∈ validCycleMatchingPairs G,
        (∑ C ∈ p.2, Polynomial.monomial (p.2.card - 1)
          ((-2 : ℝ) ^ (p.1.card + p.2.card) *
            x ^ (Fintype.card V - 2 * p.1.card - ∑ C' ∈ p.2, C'.length))) =
        ∑ C ∈ G.allSimpleCycles, if C ∈ p.2 then
          Polynomial.monomial (p.2.card - 1)
            ((-2 : ℝ) ^ (p.1.card + p.2.card) *
              x ^ (Fintype.card V - 2 * p.1.card - ∑ C' ∈ p.2, C'.length)) else 0 := by
      intro p _
      rw [← Finset.sum_filter]
      congr 1; ext C; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← Finset.sum_filter]
  rw [hswap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  exact (cycleMatchingPolyX_induce_compl_cycle G C x).symm

/-- **Cycle Derivative**: `t ↦ cycleMatchingPoly G x t` has derivative
`-2 * ∑ C ∈ G.allSimpleCycles, cycleMatchingPoly (G.induce {w | w ∉ simpleCycleVertexFinset C})`
evaluated at `x, t`. -/
theorem hasDerivAt_cycleMatchingPoly_t (G : SimpleGraph V) (x t : ℝ) :
    HasDerivAt (fun s ↦ cycleMatchingPoly G x s)
      (-2 * ∑ C ∈ G.allSimpleCycles,
        cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x t) t := by
  have hfun : (fun s ↦ cycleMatchingPoly G x s) = (fun s ↦ (cycleMatchingPolyX G x).eval s) :=
    funext fun s ↦ cycleMatchingPoly_eq_eval G x s
  rw [hfun]
  have heval : (cycleMatchingPolyX G x).derivative.eval t =
      -2 * ∑ C ∈ G.allSimpleCycles,
        cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x t := by
    rw [derivative_cycleMatchingPolyX G x, Polynomial.eval_smul, Polynomial.eval_finsetSum,
      zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat,
      Finset.sum_congr rfl fun C _ ↦ (cycleMatchingPoly_eq_eval _ x t).symm]
  exact heval ▸ (cycleMatchingPolyX G x).hasDerivAt t

/-- Derivative formula `deriv (fun s ↦ cycleMatchingPoly G x s) t`. -/
theorem deriv_cycleMatchingPoly_t (G : SimpleGraph V) (x t : ℝ) :
    deriv (fun s ↦ cycleMatchingPoly G x s) t =
      -2 * ∑ C ∈ G.allSimpleCycles,
        cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x t :=
  (hasDerivAt_cycleMatchingPoly_t G x t).deriv

end RecurrenceAndDerivative

/-! ### Concrete Witness on `K₃` (`Fin 3`) -/

section FinThreeWitness

private def triangleCycle : SimpleCycle (⊤ : SimpleGraph (Fin 3)) :=
  ⟨{s(0, 1), s(0, 2), s(1, 2)}, by
    let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
      Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
          (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) Walk.nil))
    have hw : w.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩
    refine ⟨0, w, hw, fun e ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, w, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    rw [Sym2.eq_swap (a := (2 : Fin 3)) (b := 0)]
    tauto⟩

private lemma triangleCycle_edges :
    triangleCycle.edges = {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} :=
  SimpleCycle.edges_mk _ _

private lemma triangleCycle_length : triangleCycle.length = 3 := by
  rw [SimpleCycle.length_def, triangleCycle_edges]; decide

private lemma allSimpleCycles_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).allSimpleCycles = {triangleCycle} := by
  ext C
  simp only [mem_allSimpleCycles, Finset.mem_singleton, true_iff]
  apply SimpleCycle.ext
  rw [triangleCycle_edges]
  have hsub : C.edges ⊆ {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := fun e he ↦ by
    have hadj := C.edges_subset_edgeSet he
    induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> simp at hadj ⊢
  have hcard : 3 ≤ C.edges.card := C.three_le_length
  have hcard_tri : ({s((0 : Fin 3), 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))).card = 3 := by
    decide
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Explicit evaluation of `cycleMatchingPoly` on $K_3$:
$P_{K_3}(x, t) = x^3 - 6x - 2t$. -/
theorem cycleMatchingPoly_top_fin_three (x t : ℝ) :
    cycleMatchingPoly (⊤ : SimpleGraph (Fin 3)) x t = x ^ 3 - 6 * x - 2 * t := by
  rw [cycleMatchingPoly_eq_sum]
  have hpairs : validCycleMatchingPairs (⊤ : SimpleGraph (Fin 3)) =
      {(∅, ∅), ({s(0, 1)}, ∅), ({s(0, 2)}, ∅), ({s(1, 2)}, ∅), (∅, {triangleCycle})} := by
    ext ⟨M, Q⟩
    rw [mem_validCycleMatchingPairs_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hQ_sub : Q ⊆ {triangleCycle} := fun C _ ↦ by
        rw [← allSimpleCycles_top_fin_three]; exact mem_allSimpleCycles _ C
      have hM_sub : M ⊆ {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := fun e he ↦ by
        have hadj := h.isMatchingSet.1 he
        induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> simp at hadj ⊢
      have hle := h.two_mul_card_add_sum_length_le
      rw [Fintype.card_fin] at hle
      rcases Finset.subset_singleton_iff.mp hQ_sub with rfl | rfl
      · have hM_card : M.card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hM_card with h0 | h1
        · exact Or.inl ⟨Finset.card_eq_zero.mp h0, rfl⟩
        · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
          have he := hM_sub (Finset.mem_singleton_self e)
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · rw [Finset.sum_singleton, triangleCycle_length] at hle
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Finset.card_eq_zero.mp (by omega), rfl⟩)))
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isValidCycleMatchingPair_empty _
      · rw [isValidCycleMatchingPair_empty_right]; simp
      · rw [isValidCycleMatchingPair_empty_right]; simp
      · rw [isValidCycleMatchingPair_empty_right]; simp
      · simp [isValidCycleMatchingPair_iff]
  rw [hpairs]
  have hne : ∀ {a b : Finset (Sym2 (Fin 3)) × Finset (SimpleCycle (⊤ : SimpleGraph (Fin 3)))},
      a.1 ≠ b.1 ∨ a.2 ≠ b.2 → a ≠ b := fun h heq ↦ h.elim (fun h1 ↦ h1 (congrArg Prod.fst heq))
    (fun h2 ↦ h2 (congrArg Prod.snd heq))
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp [hne]),
    Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp [hne]),
    Finset.sum_singleton]
  simp [triangleCycle_length]
  ring

end FinThreeWitness

end Papers.arxiv_2610_05722
