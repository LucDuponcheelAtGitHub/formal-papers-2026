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
public import Papers.arxiv_2610_05722.ModMatchingPoly
public import Papers.arxiv_2610_05722.MatrixForest

import Papers.arxiv_2610_05722.HararySachs
import Papers.arxiv_2610_05722.ForestMatchingBijection

/-!
# Cycle-Matching Evaluation at Zero and the Spanning-Forest Identity

This module establishes the evaluation bridge at $t = 0$ between the cycle-matching polynomial
$P_G(x, t)$ and the modified matching polynomial $M_G(x)$, together with the spanning-forest
expansion of $P_G(x, 1)$ (`arXiv:2610.05722`):

1. **Evaluation at $t = 0$**: $P_G(x, 0) = M_G(x)$.
2. **Matching-determinant expansion**: $P_G(x, 1) = \sum_{N \in \mathcal{M}(G)} (-1)^{|N|}
   \det(x I - A(G - V(N)))$.
3. **Spanning-forest identity**: transformation via the weighted matrix-forest theorem and
   the matching-forest bijection into $P_G(x, 1) = \sum_{F \in \mathcal{F}(G)} \prod_{T}
   (1 + \sum_{v \in V(T)} (x - 1 - d_v))$, exact recovery $P_G(r + 1, 1) = F(G)$ for
   $r$-regular graphs, and positivity at $t = 1$ on $G$ and its induced subgraphs.

## Main declarations

- `Papers.«arxiv-2610.05722».cycleMatchingPoly_eval_zero_eq_modMatchingPoly`
- `Papers.«arxiv-2610.05722».cycleMatchingPoly_one_eq_sum_matching_det`
- `Papers.«arxiv-2610.05722».cycleMatchingPoly_one_eq_sum_spanningForest`
- `Papers.«arxiv-2610.05722».cycleMatchingPoly_add_one_one_eq_spanningForestCount`
- `Papers.«arxiv-2610.05722».cycleMatchingPoly_one_pos_of_maxDegree_le`
- `Papers.«arxiv-2610.05722».cycleMatchingPoly_induce_one_pos`

## Source correspondence

Corresponds to Section 2 of `arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`):
- **Lines 194–197**: `Papers.«arxiv-2610.05722».cycleMatchingPoly_eval_zero_eq_modMatchingPoly`.
- **Lemma `\label{lem:forest-identity}` (lines 366–471)**:
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_one_eq_sum_matching_det` (`\eqref{eq:11}`),
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_one_eq_sum_spanningForest`
  (`\eqref{eq:forest-identity}`),
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_add_one_one_eq_spanningForestCount`
  (`\eqref{eq:F-exact}`),
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_one_pos_of_maxDegree_le`,
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_induce_one_pos`.

-/

public section

namespace Papers.arxiv_2610_05722

open Matrix SimpleGraph
open scoped BigOperators _root_.Papers.arxiv_2610_05722

/-! ### 1. Bridge Between `P_G(x, 0)` and `M_G(x)` -/

section BridgeZero

/-- Evaluating the cycle-matching polynomial `P_G(x, t)` at `t = 0` yields the modified matching
polynomial `M_G(x)`. -/
theorem cycleMatchingPoly_eval_zero_eq_modMatchingPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : ℝ) : cycleMatchingPoly G x 0 = modMatchingPoly G x := by
  classical
  rw [cycleMatchingPoly_eval_zero_eq, modMatchingPoly_eq_sum_edgeMatchings]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext M; simp [isEdgeMatching_iff_isMatchingSet]

end BridgeZero

/-! ### 2. Spanning-Forest Identity -/

section ForestIdentity

private lemma card_subtype_notMem_finset {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) :
    Fintype.card {v : V | v ∉ R} = Fintype.card V - R.card := by
  rw [Fintype.card_of_subtype (Finset.univ \ R) (fun _ ↦ by simp),
    Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ]

private lemma card_subtype_ne_fin {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun _ ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_biUnion_toFinset_of_isMatchingSet {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {N : Finset (Sym2 V)} (hN : G.IsMatchingSet (N : Set (Sym2 V))) :
    (N.biUnion Sym2.toFinset).card = 2 * N.card := by
  rw [isMatchingSet_iff] at hN
  rw [Finset.card_biUnion (fun _ h₁ _ h₂ hn ↦ Finset.disjoint_left.mpr fun _ v₁ v₂ ↦
      Set.disjoint_left.mp (hN.2 h₁ h₂ hn) (Sym2.mem_toFinset.mp v₁) (Sym2.mem_toFinset.mp v₂)),
    Finset.sum_congr rfl fun e he ↦ Sym2.card_toFinset_of_not_isDiag e
      (G.not_isDiag_of_mem_edgeSet (hN.1 he)), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma validPair_induce_map_mem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (P : Set V) {M' : Finset (Sym2 P)} {Q' : Finset (SimpleCycle (G.induce P))}
    (h : IsValidCycleMatchingPair (G.induce P) M' Q') :
    let emb : P ↪ V := (Embedding.induce (G := G) P).toEmbedding
    let cycEmb : SimpleCycle (G.induce P) ↪ SimpleCycle G :=
      ⟨mapSimpleCycleEmbedding (Embedding.induce (G := G) P),
        mapSimpleCycleEmbedding_injective (Embedding.induce (G := G) P)⟩
    IsValidCycleMatchingPair G (M'.map emb.sym2Map) (Q'.map cycEmb) :=
  (isValidCycleMatchingPair_mapEmbedding_iff (Embedding.induce (G := G) P) M' Q').mpr h

private lemma validPair_induce_preimage {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (P : Set V) {M : Finset (Sym2 V)} {Q : Finset (SimpleCycle G)}
    (h : IsValidCycleMatchingPair G M Q) (hMP : ∀ v ∈ M.biUnion Sym2.toFinset, v ∈ P)
    (hQP : ∀ v ∈ Q.biUnion simpleCycleVertexFinset, v ∈ P) :
    IsValidCycleMatchingPair (G.induce P)
        (M.preimage (Embedding.induce (G := G) P).toEmbedding.sym2Map
          (Embedding.induce (G := G) P).toEmbedding.sym2Map.injective.injOn)
        (Q.preimage (mapSimpleCycleEmbedding (Embedding.induce (G := G) P))
          (mapSimpleCycleEmbedding_injective (Embedding.induce (G := G) P)).injOn) ∧
      (M.preimage (Embedding.induce (G := G) P).toEmbedding.sym2Map
          (Embedding.induce (G := G) P).toEmbedding.sym2Map.injective.injOn).map
        (Embedding.induce (G := G) P).toEmbedding.sym2Map = M ∧
      (Q.preimage (mapSimpleCycleEmbedding (Embedding.induce (G := G) P))
          (mapSimpleCycleEmbedding_injective (Embedding.induce (G := G) P)).injOn).map
        ⟨mapSimpleCycleEmbedding (Embedding.induce (G := G) P),
          mapSimpleCycleEmbedding_injective (Embedding.induce (G := G) P)⟩ = Q := by
  let emb : P ↪ V := (Embedding.induce (G := G) P).toEmbedding
  let cycEmb : SimpleCycle (G.induce P) ↪ SimpleCycle G :=
    ⟨mapSimpleCycleEmbedding (Embedding.induce (G := G) P),
      mapSimpleCycleEmbedding_injective _⟩
  let M' := M.preimage emb.sym2Map emb.sym2Map.injective.injOn
  let Q' := Q.preimage cycEmb cycEmb.injective.injOn
  have hM'_map : M'.map emb.sym2Map = M := by
    ext e; simp only [M', Finset.mem_map, Finset.mem_preimage, Function.Embedding.sym2Map_apply]
    refine ⟨fun ⟨_, he', heq⟩ ↦ heq ▸ he', fun he ↦ ?_⟩
    induction e using Sym2.ind with | _ a b =>
      exact ⟨s(⟨a, hMP a (Finset.mem_biUnion.mpr ⟨_, he, by simp⟩)⟩,
        ⟨b, hMP b (Finset.mem_biUnion.mpr ⟨_, he, by simp⟩)⟩), he, rfl⟩
  have hQ'_map : Q'.map cycEmb = Q := by
    ext C; simp only [Q', Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun ⟨_, hC', heq⟩ ↦ heq ▸ hC', fun hC ↦ ?_⟩
    have hCP : (simpleCycleVertexFinset C : Set V) ⊆ P :=
      fun v hv ↦ hQP v (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩)
    have hcoe : cycEmb ((induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩) =
        ((induceSimpleCycleEquiv G P) ((induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩)).1 :=
      SimpleCycle.ext <| by
        simp only [cycEmb, Function.Embedding.coeFn_mk, edges_mapSimpleCycleEmbedding,
          induceSimpleCycleEquiv_apply_edges]
    have heq : cycEmb ((induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩) = C := by
      rw [hcoe, (induceSimpleCycleEquiv G P).apply_symm_apply]
    refine ⟨(induceSimpleCycleEquiv G P).symm ⟨C, hCP⟩, ?_, heq⟩; rwa [heq]
  refine ⟨(isValidCycleMatchingPair_mapEmbedding_iff (Embedding.induce (G := G) P) M' Q').mp
    (by rw [hM'_map, hQ'_map]; exact h), hM'_map, hQ'_map⟩

/-- Determinant-matching expansion of `P_G(x, 1)`:
`P_G(x, 1) = ∑_{N ∈ M(G)} (-1)^{|N|} det(xI - A(G - V(N)))`. -/
theorem cycleMatchingPoly_one_eq_sum_matching_det {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    cycleMatchingPoly G x 1 = ∑ N ∈ G.matchingFinsets, (-1 : ℝ) ^ N.card *
      (x • (1 : Matrix {v : V // v ∉ N.biUnion Sym2.toFinset}
          {v : V // v ∉ N.biUnion Sym2.toFinset} ℝ) -
        (G.induce {v : V | v ∉ N.biUnion Sym2.toFinset}).adjMatrix ℝ).det := by
  classical
  have hpow2 : ∀ q ∈ validCycleMatchingPairs G,
      (-2 : ℝ) ^ (q.1.card + q.2.card) * (1 : ℝ) ^ q.2.card *
          x ^ (Fintype.card V - 2 * q.1.card - ∑ C ∈ q.2, C.length) =
        ∑ _N ∈ q.1.powerset, (-1 : ℝ) ^ q.1.card * (-2 : ℝ) ^ q.2.card *
          x ^ (Fintype.card V - 2 * q.1.card - ∑ C ∈ q.2, C.length) := fun q _ ↦ by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      one_pow, mul_one, pow_add, show (-2 : ℝ) ^ q.1.card = (2 * (-1 : ℝ)) ^ q.1.card by
        norm_num, mul_pow]; ring
  have hrhs : ∀ N ∈ G.matchingFinsets, (-1 : ℝ) ^ N.card *
        (x • (1 : Matrix {v : V // v ∉ N.biUnion Sym2.toFinset}
            {v : V // v ∉ N.biUnion Sym2.toFinset} ℝ) -
          (G.induce {v : V | v ∉ N.biUnion Sym2.toFinset}).adjMatrix ℝ).det =
      ∑ p ∈ validCycleMatchingPairs (G.induce {v : V | v ∉ N.biUnion Sym2.toFinset}),
        (-1 : ℝ) ^ (N.card + p.1.card) * (-2 : ℝ) ^ p.2.card *
          x ^ (Fintype.card {v : V | v ∉ N.biUnion Sym2.toFinset} - 2 * p.1.card -
            ∑ C ∈ p.2, C.length) := fun N _ ↦ by
    rw [det_smul_one_sub_adjMatrix_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hV : Fintype.card {v : V // v ∉ N.biUnion Sym2.toFinset} =
        Fintype.card {v : V | v ∉ N.biUnion Sym2.toFinset} := Fintype.card_congr (Equiv.refl _)
    rw [hV, show (-1 : ℝ) ^ (N.card + p.1.card) * (-2 : ℝ) ^ p.2.card = (-1 : ℝ) ^ N.card *
        ((-1 : ℝ) ^ (p.1.card + p.2.card) * (2 : ℝ) ^ p.2.card) by
      rw [pow_add, pow_add, show (-2 : ℝ) ^ p.2.card = ((-1 : ℝ) * 2) ^ p.2.card by norm_num,
        mul_pow]; ring]; ring
  rw [cycleMatchingPoly_eq_sum, Finset.sum_congr rfl hpow2, Finset.sum_congr rfl hrhs,
    ← Finset.sum_sigma (s := validCycleMatchingPairs G) (t := fun q ↦ q.1.powerset)
      (f := fun p ↦ (-1 : ℝ) ^ p.1.1.card * (-2 : ℝ) ^ p.1.2.card *
        x ^ (Fintype.card V - 2 * p.1.1.card - ∑ C ∈ p.1.2, C.length)),
    ← Finset.sum_sigma (s := G.matchingFinsets)
      (t := fun N ↦ validCycleMatchingPairs (G.induce {v : V | v ∉ N.biUnion Sym2.toFinset}))
      (f := fun p ↦ (-1 : ℝ) ^ (p.1.card + p.2.1.card) * (-2 : ℝ) ^ p.2.2.card *
        x ^ (Fintype.card {v : V | v ∉ p.1.biUnion Sym2.toFinset} - 2 * p.2.1.card -
          ∑ C ∈ p.2.2, C.length))]
  symm
  let fMap : (Σ N : Finset (Sym2 V),
      Finset (Sym2 {v : V | v ∉ N.biUnion Sym2.toFinset}) ×
        Finset (SimpleCycle (G.induce {v : V | v ∉ N.biUnion Sym2.toFinset}))) →
      (Σ _ : Finset (Sym2 V) × Finset (SimpleCycle G), Finset (Sym2 V)) := fun p ↦
    ⟨(p.1 ∪ p.2.1.map (Embedding.induce (G := G)
        {v : V | v ∉ p.1.biUnion Sym2.toFinset}).toEmbedding.sym2Map, p.2.2.map
      ⟨mapSimpleCycleEmbedding (Embedding.induce (G := G)
        {v : V | v ∉ p.1.biUnion Sym2.toFinset}),
        mapSimpleCycleEmbedding_injective _⟩), p.1⟩
  refine Finset.sum_bij (fun p _ ↦ fMap p) ?_ ?_ ?_ ?_
  · rintro ⟨N, M', Q'⟩ hmem
    obtain ⟨hN, hp⟩ := Finset.mem_sigma.mp hmem
    have hN_match := (G.mem_matchingFinsets N).mp hN
    let P : Set V := {v : V | v ∉ N.biUnion Sym2.toFinset}
    let emb : P ↪ V := (Embedding.induce (G := G) P).toEmbedding
    let cycEmb : SimpleCycle (G.induce P) ↪ SimpleCycle G :=
      ⟨mapSimpleCycleEmbedding (Embedding.induce (G := G) P),
        mapSimpleCycleEmbedding_injective _⟩
    have hmap_valid := validPair_induce_map_mem G P (mem_validCycleMatchingPairs_iff.mp hp)
    have hM_out : ∀ v ∈ (M'.map emb.sym2Map).biUnion Sym2.toFinset, v ∈ P := fun v hv ↦ by
      obtain ⟨_, he, hve⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hve); exact u.2
    have hQ_out : ∀ v ∈ (Q'.map cycEmb).biUnion simpleCycleVertexFinset, v ∈ P := fun v hv ↦ by
      obtain ⟨_, hC, hvC⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨C', _, rfl⟩ := Finset.mem_map.mp hC
      change v ∈ simpleCycleVertexFinset
        (mapSimpleCycleEmbedding (Embedding.induce (G := G) P) C') at hvC
      rw [vertexFinset_mapSimpleCycleEmbedding, Finset.mem_map] at hvC
      obtain ⟨u, _, rfl⟩ := hvC; exact u.2
    rw [isMatchingSet_iff] at hN_match
    have hM'_orig := hmap_valid.isMatchingSet; rw [isMatchingSet_iff] at hM'_orig
    refine Finset.mem_sigma.mpr ⟨mem_validCycleMatchingPairs_iff.mpr
      ((isValidCycleMatchingPair_iff _ _ _).mpr ⟨?_, hmap_valid.pairwiseDisjoint, ?_⟩),
      Finset.mem_powerset.mpr Finset.subset_union_left⟩
    · rw [Finset.coe_union, isMatchingSet_iff]
      refine ⟨Set.union_subset hN_match.1 hM'_orig.1, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
      · exact hN_match.2 he₁ he₂ hne
      · rw [Set.disjoint_left]; intro v hv₁ hv₂
        exact hM_out v (Finset.mem_biUnion.mpr ⟨e₂, he₂, Sym2.mem_toFinset.mpr hv₂⟩)
          (Finset.mem_biUnion.mpr ⟨e₁, he₁, Sym2.mem_toFinset.mpr hv₁⟩)
      · rw [Set.disjoint_left]; intro v hv₁ hv₂
        exact hM_out v (Finset.mem_biUnion.mpr ⟨e₁, he₁, Sym2.mem_toFinset.mpr hv₁⟩)
          (Finset.mem_biUnion.mpr ⟨e₂, he₂, Sym2.mem_toFinset.mpr hv₂⟩)
      · exact hM'_orig.2 he₁ he₂ hne
    · dsimp only [fMap]; rw [Finset.union_biUnion, Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_left.mpr fun v h₁ h₂ ↦ hQ_out v h₂ h₁, hmap_valid.disjoint⟩
  · rintro ⟨N₁, M₁', Q₁'⟩ _ ⟨N₂, M₂', Q₂'⟩ _ heq
    obtain rfl : N₁ = N₂ := congrArg Sigma.snd heq
    have hf := congrArg (fun x ↦ x.1.1) heq; have hs := congrArg (fun x ↦ x.1.2) heq
    dsimp only [fMap] at hf hs
    let P : Set V := {v : V | v ∉ N₁.biUnion Sym2.toFinset}
    let emb : P ↪ V := (Embedding.induce (G := G) P).toEmbedding
    have hdisj : ∀ M' : Finset (Sym2 P), Disjoint N₁ (M'.map emb.sym2Map) := fun M' ↦
      Finset.disjoint_left.mpr fun e heN heM ↦ by
        obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp heM
        induction e' using Sym2.ind with | _ a b =>
          exact a.2 (Finset.mem_biUnion.mpr ⟨_, heN, by simp [emb]⟩)
    have hMeq : M₁'.map emb.sym2Map = M₂'.map emb.sym2Map := by
      have hsdiff := congrArg (fun s ↦ s \ N₁) hf
      change (N₁ ∪ M₁'.map emb.sym2Map) \ N₁ = (N₁ ∪ M₂'.map emb.sym2Map) \ N₁ at hsdiff
      rwa [Finset.union_sdiff_cancel_left (hdisj M₁'),
        Finset.union_sdiff_cancel_left (hdisj M₂')] at hsdiff
    congr 1; exact Prod.ext (Finset.map_injective _ hMeq) (Finset.map_injective _ hs)
  · rintro ⟨⟨M, Q⟩, N⟩ hmem
    obtain ⟨hq, hNpow⟩ := Finset.mem_sigma.mp hmem
    have hq_valid := mem_validCycleMatchingPairs_iff.mp hq
    have hN_sub : N ⊆ M := Finset.mem_powerset.mp hNpow
    let P : Set V := {v : V | v ∉ N.biUnion Sym2.toFinset}
    have hMsdiff : IsValidCycleMatchingPair G (M \ N) Q :=
      (isValidCycleMatchingPair_iff _ _ _).mpr
        ⟨hq_valid.isMatchingSet.mono Finset.sdiff_subset, hq_valid.pairwiseDisjoint,
          hq_valid.disjoint.mono_left
            (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)⟩
    have hMP : ∀ v ∈ (M \ N).biUnion Sym2.toFinset, v ∈ P := fun v hv hvN ↦ by
      obtain ⟨e₁, he₁, hve₁⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨e₂, he₂, hve₂⟩ := Finset.mem_biUnion.mp hvN
      obtain ⟨he₁M, he₁N⟩ := Finset.mem_sdiff.mp he₁
      have hM_is := hq_valid.isMatchingSet; rw [isMatchingSet_iff] at hM_is
      exact Set.disjoint_left.mp (hM_is.2 he₁M (hN_sub he₂) fun h ↦ he₁N (h ▸ he₂))
        (Sym2.mem_toFinset.mp hve₁) (Sym2.mem_toFinset.mp hve₂)
    have hQP : ∀ v ∈ Q.biUnion simpleCycleVertexFinset, v ∈ P := fun v hvQ hvN ↦ by
      obtain ⟨e, heN, hve⟩ := Finset.mem_biUnion.mp hvN
      exact Finset.disjoint_left.mp hq_valid.disjoint
        (Finset.mem_biUnion.mpr ⟨e, hN_sub heN, hve⟩) hvQ
    obtain ⟨hp'_valid, hM'_map, hQ'_map⟩ := validPair_induce_preimage G P hMsdiff hMP hQP
    refine ⟨⟨N, (M \ N).preimage (Embedding.induce (G := G) P).toEmbedding.sym2Map
        (Embedding.induce (G := G) P).toEmbedding.sym2Map.injective.injOn,
        Q.preimage (mapSimpleCycleEmbedding (Embedding.induce (G := G) P))
          (mapSimpleCycleEmbedding_injective (Embedding.induce (G := G) P)).injOn⟩,
      Finset.mem_sigma.mpr ⟨(G.mem_matchingFinsets N).mpr (hq_valid.isMatchingSet.mono hN_sub),
        mem_validCycleMatchingPairs_iff.mpr hp'_valid⟩, ?_⟩
    dsimp only [fMap]; refine Sigma.ext (Prod.ext ?_ hQ'_map) (heq_of_eq rfl)
    rw [hM'_map, Finset.union_sdiff_of_subset hN_sub]
  · rintro ⟨N, M', Q'⟩ hmem
    obtain ⟨hN, _⟩ := Finset.mem_sigma.mp hmem
    have hN_match := (G.mem_matchingFinsets N).mp hN
    let P : Set V := {v : V | v ∉ N.biUnion Sym2.toFinset}
    let emb : P ↪ V := (Embedding.induce (G := G) P).toEmbedding
    let cycEmb : SimpleCycle (G.induce P) ↪ SimpleCycle G :=
      ⟨mapSimpleCycleEmbedding (Embedding.induce (G := G) P),
        mapSimpleCycleEmbedding_injective _⟩
    have hdisj : Disjoint N (M'.map emb.sym2Map) := Finset.disjoint_left.mpr fun e heN heM ↦ by
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp heM
      induction e' using Sym2.ind with | _ a b =>
        exact a.2 (Finset.mem_biUnion.mpr ⟨_, heN, by simp [emb]⟩)
    have hsum_Q : ∑ C ∈ Q'.map cycEmb, C.length = ∑ C' ∈ Q', C'.length := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun C' _ ↦
        length_mapSimpleCycleEmbedding (Embedding.induce (G := G) P) C'
    dsimp only [fMap]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hsum_Q,
      card_subtype_notMem_finset, card_biUnion_toFinset_of_isMatchingSet hN_match,
      show Fintype.card V - 2 * N.card - 2 * M'.card - ∑ C' ∈ Q', C'.length =
        Fintype.card V - 2 * (N.card + M'.card) - ∑ C' ∈ Q', C'.length by omega]

/-- **Spanning-forest identity** (for arbitrary real `x`): `P_G(x, 1)` equals the spanning-forest
expansion `∑ F, ∏ C, (1 + ∑ v ∈ V(C), (x - 1 - d_v))`. -/
theorem cycleMatchingPoly_one_eq_sum_spanningForest {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    cycleMatchingPoly G x 1 = ∑ F : SpanningForest G,
      ∏ C : F.toSimpleGraph.ConnectedComponent,
        (1 + ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ))) := by
  classical
  rw [cycleMatchingPoly_one_eq_sum_matching_det]
  let c : V → ℝ := fun v ↦ x - (G.degree v : ℝ)
  have hdet : ∀ N ∈ G.matchingFinsets, (-1 : ℝ) ^ N.card *
        (x • (1 : Matrix {v : V // v ∉ N.biUnion Sym2.toFinset}
            {v : V // v ∉ N.biUnion Sym2.toFinset} ℝ) -
          (G.induce {v : V | v ∉ N.biUnion Sym2.toFinset}).adjMatrix ℝ).det =
      ∑ F ∈ Finset.univ.filter (fun F : SpanningForest G ↦
          ∀ C : F.toSimpleGraph.ConnectedComponent,
            ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1),
        (-1 : ℝ) ^ N.card * ∏ C ∈ Finset.univ.filter (fun C : F.toSimpleGraph.ConnectedComponent ↦
            Disjoint (N.biUnion Sym2.toFinset) (F.componentFinset C)),
          ∑ v ∈ F.componentFinset C, c v := fun N _ ↦ by
    rw [← submatrix_x_smul_one_sub_adjMatrix, ← lapMatrix_add_diagonal_deg_sub,
      det_lapMatrix_add_diagonal_submatrix_eq G c (N.biUnion Sym2.toFinset), Finset.mul_sum]
  rw [Finset.sum_congr rfl hdet, ← Finset.sum_sigma (s := G.matchingFinsets)
      (t := fun N ↦ Finset.univ.filter fun F : SpanningForest G ↦
        ∀ C : F.toSimpleGraph.ConnectedComponent,
          ((N.biUnion Sym2.toFinset).filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1)
      (f := fun p ↦ (-1 : ℝ) ^ p.1.card * ∏ C ∈ Finset.univ.filter
        (fun C : p.2.toSimpleGraph.ConnectedComponent ↦
          Disjoint (p.1.biUnion Sym2.toFinset) (p.2.componentFinset C)),
        ∑ v ∈ p.2.componentFinset C, c v)]
  have hrhs_eq : (∑ F' : SpanningForest G, ∏ C' : F'.toSimpleGraph.ConnectedComponent,
          (1 + ∑ v ∈ F'.componentFinset C', (x - 1 - (G.degree v : ℝ)))) =
      ∑ p ∈ (Finset.univ : Finset (SpanningForest G)).sigma (fun F' ↦
          Finset.univ.filter (fun N : Finset (Sym2 V) ↦ N ⊆ F'.edgeFinsetClassical ∧
            ∀ C' : F'.toSimpleGraph.ConnectedComponent,
              (N.filter fun e ↦ e ∈ F'.componentEdgeFinset C').card ≤ 1)),
        ∏ C' : p.1.toSimpleGraph.ConnectedComponent, if Disjoint p.2 (p.1.componentEdgeFinset C')
          then ∑ v ∈ p.1.componentFinset C', c v else (-1 : ℝ) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun F' _ ↦ (prod_component_choices F' x).symm
  rw [hrhs_eq]
  refine Finset.sum_bij (fun ⟨N, F⟩ hmem ↦ ⟨addMatchingForest N ((G.mem_matchingFinsets N).mp
      (Finset.mem_sigma.mp hmem).1) F (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2,
      N⟩) ?_ ?_ ?_ ?_
  · rintro ⟨N, F⟩ hmem; obtain ⟨hN, hF⟩ := Finset.mem_sigma.mp hmem
    have hNm := (G.mem_matchingFinsets N).mp hN; have hFc := (Finset.mem_filter.mp hF).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ N,
      fun e heN ↦ ((addMatchingForest N hNm F hFc).mem_edgeFinsetClassical e).mpr
        (by rw [addMatchingForest_toSimpleGraph]; rw [isMatchingSet_iff] at hNm
            induction e using Sym2.ind with | _ a b =>
              exact Or.inr ⟨heN, G.not_isDiag_of_mem_edgeSet (hNm.1 heN)⟩),
      fun C' ↦ addMatchingForest_card_filter_le_one hNm F hFc C'⟩⟩
  · rintro ⟨N₁, F₁⟩ hmem₁ ⟨N₂, F₂⟩ hmem₂ heq; obtain rfl : N₁ = N₂ := congrArg Sigma.snd heq
    have hNm := (G.mem_matchingFinsets N₁).mp (Finset.mem_sigma.mp hmem₁).1
    have hFc₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem₁).2).2
    have hFc₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem₂).2).2
    have hF'_eq : (addMatchingForest N₁ hNm F₁ hFc₁).toSimpleGraph =
        (addMatchingForest N₁ hNm F₂ hFc₂).toSimpleGraph := congrArg (fun p ↦ p.1.toSimpleGraph) heq
    have hFeq : F₁ = F₂ := SpanningForest.ext (by
      rw [← deleteEdges_addMatchingForest N₁ hNm F₁ hFc₁,
        ← deleteEdges_addMatchingForest N₁ hNm F₂ hFc₂, hF'_eq])
    subst hFeq; rfl
  · rintro ⟨F', N⟩ hmem
    obtain ⟨_, hNsub, hNcomp⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2
    obtain ⟨hNm, hFc⟩ := deleteMatchingForest_valid F' hNsub hNcomp
    refine ⟨⟨N, deleteMatchingForest F' N⟩, Finset.mem_sigma.mpr
      ⟨(G.mem_matchingFinsets N).mpr hNm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFc⟩⟩, ?_⟩
    dsimp only; refine Sigma.ext (SpanningForest.ext ?_) (heq_of_eq rfl); ext u v
    simp only [addMatchingForest_toSimpleGraph, deleteMatchingForest_toSimpleGraph, sup_adj,
      deleteEdges_adj, fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h ↦ h.elim And.left fun ⟨hM, _⟩ ↦ (F'.mem_edgeFinsetClassical _).mp (hNsub hM),
      fun huv ↦ if hM : s(u, v) ∈ N then Or.inr ⟨hM, F'.toSimpleGraph.ne_of_adj huv⟩
        else Or.inl ⟨huv, hM⟩⟩
  · rintro ⟨N, F⟩ hmem; obtain ⟨hN, hF⟩ := Finset.mem_sigma.mp hmem
    have hNm := (G.mem_matchingFinsets N).mp hN; have hFc := (Finset.mem_filter.mp hF).2
    let F' := addMatchingForest N hNm F hFc
    have hNsub : N ⊆ F'.edgeFinsetClassical := fun e heN ↦ (F'.mem_edgeFinsetClassical e).mpr (by
      rw [addMatchingForest_toSimpleGraph]; rw [isMatchingSet_iff] at hNm
      induction e using Sym2.ind with | _ a b =>
        exact Or.inr ⟨heN, G.not_isDiag_of_mem_edgeSet (hNm.1 heN)⟩)
    have hNcomp := addMatchingForest_card_filter_le_one hNm F hFc
    have hF_eq : deleteMatchingForest F' N = F :=
      SpanningForest.ext ((deleteMatchingForest_toSimpleGraph F' N).trans
        (deleteEdges_addMatchingForest N hNm F hFc))
    let T' := Finset.univ.filter fun C' : F'.toSimpleGraph.ConnectedComponent ↦
      ¬ Disjoint N (F'.componentEdgeFinset C')
    let D' := Finset.univ.filter fun C' : F'.toSimpleGraph.ConnectedComponent ↦
      Disjoint N (F'.componentEdgeFinset C')
    have hprod_split : (∏ C' : F'.toSimpleGraph.ConnectedComponent,
          if Disjoint N (F'.componentEdgeFinset C') then ∑ v ∈ F'.componentFinset C', c v else -1) =
        (∏ _C' ∈ T', (-1 : ℝ)) * (∏ C' ∈ D', ∑ v ∈ F'.componentFinset C', c v) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun C' : F'.toSimpleGraph.ConnectedComponent ↦ Disjoint N (F'.componentEdgeFinset C')),
        mul_comm]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun C' hC' ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hC').2)
        (Finset.prod_congr rfl fun C' hC' ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hC').2 h)
    have hneg_pow : (-1 : ℝ) ^ N.card = ∏ _C' ∈ T', (-1 : ℝ) := by
      rw [Finset.prod_const]; congr 1
      have hpart : N = T'.biUnion fun C' ↦ N.filter fun e ↦ e ∈ F'.componentEdgeFinset C' := by
        ext e; simp only [T', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun heN ↦ ?_, fun ⟨_, _, heN, _⟩ ↦ heN⟩
        have heF' := hNsub heN
        rw [← F'.disjiUnion_componentEdgeFinset_eq, Finset.mem_disjiUnion] at heF'
        obtain ⟨C', _, heC'⟩ := heF'
        exact ⟨C', Finset.not_disjoint_iff.mpr ⟨e, heN, heC'⟩, heN, heC'⟩
      have hpd : (T' : Set F'.toSimpleGraph.ConnectedComponent).PairwiseDisjoint
          (fun C' ↦ N.filter fun e ↦ e ∈ F'.componentEdgeFinset C') := fun C₁ _ C₂ _ hne ↦
        (F'.pairwise_disjoint_componentEdgeFinset hne).mono
          (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      rw [hpart, Finset.card_biUnion hpd, Finset.sum_congr rfl (fun C' hC' ↦ by
          obtain ⟨e, heN, heC'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC').2
          exact Nat.le_antisymm (hNcomp C')
            (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heN, heC'⟩⟩)),
        Finset.sum_const, smul_eq_mul, mul_one]
    have hD_prod := prod_deleteMatchingForest_eq F' hNsub c
    rw [hprod_split, hneg_pow, ← hD_prod, ← hF_eq]

/-- For an `r`-regular graph `G`, evaluating `P_G(r + 1, 1)` recovers the number of spanning
forests `F(G)`. -/
theorem cycleMatchingPoly_add_one_one_eq_spanningForestCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    cycleMatchingPoly G ((r : ℝ) + 1) 1 = (spanningForestCount G : ℝ) := by
  classical
  rw [cycleMatchingPoly_one_eq_sum_spanningForest G ((r : ℝ) + 1), spanningForestCount_def]
  have hterm : ∀ F : SpanningForest G, (∏ C : F.toSimpleGraph.ConnectedComponent,
      (1 + ∑ v ∈ F.componentFinset C, ((r : ℝ) + 1 - 1 - (G.degree v : ℝ)))) = 1 := fun F ↦
    Finset.prod_eq_one fun C _ ↦ by
      rw [Finset.sum_eq_zero (fun v _ ↦ by rw [hreg.degree_eq v]; ring), add_zero]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Positivity of `P_G(x, 1)` whenever `1 + Δ(G) ≤ x`. -/
theorem cycleMatchingPoly_one_pos_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : ℝ} (hx : 1 + (G.maxDegree : ℝ) ≤ x) :
    0 < cycleMatchingPoly G x 1 := by
  classical
  rw [cycleMatchingPoly_one_eq_sum_spanningForest G x]
  have hterm_ge_one : ∀ F : SpanningForest G,
      1 ≤ ∏ C : F.toSimpleGraph.ConnectedComponent,
        (1 + ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ))) := fun F ↦
    Finset.prod_induction _ (fun y : ℝ ↦ 1 ≤ y) (fun _ _ ha hb ↦ by nlinarith) le_rfl
      fun C _ ↦ by
        have hsum : 0 ≤ ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ)) :=
          Finset.sum_nonneg fun v _ ↦ by
            have hdeg : (G.degree v : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree v
            linarith
        linarith
  have hle : (1 : ℝ) ≤ ∑ F : SpanningForest G, ∏ C : F.toSimpleGraph.ConnectedComponent,
      (1 + ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ))) :=
    (hterm_ge_one (SpanningForest.bot G)).trans
      (Finset.single_le_sum (fun F _ ↦ zero_le_one.trans (hterm_ge_one F))
        (Finset.mem_univ (SpanningForest.bot G)))
  linarith

/-- Positivity of `P_H(x, 1)` for every induced subgraph `H = G.induce S` of an `r`-regular graph
`G` when `r + 1 ≤ x`. -/
theorem cycleMatchingPoly_induce_one_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (S : Set V) [Fintype S] {x : ℝ} (hx : (r : ℝ) + 1 ≤ x) :
    0 < cycleMatchingPoly (G.induce S) x 1 := by
  classical
  have hΔ : (G.induce S).maxDegree ≤ r :=
    (G.induce S).maxDegree_le_of_forall_degree_le r fun v ↦ by
      calc (G.induce S).degree v = ((G.induce S).neighborFinset v).card :=
            ((G.induce S).card_neighborFinset_eq_degree v).symm
        _ ≤ (G.neighborFinset v.1).card := Finset.card_le_card_of_injOn Subtype.val
            (fun w hw ↦ (G.mem_neighborFinset _ _).mpr
              (((G.induce S).mem_neighborFinset _ _).mp hw)) (fun _ _ _ _ h ↦ Subtype.ext h)
        _ = G.degree v.1 := G.card_neighborFinset_eq_degree v.1
        _ = r := hreg.degree_eq v.1
  have hx' : 1 + ((G.induce S).maxDegree : ℝ) ≤ x := by
    have h : ((G.induce S).maxDegree : ℝ) ≤ r := by exact_mod_cast hΔ
    linarith
  exact cycleMatchingPoly_one_pos_of_maxDegree_le (G.induce S) hx'

end ForestIdentity

end Papers.arxiv_2610_05722
