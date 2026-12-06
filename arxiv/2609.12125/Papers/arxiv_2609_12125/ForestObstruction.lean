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

public import Papers.arxiv_2609_12125.Defs
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace

import PaperLib.Combinatorics.SimpleGraph.TwoCore
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The Forest Obstruction and Tree-Like Skeleton Bounds (Section 3.1)

Formalization of Section 3.1 of Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative
Lin--Lu--Yau Curvature* (`arXiv:2609.12125`), under standard Lean axioms:

* **Theorem 1.1**: If a connected locally finite graph `G` has
  `DN_LLY(G) < ∞` (or even just admits an admissible positive edge weight), then either `G ≃g C_n`
  for some `n ≥ 6` or the tree-like skeleton `𝒮(G)` is a forest.
* **Example 3.1**: The seven-vertex graph `G_6` obtained from
  `C_6` by adding a vertex `z` adjacent to two antipodal vertices `x, y` has acyclic tree-like
  skeleton `𝒮(G_6)`, yet admits no admissible positive edge weight and hence has
  `DN_LLY(G_6) = ∞`.
* **Corollary 3.2**: If `G` is connected, locally finite, not
  isomorphic to `C_n` for any `n ≥ 6`, and satisfies `DN_LLY(G) < ∞`, then every cycle of `G`
  contains an edge lying on a cycle of length `3`, `4`, or `5`; when `G` is finite,
  `|E_tl(G)| ≤ |V(G)| - 1` and `β(G) ≤ |E(G) \ E_tl(G)|`.

## Source correspondence

Corresponds to Section 1 (Theorem 1.1) and Section 3.1 (lines 638–729) of the staged source
paper (`arXiv:2609.12125`):

* `\label{thm:necessary}`: `forest_or_cycle_of_isAdmissibleWeight`,
  `forest_or_cycle_of_llyDistortion_lt_top`.
* `\label{ex:forest-not-sufficient}`, `\label{eq:G6-path-product}`: `forestNotSufficientGraph`,
  `forestNotSufficientGraph_connected`, `isAcyclic_treeLikeSkeleton_forestNotSufficientGraph`,
  `not_isAdmissibleWeight_forestNotSufficientGraph`, `llyDistortion_forestNotSufficientGraph`.
* `\label{cor:forest-consequences}`, `\label{eq:forest-consequences}`:
  `cycle_has_short_cycle_edge_of_llyDistortion_lt_top`, `ncard_edgeSet_treeLikeSkeleton_le`,
  `cyclomaticNumber_le_ncard_nonTreeLikeEdges`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. The Forest Obstruction (Theorem 1.1) -/

section ForestObstruction

private lemma eq_of_le_of_prod_eq_prod_of_pos {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf_pos : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : (∏ i ∈ s, f i) = ∏ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  classical
  intro i hi
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i hi) hne
  have hprod_pos : 0 < ∏ j ∈ s.erase i, f j :=
    Finset.prod_pos fun j hj ↦ hf_pos j (Finset.mem_of_mem_erase hj)
  have hprod_le : ∏ j ∈ s.erase i, f j ≤ ∏ j ∈ s.erase i, g j :=
    Finset.prod_le_prod₀ (fun j hj ↦ (hf_pos j (Finset.mem_of_mem_erase hj)).le)
      (fun j hj ↦ hle j (Finset.mem_of_mem_erase hj))
  have hstrict : ∏ j ∈ s, f j < ∏ j ∈ s, g j := by
    rw [← Finset.mul_prod_erase s f hi, ← Finset.mul_prod_erase s g hi]
    exact (mul_lt_mul_of_pos_right hlt hprod_pos).trans_le
      (mul_le_mul_of_nonneg_left hprod_le (lt_trans (hf_pos i hi) hlt).le)
  exact hstrict.ne heq

private lemma fin_add_one_add_one {k : ℕ} [NeZero k] (i : Fin k) : i + 1 + 1 = i + 2 := by
  rw [add_assoc]
  congr 1
  ext
  simp [Fin.val_add, Fin.coe_ofNat_eq_mod]

private lemma fin_add_two_ne {k : ℕ} [NeZero k] (hk : 6 ≤ k) (i : Fin k) : i + 2 ≠ i := by
  intro h
  have h1 := add_sub_cancel_left i (2 : Fin k)
  rw [h, sub_self] at h1
  have hv := congrArg Fin.val h1
  rw [Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_sub_one_ne_add_one {k : ℕ} [NeZero k] (hk : 6 ≤ k) (i : Fin k) :
    i - 1 ≠ i + 1 := by
  intro h
  have hi : i + 2 = i := by
    calc i + 2 = i + 1 + 1 := (fin_add_one_add_one i).symm
      _ = (i - 1) + 1 := by rw [h]
      _ = i := sub_add_cancel i 1
  exact fin_add_two_ne hk i hi

/-- **Theorem 1.1 (`\label{thm:necessary}`, admissible-weight form)**: if a connected locally
finite graph `G` admits an admissible positive edge weight, then either `G ≃g cycleGraph n` for
some `n ≥ 6` or `treeLikeSkeleton G` is acyclic. -/
theorem forest_or_cycle_of_isAdmissibleWeight {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {w : G.edgeSet → ℝ} (hw : IsAdmissibleWeight G w) :
    (∃ n ≥ 6, Nonempty (G ≃g cycleGraph n)) ∨ (treeLikeSkeleton G).IsAcyclic := by
  classical
  rw [isAdmissibleWeight_iff] at hw
  rw [or_iff_not_imp_right]
  intro hnot
  rw [not_isAcyclic_iff_exists_isCycle] at hnot
  obtain ⟨u, p, hp⟩ := hnot
  let q : G.Walk u u := p.map (Hom.ofLE (treeLikeSkeleton_le G))
  have hq : q.IsCycle := hp.map Function.injective_id
  have hq_edges : q.edges = p.edges := by
    simp [q, Walk.edges_map]
  have hp_edges_tl : ∀ e ∈ q.edges, e ∈ (treeLikeSkeleton G).edgeSet := fun e he ↦
    p.edges_subset_edgeSet (hq_edges ▸ he)
  have hk6 : 6 ≤ q.length := by
    have hne : q.edges ≠ [] := Walk.edges_eq_nil.not.mpr hq.not_nil
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil q.edges hne
    obtain ⟨x, y, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
    have htl :=
      (G.isTreeLikeEdge_iff x y).1 ((treeLikeSkeleton_adj G x y).1 (hp_edges_tl s(x, y) he))
    exact htl.2 q hq he
  let k : ℕ := q.length
  have : NeZero k := ⟨by omega⟩
  let φ : cycleGraph k ≃g q.toSubgraph.coe := hq.toSubgraphCoeIsoCycleGraph.symm
  let v : Fin k → V := fun i ↦ (φ i).1
  have hv_inj : Function.Injective v := Subtype.val_injective.comp φ.injective
  have hadj_tl : ∀ i : Fin k, G.IsTreeLikeEdge (v i) (v (i + 1)) := fun i ↦ by
    have hc : (cycleGraph k).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one (by omega) i
    have hq_sub : q.toSubgraph.Adj (v i) (v (i + 1)) := φ.map_adj_iff.2 hc
    have he_mem : s(v i, v (i + 1)) ∈ q.edges := q.mem_edges_toSubgraph.mp hq_sub
    exact (treeLikeSkeleton_adj G (v i) (v (i + 1))).1 (hp_edges_tl _ he_mem)
  have hadj_G : ∀ i : Fin k, G.Adj (v i) (v (i + 1)) := fun i ↦
    ((G.isTreeLikeEdge_iff (v i) (v (i + 1))).1 (hadj_tl i)).1
  let a : Fin k → ℝ := fun i ↦ G.edgeWeightFun w (v i) (v (i + 1))
  have ha_pos : ∀ i : Fin k, 0 < a i := fun i ↦ G.edgeWeightFun_pos hw.1 (hadj_G i)
  have hcurv : ∀ i : Fin k,
      (G.edgeWeightedDegree w (v i) - a i) *
        (G.edgeWeightedDegree w (v (i + 1)) - a i) ≤ (a i) ^ 2 := fun i ↦ by
    have h0 := hw.2 ⟨s(v i, v (i + 1)), hadj_G i⟩
    rw [G.edgeWeightedLinLuYau_mk w (hadj_G i)] at h0
    have hiff := (treeLike_curvature_nonneg_iff hw.1 (hadj_tl i)).1 h0
    simpa [a] using hiff
  have hleft : ∀ i : Fin k, a (i - 1) ≤ G.edgeWeightedDegree w (v i) - a i := fun i ↦ by
    have hi_adj : G.Adj (v i) (v (i - 1)) := by
      have h := (hadj_G (i - 1)).symm
      rwa [sub_add_cancel] at h
    have hne : v (i - 1) ≠ v (i + 1) := hv_inj.ne (fin_sub_one_ne_add_one hk6 i)
    have hmem : v (i - 1) ∈ (G.neighborFinset (v i)).erase (v (i + 1)) :=
      Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset (v i) (v (i - 1))).mpr hi_adj⟩
    rw [edgeWeightedDegree_def,
      ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset (v i) (v (i + 1))).mpr (hadj_G i))]
    have ha_i : a i = G.edgeWeightFun w (v i) (v (i + 1)) := rfl
    have hwt : a (i - 1) = G.edgeWeightFun w (v i) (v (i - 1)) := by
      dsimp only [a]
      rw [G.edgeWeightFun_symm w (v i) (v (i - 1)), sub_add_cancel]
    rw [← ha_i, add_sub_cancel_left, hwt]
    exact Finset.single_le_sum (fun z _ ↦ G.edgeWeightFun_nonneg hw.1 (v i) z) hmem
  have hright : ∀ i : Fin k, a (i + 1) ≤ G.edgeWeightedDegree w (v (i + 1)) - a i := fun i ↦ by
    have hi_adj : G.Adj (v (i + 1)) (v (i + 2)) := by
      have h := hadj_G (i + 1)
      rwa [fin_add_one_add_one i] at h
    have hne : v (i + 2) ≠ v i := hv_inj.ne (fin_add_two_ne hk6 i)
    have hmem : v (i + 2) ∈ (G.neighborFinset (v (i + 1))).erase (v i) :=
      Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset (v (i + 1)) (v (i + 2))).mpr hi_adj⟩
    rw [edgeWeightedDegree_def,
      ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset (v (i + 1)) (v i)).mpr (hadj_G i).symm)]
    have hsym : G.edgeWeightFun w (v (i + 1)) (v i) = a i := G.edgeWeightFun_symm w _ _
    rw [hsym, add_sub_cancel_left]
    have hwt : a (i + 1) = G.edgeWeightFun w (v (i + 1)) (v (i + 2)) := by
      dsimp only [a]
      rw [fin_add_one_add_one i]
    rw [hwt]
    exact Finset.single_le_sum (fun z _ ↦ G.edgeWeightFun_nonneg hw.1 (v (i + 1)) z) hmem
  have hmul_le : ∀ i : Fin k, a (i - 1) * a (i + 1) ≤ (a i) ^ 2 := fun i ↦
    (mul_le_mul (hleft i) (hright i) (ha_pos (i + 1)).le
      (le_trans (ha_pos (i - 1)).le (hleft i))).trans (hcurv i)
  have hprod_eq : (∏ i : Fin k, a (i - 1) * a (i + 1)) = ∏ i : Fin k, (a i) ^ 2 := by
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ i : Fin k, a (i - 1)) = ∏ i : Fin k, a i := by
      simpa [sub_eq_add_neg] using Equiv.prod_comp (Equiv.addRight (-1 : Fin k)) a
    have h2 : (∏ i : Fin k, a (i + 1)) = ∏ i : Fin k, a i :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin k)) a
    rw [h1, h2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (sq (a i)).symm
  have hterm_eq : ∀ i : Fin k, a (i - 1) * a (i + 1) = (a i) ^ 2 := fun i ↦
    eq_of_le_of_prod_eq_prod_of_pos (fun j _ ↦ mul_pos (ha_pos (j - 1)) (ha_pos (j + 1)))
      (fun j _ ↦ hmul_le j) hprod_eq i (Finset.mem_univ i)
  have hdeg_eq : ∀ i : Fin k, G.edgeWeightedDegree w (v i) - a i = a (i - 1) := fun i ↦ by
    have hA := hleft i
    have hB := hright i
    have hC := hcurv i
    have hD := hterm_eq i
    have hp1 := ha_pos (i - 1)
    have hp2 := ha_pos (i + 1)
    nlinarith
  have hnbr : ∀ i : Fin k, ∀ z : V, G.Adj (v i) z ↔ z = v (i - 1) ∨ z = v (i + 1) := by
    intro i z
    constructor
    · intro hiz
      by_contra hnot_pair
      push Not at hnot_pair
      have hmem1 : z ∈ (G.neighborFinset (v i)).erase (v (i + 1)) :=
        Finset.mem_erase.mpr ⟨hnot_pair.2, (G.mem_neighborFinset (v i) z).mpr hiz⟩
      have hmem2 : z ∈ ((G.neighborFinset (v i)).erase (v (i + 1))).erase (v (i - 1)) :=
        Finset.mem_erase.mpr ⟨hnot_pair.1, hmem1⟩
      have hi_adj : G.Adj (v i) (v (i - 1)) := by
        have h := (hadj_G (i - 1)).symm; rwa [sub_add_cancel] at h
      have hne : v (i - 1) ≠ v (i + 1) := hv_inj.ne (fin_sub_one_ne_add_one hk6 i)
      have hmem_prev : v (i - 1) ∈ (G.neighborFinset (v i)).erase (v (i + 1)) :=
        Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset (v i) (v (i - 1))).mpr hi_adj⟩
      have hsum_zero :
          ∑ u ∈ ((G.neighborFinset (v i)).erase (v (i + 1))).erase (v (i - 1)),
            G.edgeWeightFun w (v i) u = 0 := by
        have h1 : G.edgeWeightedDegree w (v i) - a i =
            ∑ u ∈ (G.neighborFinset (v i)).erase (v (i + 1)), G.edgeWeightFun w (v i) u := by
          rw [edgeWeightedDegree_def,
            ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset (v i) (v (i + 1))).mpr (hadj_G i))]
          dsimp only [a]; rw [add_sub_cancel_left]
        rw [hdeg_eq i, ← Finset.add_sum_erase _ _ hmem_prev] at h1
        have hwt : a (i - 1) = G.edgeWeightFun w (v i) (v (i - 1)) := by
          dsimp only [a]; rw [G.edgeWeightFun_symm w (v i) (v (i - 1)), sub_add_cancel]
        linarith
      have hz_zero : G.edgeWeightFun w (v i) z ≤ 0 := by
        have hle := Finset.single_le_sum (fun u _ ↦ G.edgeWeightFun_nonneg hw.1 (v i) u) hmem2
        linarith
      exact (G.edgeWeightFun_pos hw.1 hiz).not_ge hz_zero
    · rintro (rfl | rfl)
      · have h := (hadj_G (i - 1)).symm; rwa [sub_add_cancel] at h
      · exact hadj_G i
  have hv_surj : Function.Surjective v := by
    intro x
    obtain ⟨r⟩ := hG (v 0) x
    suffices ∀ {a b : V}, G.Walk a b → a ∈ Set.range v → b ∈ Set.range v from
      this r ⟨0, rfl⟩
    intro a b w_ab
    induction w_ab with
    | nil => exact id
    | @cons c d e hcd _ ih =>
      rintro ⟨i, rfl⟩
      rcases (hnbr i d).1 hcd with rfl | rfl
      · exact ih ⟨i - 1, rfl⟩
      · exact ih ⟨i + 1, rfl⟩
  let eqv : Fin k ≃ V := Equiv.ofBijective v ⟨hv_inj, hv_surj⟩
  refine ⟨k, hk6, ⟨{ toEquiv := eqv.symm, map_rel_iff' := ?_ }⟩⟩
  intro x y
  obtain ⟨i, rfl⟩ := eqv.surjective x
  obtain ⟨j, rfl⟩ := eqv.surjective y
  simp only [Equiv.symm_apply_apply]
  change (cycleGraph k).Adj i j ↔ G.Adj (v i) (v j)
  rw [hnbr i (v j)]
  constructor
  · intro hij
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by rw [add_sub_cancel_right])
  · rintro (hj | hj)
    · have hj'' : j = i - 1 := hv_inj hj
      rw [hj'']
      have hcyc := (TauCeti.cycleGraph_adj_add_one (by omega) (i - 1)).symm
      rwa [sub_add_cancel] at hcyc
    · have hj'' : j = i + 1 := hv_inj hj
      rw [hj'']
      exact TauCeti.cycleGraph_adj_add_one (by omega) i

/-- **Theorem 1.1**: if a connected locally finite graph `G` has
`DN_LLY(G) < ∞`, then either `G ≃g cycleGraph n` for some `n ≥ 6` or `treeLikeSkeleton G` is
acyclic. -/
theorem forest_or_cycle_of_llyDistortion_lt_top {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hfin : llyDistortion G < ⊤) :
    (∃ n ≥ 6, Nonempty (G ≃g cycleGraph n)) ∨ (treeLikeSkeleton G).IsAcyclic := by
  obtain ⟨w, hw, _⟩ := llyDistortion_lt_top_iff.1 hfin
  exact forest_or_cycle_of_isAdmissibleWeight hG hw

end ForestObstruction

/-! ### 2. Counterexample to Sufficiency of the Forest Condition (Example 3.1) -/

section ForestNotSufficient

/-- The seven-vertex graph `G_6` from Example 3.1: the
`6`-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` together with vertex `6` adjacent to `0` and `5`. -/
def forestNotSufficientGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(0, 6) ∨ s(u, v) = s(5, 6)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

lemma forestNotSufficientGraph_def (u v : Fin 7) :
    forestNotSufficientGraph.Adj u v =
      (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
        s(u, v) = s(4, 5) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(0, 6) ∨ s(u, v) = s(5, 6)) := by
  rfl

@[simp, grind =]
lemma forestNotSufficientGraph_adj (u v : Fin 7) :
    forestNotSufficientGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
        s(u, v) = s(4, 5) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(0, 6) ∨ s(u, v) = s(5, 6) :=
  Iff.rfl

instance instDecidableRelForestNotSufficientGraphAdj :
    DecidableRel forestNotSufficientGraph.Adj := fun u v ↦
  decidable_of_iff' _ (forestNotSufficientGraph_adj u v)

/-- The graph `forestNotSufficientGraph` is connected. -/
theorem forestNotSufficientGraph_connected : forestNotSufficientGraph.Connected := by
  have hreach : ∀ v : Fin 7, forestNotSufficientGraph.Reachable 0 v := by
    intro v
    have h01 : forestNotSufficientGraph.Adj 0 1 := by decide
    have h12 : forestNotSufficientGraph.Adj 1 2 := by decide
    have h23 : forestNotSufficientGraph.Adj 2 3 := by decide
    have h34 : forestNotSufficientGraph.Adj 3 4 := by decide
    have h45 : forestNotSufficientGraph.Adj 4 5 := by decide
    have h06 : forestNotSufficientGraph.Adj 0 6 := by decide
    fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
    · exact (((h01.reachable.trans h12.reachable).trans h23.reachable).trans
        h34.reachable).trans h45.reachable
    · exact h06.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma fns_triangle_isCycle :
    let h05 : forestNotSufficientGraph.Adj 0 5 := by decide
    let h56 : forestNotSufficientGraph.Adj 5 6 := by decide
    let h60 : forestNotSufficientGraph.Adj 6 0 := by decide
    (Walk.cons h05 (Walk.cons h56 (Walk.cons h60 Walk.nil))).IsCycle := by
  intro h05 h56 h60
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def]; decide
  · decide
  · decide

/-- The tree-like skeleton of `forestNotSufficientGraph` is acyclic (a forest). -/
theorem isAcyclic_treeLikeSkeleton_forestNotSufficientGraph :
    (treeLikeSkeleton forestNotSufficientGraph).IsAcyclic := by
  have hle : treeLikeSkeleton forestNotSufficientGraph ≤ pathGraph 7 := by
    intro u v huv
    have htl := (forestNotSufficientGraph.isTreeLikeEdge_iff u v).1
      ((treeLikeSkeleton_adj _ u v).1 huv)
    have h05 : forestNotSufficientGraph.Adj 0 5 := by decide
    have h56 : forestNotSufficientGraph.Adj 5 6 := by decide
    have h60 : forestNotSufficientGraph.Adj 6 0 := by decide
    let c3 : forestNotSufficientGraph.Walk 0 0 :=
      Walk.cons h05 (Walk.cons h56 (Walk.cons h60 Walk.nil))
    have hc3 : c3.IsCycle := fns_triangle_isCycle
    have hnot_tri : s(u, v) ≠ s(0, 5) ∧ s(u, v) ≠ s(0, 6) ∧ s(u, v) ≠ s(5, 6) := by
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hlen := htl.2 c3 hc3 (heq ▸ by simp [c3])
        simp [c3] at hlen
      · have hlen := htl.2 c3 hc3 (heq ▸ by simp [c3, Sym2.eq_swap])
        simp [c3] at hlen
      · have hlen := htl.2 c3 hc3 (heq ▸ by simp [c3])
        simp [c3] at hlen
    have hadj := (forestNotSufficientGraph_adj u v).1 htl.1
    rw [pathGraph_adj]
    have hpath : ∀ a b : Fin 7,
        (s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨
          s(a, b) = s(3, 4) ∨ s(a, b) = s(4, 5)) →
        (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by decide
    rcases hadj with h | h | h | h | h | h | h | h
    · exact hpath u v (Or.inl h)
    · exact hpath u v (Or.inr (Or.inl h))
    · exact hpath u v (Or.inr (Or.inr (Or.inl h)))
    · exact hpath u v (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact hpath u v (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact (hnot_tri.1 h).elim
    · exact (hnot_tri.2.1 h).elim
    · exact (hnot_tri.2.2 h).elim
  exact (isTree_pathGraph_add_one 6).isAcyclic.anti hle

private lemma cycle_mem_pair_of_adj_subset {V : Type*} {G : SimpleGraph V}
    {u x a b : V} {p : G.Walk u u} (hp : p.IsCycle) (hx : x ∈ p.support)
    (hsub : ∀ z, G.Adj x z → z = a ∨ z = b) : a ∈ p.support ∧ b ∈ p.support := by
  classical
  let q := p.rotate x hx
  have hq : q.IsCycle := hp.rotate hx
  have hy₁_adj : G.Adj x q.snd := q.adj_snd hq.not_nil
  have hy₂_adj : G.Adj x q.penultimate := (q.adj_penultimate hq.not_nil).symm
  have hne : q.snd ≠ q.penultimate := hq.snd_ne_penultimate
  have hy₁_mem : q.snd ∈ p.support :=
    (p.mem_support_rotate_iff x hx).1 (q.getVert_mem_support 1)
  have hy₂_mem : q.penultimate ∈ p.support :=
    (p.mem_support_rotate_iff x hx).1 (q.getVert_mem_support (q.length - 1))
  rcases hsub q.snd hy₁_adj with h1 | h1 <;> rcases hsub q.penultimate hy₂_adj with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · exact ⟨h1 ▸ hy₁_mem, h2 ▸ hy₂_mem⟩
  · exact ⟨h2 ▸ hy₂_mem, h1 ▸ hy₁_mem⟩
  · exact (hne (h1.trans h2.symm)).elim

private lemma fns_path_isTreeLike {i : Fin 7} (hi : i.val < 5) :
    forestNotSufficientGraph.IsTreeLikeEdge i (i + 1) := by
  have hadj : forestNotSufficientGraph.Adj i (i + 1) := by
    fin_cases i <;> simp_all
  rw [forestNotSufficientGraph.isTreeLikeEdge_iff]
  refine ⟨hadj, fun u p hp hmem ↦ ?_⟩
  have hmem_i : i ∈ p.support := by
    simpa using Walk.fst_mem_support_of_mem_edges p hmem
  have hmem_succ : i + 1 ∈ p.support := by
    rw [Sym2.eq_swap] at hmem
    simpa using Walk.fst_mem_support_of_mem_edges p hmem
  have h1_mem : (1 : Fin 7) ∈ p.support ∨ (2 : Fin 7) ∈ p.support ∨
      (3 : Fin 7) ∈ p.support ∨ (4 : Fin 7) ∈ p.support := by
    fin_cases i <;> simp_all
  have hn1 : ∀ z, forestNotSufficientGraph.Adj 1 z → z = 0 ∨ z = 2 := by decide
  have hn2 : ∀ z, forestNotSufficientGraph.Adj 2 z → z = 1 ∨ z = 3 := by decide
  have hn3 : ∀ z, forestNotSufficientGraph.Adj 3 z → z = 2 ∨ z = 4 := by decide
  have hn4 : ∀ z, forestNotSufficientGraph.Adj 4 z → z = 3 ∨ z = 5 := by decide
  have h2_mem : (2 : Fin 7) ∈ p.support := by
    rcases h1_mem with h1 | h2 | h3 | h4
    · exact (cycle_mem_pair_of_adj_subset hp h1 hn1).2
    · exact h2
    · exact (cycle_mem_pair_of_adj_subset hp h3 hn3).1
    · exact (cycle_mem_pair_of_adj_subset hp (cycle_mem_pair_of_adj_subset hp h4 hn4).1 hn3).1
  have h1_mem' : (1 : Fin 7) ∈ p.support := (cycle_mem_pair_of_adj_subset hp h2_mem hn2).1
  have h3_mem' : (3 : Fin 7) ∈ p.support := (cycle_mem_pair_of_adj_subset hp h2_mem hn2).2
  have h0_mem' : (0 : Fin 7) ∈ p.support := (cycle_mem_pair_of_adj_subset hp h1_mem' hn1).1
  have h4_mem' : (4 : Fin 7) ∈ p.support := (cycle_mem_pair_of_adj_subset hp h3_mem' hn3).2
  have h5_mem' : (5 : Fin 7) ∈ p.support := (cycle_mem_pair_of_adj_subset hp h4_mem' hn4).2
  have htail : ∀ v ∈ p.support, v ∈ p.support.tail := fun v hv ↦ by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ q =>
      simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hv ⊢
      rcases hv with rfl | ht
      · exact Walk.end_mem_support q
      · exact ht
  have hsub : ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) ⊆ p.support.tail.toFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [List.mem_toFinset]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [htail 0 h0_mem', htail 1 h1_mem', htail 2 h2_mem,
      htail 3 h3_mem', htail 4 h4_mem', htail 5 h5_mem']
  calc
    6 = ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)).card := by decide
    _ ≤ p.support.tail.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.support.tail.length := List.toFinset_card_le _
    _ = p.length := by simp

private noncomputable def fnsPotential : Fin 7 → ℝ
  | 0 => 0
  | 1 => -1
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | 6 => 1 / 2

/-- No admissible positive edge weight exists on `forestNotSufficientGraph`. -/
theorem not_isAdmissibleWeight_forestNotSufficientGraph
    (w : forestNotSufficientGraph.edgeSet → ℝ) :
    ¬ IsAdmissibleWeight forestNotSufficientGraph w := by
  intro hw
  rw [isAdmissibleWeight_iff] at hw
  let G := forestNotSufficientGraph
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h23 : G.Adj 2 3 := by decide
  have h34 : G.Adj 3 4 := by decide
  have h45 : G.Adj 4 5 := by decide
  have h05 : G.Adj 0 5 := by decide
  have h06 : G.Adj 0 6 := by decide
  have h56 : G.Adj 5 6 := by decide
  let a₁ := G.edgeWeightFun w 0 1
  let a₂ := G.edgeWeightFun w 1 2
  let a₃ := G.edgeWeightFun w 2 3
  let a₄ := G.edgeWeightFun w 3 4
  let a₅ := G.edgeWeightFun w 4 5
  let r := G.edgeWeightFun w 0 5
  let p := G.edgeWeightFun w 0 6
  let q := G.edgeWeightFun w 5 6
  have ha₁ : 0 < a₁ := G.edgeWeightFun_pos hw.1 h01
  have ha₂ : 0 < a₂ := G.edgeWeightFun_pos hw.1 h12
  have ha₃ : 0 < a₃ := G.edgeWeightFun_pos hw.1 h23
  have ha₄ : 0 < a₄ := G.edgeWeightFun_pos hw.1 h34
  have ha₅ : 0 < a₅ := G.edgeWeightFun_pos hw.1 h45
  have hr : 0 < r := G.edgeWeightFun_pos hw.1 h05
  have hp : 0 < p := G.edgeWeightFun_pos hw.1 h06
  have hq : 0 < q := G.edgeWeightFun_pos hw.1 h56
  have hn0 : G.neighborFinset 0 = {1, 5, 6} := by ext z; fin_cases z <;> decide
  have hn1 : G.neighborFinset 1 = {0, 2} := by ext z; fin_cases z <;> decide
  have hn2 : G.neighborFinset 2 = {1, 3} := by ext z; fin_cases z <;> decide
  have hn3 : G.neighborFinset 3 = {2, 4} := by ext z; fin_cases z <;> decide
  have hn4 : G.neighborFinset 4 = {3, 5} := by ext z; fin_cases z <;> decide
  have hn5 : G.neighborFinset 5 = {0, 4, 6} := by ext z; fin_cases z <;> decide
  have hd0 : G.edgeWeightedDegree w 0 = a₁ + r + p := by
    rw [edgeWeightedDegree_def, hn0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only [a₁, r, p]; ring
  have hd1 : G.edgeWeightedDegree w 1 = a₁ + a₂ := by
    rw [edgeWeightedDegree_def, hn1, Finset.sum_insert (by decide), Finset.sum_singleton,
      G.edgeWeightFun_symm w 1 0]
  have hd2 : G.edgeWeightedDegree w 2 = a₂ + a₃ := by
    rw [edgeWeightedDegree_def, hn2, Finset.sum_insert (by decide), Finset.sum_singleton,
      G.edgeWeightFun_symm w 2 1]
  have hd3 : G.edgeWeightedDegree w 3 = a₃ + a₄ := by
    rw [edgeWeightedDegree_def, hn3, Finset.sum_insert (by decide), Finset.sum_singleton,
      G.edgeWeightFun_symm w 3 2]
  have hd4 : G.edgeWeightedDegree w 4 = a₄ + a₅ := by
    rw [edgeWeightedDegree_def, hn4, Finset.sum_insert (by decide), Finset.sum_singleton,
      G.edgeWeightFun_symm w 4 3]
  have hd5 : G.edgeWeightedDegree w 5 = a₅ + r + q := by
    rw [edgeWeightedDegree_def, hn5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, G.edgeWeightFun_symm w 5 0, G.edgeWeightFun_symm w 5 4]
    dsimp only [a₅, r, q]; ring
  have hk_tl (i : Fin 7) (hi : i.val < 5) (hadj : G.Adj i (i + 1)) :
      (G.edgeWeightedDegree w i - G.edgeWeightFun w i (i + 1)) *
        (G.edgeWeightedDegree w (i + 1) - G.edgeWeightFun w i (i + 1)) ≤
        (G.edgeWeightFun w i (i + 1)) ^ 2 := by
    have h0 := hw.2 ⟨s(i, i + 1), hadj⟩
    rw [G.edgeWeightedLinLuYau_mk w hadj] at h0
    exact (treeLike_curvature_nonneg_iff hw.1 (fns_path_isTreeLike hi)).1 h0
  have hc01 : (r + p) * a₂ ≤ a₁ ^ 2 := by
    have h := hk_tl 0 (by decide) h01
    change (G.edgeWeightedDegree w 0 - a₁) * (G.edgeWeightedDegree w 1 - a₁) ≤ a₁ ^ 2 at h
    rw [hd0, hd1] at h; linarith
  have hc12 : a₁ * a₃ ≤ a₂ ^ 2 := by
    have h := hk_tl 1 (by decide) h12
    change (G.edgeWeightedDegree w 1 - a₂) * (G.edgeWeightedDegree w 2 - a₂) ≤ a₂ ^ 2 at h
    rw [hd1, hd2] at h; linarith
  have hc23 : a₂ * a₄ ≤ a₃ ^ 2 := by
    have h := hk_tl 2 (by decide) h23
    change (G.edgeWeightedDegree w 2 - a₃) * (G.edgeWeightedDegree w 3 - a₃) ≤ a₃ ^ 2 at h
    rw [hd2, hd3] at h; linarith
  have hc34 : a₃ * a₅ ≤ a₄ ^ 2 := by
    have h := hk_tl 3 (by decide) h34
    change (G.edgeWeightedDegree w 3 - a₄) * (G.edgeWeightedDegree w 4 - a₄) ≤ a₄ ^ 2 at h
    rw [hd3, hd4] at h; linarith
  have hc45 : a₄ * (r + q) ≤ a₅ ^ 2 := by
    have h := hk_tl 4 (by decide) h45
    change (G.edgeWeightedDegree w 4 - a₅) * (G.edgeWeightedDegree w 5 - a₅) ≤ a₅ ^ 2 at h
    rw [hd4, hd5] at h; linarith
  have hprod :
      (r + p) * a₂ * (a₁ * a₃) * (a₂ * a₄) * (a₃ * a₅) * (a₄ * (r + q)) ≤
        a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * a₄ ^ 2 * a₅ ^ 2 := by
    have h12' := mul_le_mul hc01 hc12 (mul_pos ha₁ ha₃).le (sq_nonneg a₁)
    have h123 := mul_le_mul h12' hc23 (mul_pos ha₂ ha₄).le
      (mul_nonneg (sq_nonneg a₁) (sq_nonneg a₂))
    have h1234 := mul_le_mul h123 hc34 (mul_pos ha₃ ha₅).le
      (mul_nonneg (mul_nonneg (sq_nonneg a₁) (sq_nonneg a₂)) (sq_nonneg a₃))
    exact mul_le_mul h1234 hc45 (mul_pos ha₄ (add_pos hr hq)).le
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a₁) (sq_nonneg a₂)) (sq_nonneg a₃))
        (sq_nonneg a₄))
  have hfactor : 0 < a₁ * a₂ ^ 2 * a₃ ^ 2 * a₄ ^ 2 * a₅ := by positivity
  have hpath_prod : (r + p) * (r + q) ≤ a₁ * a₅ := by
    refine le_of_mul_le_mul_left ?_ hfactor
    calc
      a₁ * a₂ ^ 2 * a₃ ^ 2 * a₄ ^ 2 * a₅ * ((r + p) * (r + q)) =
          (r + p) * a₂ * (a₁ * a₃) * (a₂ * a₄) * (a₃ * a₅) * (a₄ * (r + q)) := by ring
      _ ≤ a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * a₄ ^ 2 * a₅ ^ 2 := hprod
      _ = a₁ * a₂ ^ 2 * a₃ ^ 2 * a₄ ^ 2 * a₅ * (a₁ * a₅) := by ring
  have hlip : ∀ a b : Fin 7, G.Adj a b → |fnsPotential a - fnsPotential b| ≤ 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact False.elim (by revert hab; decide)
      | norm_num [fnsPotential]
  have hdiff : fnsPotential 5 - fnsPotential 0 = 1 := by norm_num [fnsPotential]
  have h05_nonneg : 0 ≤ G.weightedLinLuYau w 0 5 := by
    simpa [G.edgeWeightedLinLuYau_mk w h05] using hw.2 ⟨s(0, 5), h05⟩
  have hdual := h05_nonneg.trans (G.weightedLinLuYau_le_of_potential hw.1 h05 hlip hdiff)
  have hL0 : G.normWeightedLaplacian w fnsPotential 0 = (-a₁ + r + p / 2) / (a₁ + r + p) := by
    rw [normWeightedLaplacian_def, hn0, hd0, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [fnsPotential]
    dsimp only [a₁, r, p]
    ring
  have hL5 : G.normWeightedLaplacian w fnsPotential 5 = (-r + a₅ - q / 2) / (a₅ + r + q) := by
    rw [normWeightedLaplacian_def, hn5, hd5, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      G.edgeWeightFun_symm w 5 0, G.edgeWeightFun_symm w 5 4]
    norm_num [fnsPotential]
    dsimp only [a₅, r, q]
    ring
  rw [hL0, hL5] at hdual
  have hd0_pos : 0 < a₁ + r + p := by positivity
  have hd5_pos : 0 < a₅ + r + q := by positivity
  have hmul_dual := mul_nonneg hdual (mul_pos two_pos (mul_pos hd0_pos hd5_pos)).le
  have hcleared :
      0 ≤ 4 * r ^ 2 + 3 * r * (p + q) + 2 * p * q - 4 * a₁ * a₅ - a₁ * q - a₅ * p := by
    have heq :
        ((-a₁ + r + p / 2) / (a₁ + r + p) - (-r + a₅ - q / 2) / (a₅ + r + q)) *
          (2 * ((a₁ + r + p) * (a₅ + r + q))) =
        4 * r ^ 2 + 3 * r * (p + q) + 2 * p * q - 4 * a₁ * a₅ - a₁ * q - a₅ * p := by
      field_simp [hd0_pos.ne', hd5_pos.ne']; ring
    linarith
  nlinarith

/-- The Lin–Lu–Yau curvature-distortion number of `forestNotSufficientGraph` is `⊤`. -/
theorem llyDistortion_forestNotSufficientGraph :
    llyDistortion forestNotSufficientGraph = ⊤ := by
  by_contra hne
  have hlt : llyDistortion forestNotSufficientGraph < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨w, hw, _⟩ := llyDistortion_lt_top_iff.1 hlt
  exact not_isAdmissibleWeight_forestNotSufficientGraph w hw

end ForestNotSufficient

/-! ### 3. Consequences of the Forest Obstruction (Corollary 3.2) -/

section ForestCorollaries

private def liftWalkToSubgraph {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {a b : V} (w : G.Walk a b), (∀ e ∈ w.edges, e ∈ H.edgeSet) → H.Walk a b
  | _, _, .nil, _ => .nil
  | a, _, @Walk.cons _ _ _ v _ hab r, hw =>
    have habH : H.Adj a v := hw s(a, v) (by simp)
    .cons habH (liftWalkToSubgraph hle r fun e he ↦ hw e (by simp [he]))

private lemma map_liftWalkToSubgraph {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {a b : V} (w : G.Walk a b) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet),
      (liftWalkToSubgraph hle w hw).map (Hom.ofLE hle) = w
  | _, _, .nil, _ => rfl
  | a, _, @Walk.cons _ _ _ v _ hab r, hw => by
    change Walk.cons hab ((liftWalkToSubgraph hle r _).map (Hom.ofLE hle)) = Walk.cons hab r
    rw [map_liftWalkToSubgraph hle r]

private lemma isCycle_liftWalkToSubgraph {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hmem : ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    (liftWalkToSubgraph hle c hmem).IsCycle := by
  let c' := liftWalkToSubgraph hle c hmem
  have hmap : c'.map (Hom.ofLE hle) = c := map_liftWalkToSubgraph hle c hmem
  rw [Walk.isCycle_def] at hc ⊢
  refine ⟨?_, ?_, ?_⟩
  · have htr := hc.1
    rw [Walk.isTrail_def] at htr ⊢
    rwa [← hmap, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id] at htr
  · exact fun h0 ↦ hc.2.1 (by rw [← hmap, show c' = Walk.nil from h0, Walk.map_nil])
  · have hnod := hc.2.2
    rwa [← hmap, Walk.support_map, Hom.coe_ofLE, List.map_id] at hnod

/-- **Corollary 3.2 (`\label{cor:forest-consequences}`, Part 1)**: if `G` is connected, locally
finite, not isomorphic to `cycleGraph n` for any `n ≥ 6`, and satisfies `DN_LLY(G) < ∞`, then
every cycle of `G` contains an edge lying on a cycle of length `3`, `4`, or `5`. -/
theorem cycle_has_short_cycle_edge_of_llyDistortion_lt_top {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (hfin : llyDistortion G < ⊤)
    (hnotcyc : ∀ n ≥ 6, IsEmpty (G ≃g cycleGraph n)) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    ∃ e ∈ c.edges, ∃ v : V, ∃ q : G.Walk v v,
      q.IsCycle ∧ e ∈ q.edges ∧ (q.length = 3 ∨ q.length = 4 ∨ q.length = 5) := by
  have hacyc : (treeLikeSkeleton G).IsAcyclic := by
    rcases forest_or_cycle_of_llyDistortion_lt_top hG hfin with ⟨n, hn, ⟨iso⟩⟩ | h
    · exact ((hnotcyc n hn).false iso).elim
    · exact h
  have hnot_all : ¬ ∀ e ∈ c.edges, e ∈ (treeLikeSkeleton G).edgeSet := fun hall ↦
    hacyc (liftWalkToSubgraph (treeLikeSkeleton_le G) c hall)
      (isCycle_liftWalkToSubgraph (treeLikeSkeleton_le G) hc hall)
  push Not at hnot_all
  obtain ⟨e, he_mem, he_not_tl⟩ := hnot_all
  obtain ⟨x, y, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
  have hxy : G.Adj x y := c.edges_subset_edgeSet he_mem
  have hnot_tl : ¬ G.IsTreeLikeEdge x y := fun htl ↦
    he_not_tl ((treeLikeSkeleton_adj G x y).2 htl)
  rw [G.isTreeLikeEdge_iff_no_short_cycle x y] at hnot_tl
  push Not at hnot_tl
  obtain ⟨v, q, hq, hqm, hlen⟩ := hnot_tl hxy
  exact ⟨s(x, y), he_mem, v, q, hq, hqm, by omega⟩

/-- **Corollary 3.2 (`\label{eq:forest-consequences}`, Part 2a)**: for a finite connected graph
`G` not isomorphic to `cycleGraph n` (`n ≥ 6`) with `DN_LLY(G) < ∞`,
`|E_tl(G)| ≤ |V(G)| - 1`. -/
theorem ncard_edgeSet_treeLikeSkeleton_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (hfin : llyDistortion G < ⊤)
    (hnotcyc : ∀ n ≥ 6, IsEmpty (G ≃g cycleGraph n)) :
    (treeLikeSkeleton G).edgeSet.ncard ≤ Fintype.card V - 1 := by
  classical
  have hacyc : (treeLikeSkeleton G).IsAcyclic := by
    rcases forest_or_cycle_of_llyDistortion_lt_top hG hfin with ⟨n, hn, ⟨iso⟩⟩ | h
    · exact ((hnotcyc n hn).false iso).elim
    · exact h
  have hnu : (treeLikeSkeleton G).cyclomaticNumber = 0 :=
    cyclomaticNumber_eq_zero_iff_isAcyclic.2 hacyc
  have hadd := (treeLikeSkeleton G).cyclomaticNumber_add_card_verts
  have : Nonempty V := hG.nonempty
  have hcomp_pos : 1 ≤ Nat.card (treeLikeSkeleton G).ConnectedComponent :=
    Nat.card_pos
  have hcard : (treeLikeSkeleton G).edgeSet.ncard = (treeLikeSkeleton G).edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card' _, SimpleGraph.edgeFinset]
  omega

/-- **Corollary 3.2 (`\label{eq:forest-consequences}`, Part 2b)**: for a finite connected graph
`G` not isomorphic to `cycleGraph n` (`n ≥ 6`) with `DN_LLY(G) < ∞`,
`β(G) ≤ |E(G) \ E_tl(G)|`. -/
theorem cyclomaticNumber_le_ncard_nonTreeLikeEdges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [G.LocallyFinite]
    (hG : G.Connected) (hfin : llyDistortion G < ⊤)
    (hnotcyc : ∀ n ≥ 6, IsEmpty (G ≃g cycleGraph n)) :
    G.cyclomaticNumber ≤ (G.edgeSet \ (treeLikeSkeleton G).edgeSet).ncard := by
  classical
  have hsub : (treeLikeSkeleton G).edgeSet ⊆ G.edgeSet := edgeSet_mono (treeLikeSkeleton_le G)
  have hsdiff := Set.ncard_sdiff hsub (Set.toFinite (treeLikeSkeleton G).edgeSet)
  have hGcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card' _, SimpleGraph.edgeFinset]
  have hadd := hG.cyclomaticNumber_add_card_verts
  have htl := ncard_edgeSet_treeLikeSkeleton_le hG hfin hnotcyc
  have : Nonempty V := hG.nonempty
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

end ForestCorollaries

end Papers.arxiv_2609_12125
