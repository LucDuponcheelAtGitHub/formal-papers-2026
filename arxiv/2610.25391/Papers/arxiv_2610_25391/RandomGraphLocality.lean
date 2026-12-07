module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_25391.GraphBalls
public import Papers.arxiv_2610_25391.RandomGraphDefs
public import Papers.arxiv_2610_25391.TreeOrUnicyclic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Card

/-!
# Locality and Joint Degree Bounds for Sparse Binomial Random Graphs

Formalizes the random-graph locality and conditional degree-tail estimates for `G(Fin n, d / n)`
from `arXiv:2610.25391v2` (`section/random-graph-property.tex` and `section/rapid-mixing.tex`).

## Main declarations

- `two_surplus_tree_probability`, `compl_eventLocalTreeOrUnicyclic_subset`,
  `prob_compl_eventLocalTreeOrUnicyclic_le`, `locally_tree_or_unicyclic_tendsto`,
  `binomialRandom_cond_mgf_edgeWeight_le`, `joint_degree_bound`, `cond_joint_degree_bound`,
  `cond_joint_highDegVerts_bound`, `mgf_sum_degree_cond_le`, `prob_sum_degree_gt_le`,
  `prob_tree_sum_degree_gt_le` (all in `Papers.arxiv_2610_25391`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Shared Graph and Combinatorial Helpers -/

private lemma card_edgeFinset_eq_ncard {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinset.card = H.edgeSet.ncard := by
  rw [H.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma isTree_edgeSet_ncard_coe {V : Type*} (S : Finset V)
    {T : SimpleGraph (S : Set V)} (hT : T.IsTree) : T.edgeSet.ncard = S.card - 1 := by
  classical
  have hTc := hT.card_edgeFinset
  have hS : Fintype.card (S : Set V) = S.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [card_edgeFinset_eq_ncard, hS] at hTc; omega

private lemma ncard_edgeSet_map_of_injective {α β : Type*} (f : α ↪ β) (H : SimpleGraph α) :
    (H.map f).edgeSet.ncard = H.edgeSet.ncard := by
  have heq : (H.map f).edgeSet = Sym2.map f '' H.edgeSet := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [mem_edgeSet, map_adj, Set.mem_image]
      refine ⟨fun ⟨a, b, hab, hax, hby⟩ ↦ ⟨s(a, b), hab, by simp [hax, hby]⟩, ?_⟩
      rintro ⟨e', he', hm⟩; induction e' using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp (by simpa using hm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, he', rfl, rfl⟩
        · exact ⟨b, a, he'.symm, rfl, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]

private noncomputable def nonDiagSym2 (V : Type*) [Fintype V] : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (fun e ↦ ¬ e.IsDiag) (Classical.decPred _) Finset.univ

private lemma mem_nonDiagSym2 {V : Type*} [Fintype V] {e : Sym2 V} :
    e ∈ nonDiagSym2 V ↔ ¬ e.IsDiag := by classical simp [nonDiagSym2]

private lemma card_nonDiagSym2 (V : Type*) [Fintype V] :
    (nonDiagSym2 V).card = (Fintype.card V).choose 2 := by
  classical
  rw [← Fintype.card_of_subtype (nonDiagSym2 V) (p := fun e ↦ ¬ e.IsDiag)
    (fun _ ↦ mem_nonDiagSym2), Sym2.card_subtype_not_diag]

/-! ### 2. Two-Surplus Subgraph Probability -/

private lemma choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hexp : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ (Real.exp 1) ^ k := by
    simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  calc (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (Nat.factorial k : ℝ) :=
        eq_div_of_mul_eq hfac (by
          exact_mod_cast
            (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm)
    _ ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.descFactorial_le_pow n k) (by positivity)
    _ = ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
        rw [div_pow, div_mul_div_comm, mul_comm ((n : ℝ) ^ k),
          mul_div_mul_left _ _ (pow_ne_zero k hk0.ne')]
    _ ≤ (Real.exp 1 * n / k) ^ k := (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
        (by rw [← mul_pow, mul_comm ((n : ℝ) / k), mul_div_assoc'])

private lemma geom_Icc_le {r : ℝ} (hr : 1 < r) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, r ^ k ≤ r ^ (m + 1) / (r - 1) := by
  induction m with
  | zero => simp [div_nonneg, (by linarith : (0 : ℝ) ≤ r), (sub_pos.mpr hr).le]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]; refine (add_le_add ih le_rfl).trans_eq ?_
    have hden : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'; rw [pow_succ' r (m + 1)]; field_simp [hden]; ring

private noncomputable def witnessTwoSurplus {n : ℕ} (S : Finset (Fin n)) :
    Finset (SimpleGraph (Fin n)) :=
  (Set.toFinite {H₀ | ∃ (T : SimpleGraph (S : Set (Fin n))) (e₁ e₂ : Sym2 (S : Set (Fin n))),
    T.IsTree ∧ ¬ e₁.IsDiag ∧ ¬ e₂.IsDiag ∧ e₁ ≠ e₂ ∧ e₁ ∉ T.edgeSet ∧ e₂ ∉ T.edgeSet ∧
    H₀ = (T ⊔ SimpleGraph.fromEdgeSet ({e₁, e₂} : Set (Sym2 (S : Set (Fin n))))).map
      (Function.Embedding.subtype (· ∈ S))}).toFinset

private lemma card_witnessTwoSurplus_le {n : ℕ} (S : Finset (Fin n)) (hS : 1 ≤ S.card) :
    (witnessTwoSurplus S).card ≤ S.card ^ (S.card - 2) * (S.card.choose 2) ^ 2 := by
  classical
  have _ : Nonempty (S : Set (Fin n)) := Finset.Nonempty.to_subtype (Finset.card_pos.mp hS)
  let f : SimpleGraph (S : Set (Fin n)) × Sym2 (S : Set (Fin n)) × Sym2 (S : Set (Fin n)) →
      SimpleGraph (Fin n) := fun p ↦ (p.1 ⊔ SimpleGraph.fromEdgeSet
    ({p.2.1, p.2.2} : Set (Sym2 (S : Set (Fin n))))).map (Function.Embedding.subtype (· ∈ S))
  have him : (witnessTwoSurplus S : Set (SimpleGraph (Fin n))) ⊆ f '' ({T | T.IsTree} ×ˢ
      ((nonDiagSym2 (S : Set (Fin n)) : Set _) ×ˢ (nonDiagSym2 (S : Set (Fin n)) : Set _))) := by
    rintro H hH; rw [Finset.mem_coe, witnessTwoSurplus, Set.Finite.mem_toFinset] at hH
    obtain ⟨T, e₁, e₂, hT, hd₁, hd₂, _, _, _, rfl⟩ := hH
    exact ⟨(T, e₁, e₂), ⟨hT, Finset.mem_coe.mpr (mem_nonDiagSym2.mpr hd₁),
      Finset.mem_coe.mpr (mem_nonDiagSym2.mpr hd₂)⟩, rfl⟩
  rw [← Set.ncard_coe_finset]
  refine ((Set.ncard_le_ncard him (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))).trans ?_
  rw [Set.ncard_prod, Set.ncard_prod, SimpleGraph.ncard_setOf_isTree, Set.ncard_coe_finset,
    card_nonDiagSym2, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, sq]

private lemma edgeSet_ncard_mem_witnessTwoSurplus {n : ℕ} {S : Finset (Fin n)}
    {H₀ : SimpleGraph (Fin n)} (hH₀ : H₀ ∈ witnessTwoSurplus S) :
    H₀.edgeSet.ncard = S.card + 1 := by
  rw [witnessTwoSurplus, Set.Finite.mem_toFinset] at hH₀
  obtain ⟨T, e₁, e₂, hT, hd₁, hd₂, hne, he₁, he₂, rfl⟩ := hH₀
  rw [ncard_edgeSet_map_of_injective, edgeSet_sup, edgeSet_fromEdgeSet]
  have hsdiff : ({e₁, e₂} : Set (Sym2 (S : Set (Fin n)))) \ Sym2.diagSet = {e₁, e₂} := by
    ext e; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_diagSet]
    exact ⟨(·.1), fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hd₁⟩) (fun h2 ↦ ⟨Or.inr h2, h2 ▸ hd₂⟩)⟩
  have hS1 : 1 ≤ S.card := by
    by_contra! h0; have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨x, hx⟩ := hT.connected.nonempty; rw [hS0] at hx; simp at hx
  rw [hsdiff, Set.ncard_union_eq (Set.disjoint_right.mpr fun e he ↦ by
    rcases he with rfl | rfl <;> assumption) (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hne]
  erw [isTree_edgeSet_ncard_coe S hT]; omega

private lemma eventTwoSurplus_subset_biUnion (n m : ℕ) :
    EventTwoSurplus n m ⊆ ⋃ k ∈ Finset.Icc 1 m,
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ⋃ H₀ ∈ witnessTwoSurplus S, {G : SimpleGraph (Fin n) | H₀ ≤ G} := by
  classical
  intro G ⟨S, hS1, hSm, hGconn, hGedges⟩; obtain ⟨T, hTle, hT⟩ := hGconn.exists_isTree_le
  have hsdiff : 1 < ((G.induce (S : Set (Fin n))).edgeFinset \ T.edgeFinset).card := by
    have := Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hTle)
    rw [card_edgeFinset_eq_ncard, card_edgeFinset_eq_ncard, isTree_edgeSet_ncard_coe S hT] at this
    omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hsdiff
  rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he₁ he₂
  let H₀ := (T ⊔ SimpleGraph.fromEdgeSet ({e₁, e₂} : Set (Sym2 (S : Set (Fin n))))).map
    (Function.Embedding.subtype (· ∈ S))
  have hH₀_mem : H₀ ∈ witnessTwoSurplus S := (Set.Finite.mem_toFinset _).mpr ⟨T, e₁, e₂, hT,
    (G.induce _).not_isDiag_of_mem_edgeSet he₁.1, (G.induce _).not_isDiag_of_mem_edgeSet he₂.1,
    hne, he₁.2, he₂.2, rfl⟩
  have hH₀_le : H₀ ≤ G := fun u v huv ↦ by
    rw [map_adj] at huv; obtain ⟨a, b, hab, rfl, rfl⟩ := huv
    rcases hab with habT | ⟨h1 | h2, _⟩
    · exact hTle habT
    · exact (mem_edgeSet (G.induce (S : Set (Fin n)))).mp (h1 ▸ he₁.1)
    · exact (mem_edgeSet (G.induce (S : Set (Fin n)))).mp ((Set.mem_singleton_iff.mp h2) ▸ he₂.1)
  simpa only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Set.mem_ofPred_eq] using ⟨S.card, ⟨hS1, hSm⟩, S, rfl, H₀, hH₀_mem, hH₀_le⟩

/-- **Two-surplus subgraph probability** (`arXiv:2610.25391v2`,
Lemma `lem:two-surplus-tree-probability`). -/
theorem two_surplus_tree_probability {n m : ℕ} {d : ℝ} (hd : 1 < d) (hn : 1 ≤ n) (hdn : d ≤ n) :
    (G(Fin n, erEdgeProb d n)).real (EventTwoSurplus n m) ≤
      (Real.exp 1 * d ^ 2 / ((n : ℝ) * (Real.exp 1 * d - 1))) *
        (m : ℝ) ^ 2 * (Real.exp 1 * d) ^ m := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd.le; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hed1 : 1 < Real.exp 1 * d := by nlinarith [Real.add_one_lt_exp one_ne_zero]
  have h12 : (G(Fin n, erEdgeProb d n)).real (EventTwoSurplus n m) ≤ ∑ k ∈ Finset.Icc 1 m,
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ H₀ ∈ witnessTwoSurplus S,
        (G(Fin n, erEdgeProb d n)).real {G : SimpleGraph (Fin n) | H₀ ≤ G} :=
    (measureReal_mono (eventTwoSurplus_subset_biUnion n m) (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          measureReal_biUnion_finset_le _ _)))
  have hterm : ∀ k ∈ Finset.Icc 1 m, (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ H₀ ∈ witnessTwoSurplus S, (G(Fin n, erEdgeProb d n)).real {G | H₀ ≤ G}) ≤
      (d / n) * (Real.exp 1 * d) ^ k * (m : ℝ) ^ 2 := fun k hk ↦ by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk; have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hSbound : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ H₀ ∈ witnessTwoSurplus S, (G(Fin n, erEdgeProb d n)).real {G | H₀ ≤ G}) ≤
        (k : ℝ) ^ (k + 2) * (d / n) ^ (k + 1) := fun S hS ↦ by
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_congr rfl (fun H₀ hH₀ ↦ by
        rw [binomialRandom_real_le (erEdgeProb d n) (Set.toFinite _),
          erEdgeProb_coe_eq_div hd0 hdn, edgeSet_ncard_mem_witnessTwoSurplus hH₀, hScard] :
          ∀ H₀ ∈ witnessTwoSurplus S,
            (G(Fin n, erEdgeProb d n)).real {G | H₀ ≤ G} = (d / n) ^ (k + 1)),
        Finset.sum_const, nsmul_eq_mul]
      have hch : k.choose 2 ≤ k ^ 2 := by
        rw [Nat.choose_two_right, sq]; exact (Nat.div_le_self _ 2).trans (by gcongr; omega)
      have hcardW : ((witnessTwoSurplus S).card : ℝ) ≤ (k : ℝ) ^ (k + 2) := by
        norm_cast; refine (card_witnessTwoSurplus_le S (by omega)).trans ?_; rw [hScard]
        refine (eq_or_lt_of_le hk1).elim (fun h ↦ by subst h; simp) fun _ ↦
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hch 2)).trans_eq
            (by rw [show (k ^ 2) ^ 2 = k ^ 4 by ring, ← pow_add, show k - 2 + 4 = k + 2 by omega])
      exact mul_le_mul_of_nonneg_right hcardW (by positivity)
    calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ H₀ ∈ witnessTwoSurplus S, (G(Fin n, erEdgeProb d n)).real {G | H₀ ≤ G})
        ≤ (n.choose k : ℝ) * ((k : ℝ) ^ (k + 2) * (d / n) ^ (k + 1)) :=
          (Finset.sum_le_sum hSbound).trans_eq (by rw [Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      _ ≤ (Real.exp 1 * n / k) ^ k * ((k : ℝ) ^ (k + 2) * (d / n) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right (choose_le_exp_pow n k hk1) (by positivity)
      _ = (d / n) * (Real.exp 1 * d) ^ k * (k : ℝ) ^ 2 := by
          rw [div_pow, mul_pow, div_pow, pow_succ d k, pow_succ (n : ℝ) k,
            show (k : ℝ) ^ (k + 2) = (k : ℝ) ^ k * (k : ℝ) ^ 2 by ring]
          field_simp [hkpos.ne', hn0.ne']; ring
      _ ≤ (d / n) * (Real.exp 1 * d) ^ k * (m : ℝ) ^ 2 := by gcongr
  calc (G(Fin n, erEdgeProb d n)).real (EventTwoSurplus n m)
      ≤ (d / n) * (m : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 m, (Real.exp 1 * d) ^ k :=
        (h12.trans (Finset.sum_le_sum hterm)).trans_eq
          (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ ≤ (d / n) * (m : ℝ) ^ 2 * ((Real.exp 1 * d) ^ (m + 1) / (Real.exp 1 * d - 1)) :=
        mul_le_mul_of_nonneg_left (geom_Icc_le hed1 m) (by positivity)
    _ = _ := by
        rw [pow_succ']; have hden : Real.exp 1 * d - 1 ≠ 0 := (sub_pos.mpr hed1).ne'
        field_simp [hn0.ne', hden]; ring

/-! ### 3. Local Tree-or-Unicyclic Property -/

private lemma walk_length_takeUntil_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) : (p.takeUntil z hz).length ≤ p.length := by
  have := congrArg Walk.length (Walk.take_spec p hz); rw [Walk.length_append] at this; omega

private lemma walk_length_induce {V : Type*} {G : SimpleGraph V} {s : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ s) : (p.induce s hp).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [Walk.induce_cons, ih]

private lemma iso_ncard_edgeSet {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have h : G₁.map φ.toEquiv.toEmbedding = G₂ := by
    ext x y; rw [map_adj]
    exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ φ.map_rel_iff.mpr hab, fun h ↦
      ⟨φ.symm x, φ.symm y, φ.symm.map_rel_iff.mpr h, φ.apply_symm_apply x, φ.apply_symm_apply y⟩⟩
  rw [← h, ncard_edgeSet_map_of_injective]

private lemma ball_induce_connected_and_dist_le {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    let B := closedBall G v ℓ
    (G.induce (B : Set (Fin n))).Connected ∧
      ∀ u : B, (G.induce (B : Set (Fin n))).dist ⟨v, mem_closedBall_self G v ℓ⟩ u ≤ ℓ := by
  intro B
  have hreach : ∀ u : B, ∃ q : (G.induce (B : Set (Fin n))).Walk
      ⟨v, mem_closedBall_self G v ℓ⟩ u, q.length ≤ ℓ := fun u ↦ by
    obtain ⟨hru, hdu⟩ := mem_closedBall.mp u.2; obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
    refine ⟨p.induce (B : Set (Fin n)) fun z hz ↦ mem_closedBall.mpr
      ⟨(p.takeUntil z hz).reachable, (dist_le (p.takeUntil z hz)).trans
        ((walk_length_takeUntil_le p hz).trans (hp.le.trans hdu))⟩,
      by rw [walk_length_induce]; omega⟩
  refine ⟨Connected.mk (nonempty := ⟨⟨v, mem_closedBall_self G v ℓ⟩⟩) fun x y ↦ ?_,
    fun u ↦ (hreach u).elim fun qu hqu ↦ (dist_le qu).trans hqu⟩
  obtain ⟨qx, _⟩ := hreach x; obtain ⟨qy, _⟩ := hreach y; exact qx.reachable.symm.trans qy.reachable

private lemma card_support_toFinset_erase_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ x : V} (p : G.Walk v₀ x) : (p.support.toFinset.erase v₀).card ≤ p.length := by
  have := Finset.card_erase_add_one (List.mem_toFinset.mpr p.start_mem_support)
  have := (List.toFinset_card_le p.support).trans_eq (Walk.length_support p); omega

private lemma card_four_union_erase_le {V : Type*} [DecidableEq V] (v₀ : V)
    (a b c d : Finset V) : (a ∪ b ∪ c ∪ d).card ≤
      1 + (a.erase v₀).card + (b.erase v₀).card + (c.erase v₀).card + (d.erase v₀).card := by
  have hsub : a ∪ b ∪ c ∪ d ⊆ insert v₀ (a.erase v₀ ∪ b.erase v₀ ∪ c.erase v₀ ∪ d.erase v₀) :=
    fun z hz ↦ if h : z = v₀ then h ▸ Finset.mem_insert_self _ _
      else Finset.mem_insert_of_mem (by simpa [Finset.mem_union, Finset.mem_erase, h] using hz)
  have := Finset.card_insert_le v₀ (a.erase v₀ ∪ b.erase v₀ ∪ c.erase v₀ ∪ d.erase v₀)
  have := Finset.card_union_le (a.erase v₀ ∪ b.erase v₀ ∪ c.erase v₀) (d.erase v₀)
  have := Finset.card_union_le (a.erase v₀ ∪ b.erase v₀) (c.erase v₀)
  have := Finset.card_union_le (a.erase v₀) (b.erase v₀); have := Finset.card_le_card hsub; omega

/-- **Deterministic locality certificate** (`arXiv:2610.25391v2`, Proof of Lemma
`lem:locally-tree-or-unicyclic`):
`(EventLocalTreeOrUnicyclic n ℓ)ᶜ ⊆ EventTwoSurplus n (4 * ℓ + 1)`. -/
theorem compl_eventLocalTreeOrUnicyclic_subset (n ℓ : ℕ) :
    (EventLocalTreeOrUnicyclic n ℓ)ᶜ ⊆ EventTwoSurplus n (4 * ℓ + 1) := by
  classical
  intro G hG
  have hnot : ¬ ∀ v : Fin n, ({u : Fin n | G.Reachable v u ∧ G.dist v u ≤ ℓ} : Set _).ncard ≥
      (G.induce {u : Fin n | G.Reachable v u ∧ G.dist v u ≤ ℓ}).edgeSet.ncard := hG
  push Not at hnot; obtain ⟨v, hv⟩ := hnot
  let B := closedBall G v ℓ; let GB := G.induce (B : Set (Fin n))
  let v₀ : (B : Set (Fin n)) := ⟨v, mem_closedBall_self G v ℓ⟩
  have hBset : (B : Set (Fin n)) = {u | G.Reachable v u ∧ G.dist v u ≤ ℓ} := by ext u; simp [B]
  have hBcard : B.card + 1 ≤ GB.edgeSet.ncard := by
    have h2 := congrArg (fun s : Set (Fin n) ↦ (G.induce s).edgeSet.ncard) hBset
    change GB.edgeSet.ncard = _ at h2; rw [h2, ← Set.ncard_coe_finset B, hBset]; exact hv
  obtain ⟨hGBconn, hGBdist⟩ := ball_induce_connected_and_dist_le G v
  obtain ⟨T, hTB, hT, hTdist⟩ := Connected.exists_isTree_le_dist_eq (G := GB) hGBconn v₀
  have hsdiff : 1 < (GB.edgeSet \ T.edgeSet).ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hTB) (Set.toFinite _)
    have := isTree_edgeSet_ncard_coe B hT
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨v, mem_closedBall_self G v ℓ⟩; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by
    rwa [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] :
      1 < (Set.toFinite (GB.edgeSet \ T.edgeSet)).toFinset.card)
  simp only [Set.Finite.mem_toFinset, Set.mem_sdiff] at he₁ he₂
  induction e₁ using Sym2.ind with | _ u₁ w₁ => induction e₂ using Sym2.ind with | _ u₂ w₂ =>
  have hwalk : ∀ x : B, ∃ p : T.Walk v₀ x, p.length ≤ ℓ := fun x ↦ by
    obtain ⟨p, hp⟩ := (hT.connected v₀ x).exists_walk_length_eq_dist
    exact ⟨p, by rw [hp, hTdist x]; exact hGBdist x⟩
  obtain ⟨p₁, hp₁⟩ := hwalk u₁; obtain ⟨p₂, hp₂⟩ := hwalk w₁
  obtain ⟨p₃, hp₃⟩ := hwalk u₂; obtain ⟨p₄, hp₄⟩ := hwalk w₂
  let SB := p₁.support.toFinset ∪ p₂.support.toFinset ∪ p₃.support.toFinset ∪ p₄.support.toFinset
  have hv₀SB : v₀ ∈ SB := by simp [SB, p₁.start_mem_support]
  have hSBcard1 : 1 ≤ SB.card := Finset.card_pos.mpr ⟨v₀, hv₀SB⟩
  have hSBcard4 : SB.card ≤ 4 * ℓ + 1 := by
    have hU : SB.card ≤ 1 + (p₁.support.toFinset.erase v₀).card +
        (p₂.support.toFinset.erase v₀).card + (p₃.support.toFinset.erase v₀).card +
        (p₄.support.toFinset.erase v₀).card := card_four_union_erase_le v₀ _ _ _ _
    have := card_support_toFinset_erase_le p₁; have := card_support_toFinset_erase_le p₂
    have := card_support_toFinset_erase_le p₃; have := card_support_toFinset_erase_le p₄; omega
  let TS := T.induce (SB : Set (B : Set (Fin n)))
  have hTSconn : TS.Connected := Connected.mk (nonempty := ⟨⟨v₀, hv₀SB⟩⟩) fun x y ↦ by
    have hto : ∀ z : (SB : Set (B : Set (Fin n))), TS.Reachable ⟨v₀, hv₀SB⟩ z := fun z ↦ by
      have hfrom : ∀ {w : (B : Set (Fin n))} (q : T.Walk v₀ w), q.support.toFinset ⊆ SB →
          z.1 ∈ q.support → TS.Reachable ⟨v₀, hv₀SB⟩ z := fun q hqsub hzmem ↦
        ⟨(q.takeUntil z.1 hzmem).induce (SB : Set (B : Set (Fin n))) fun t ht ↦ hqsub
          (List.mem_toFinset.mpr (Walk.support_takeUntil_subset_support q hzmem ht))⟩
      have hzSB : z.1 ∈ SB := z.2; simp only [SB, Finset.mem_union, List.mem_toFinset] at hzSB
      rcases hzSB with ((h | h) | h) | h <;> exact hfrom _ (fun _ ha ↦ by simp [SB, ha]) h
    exact (hto x).symm.trans (hto y)
  have hTS : TS.IsTree := ⟨hTSconn, hT.isAcyclic.induce _⟩
  let GBS := GB.induce (SB : Set (B : Set (Fin n))); have hTSle : TS ≤ GBS := fun _ _ h ↦ hTB h
  have hGBSedges : SB.card + 1 ≤ GBS.edgeSet.ncard := by
    let f₁ : Sym2 (SB : Set (B : Set (Fin n))) :=
      s(⟨u₁, by simp [SB, p₁.end_mem_support]⟩, ⟨w₁, by simp [SB, p₂.end_mem_support]⟩)
    let f₂ : Sym2 (SB : Set (B : Set (Fin n))) :=
      s(⟨u₂, by simp [SB, p₃.end_mem_support]⟩, ⟨w₂, by simp [SB, p₄.end_mem_support]⟩)
    have hsub : ({f₁, f₂} : Set _) ⊆ GBS.edgeSet \ TS.edgeSet := fun e he ↦ by
      rw [Set.mem_sdiff]; rcases he with rfl | rfl <;> [exact ⟨he₁.1, he₁.2⟩; exact ⟨he₂.1, he₂.2⟩]
    have hfne : f₁ ≠ f₂ := fun heq ↦
      hne (by simpa [f₁, f₂] using congrArg (Sym2.map Subtype.val) heq)
    have := (Set.ncard_pair hfne).symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    have := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hTSle) (Set.toFinite _)
    have := isTree_edgeSet_ncard_coe SB hTS; omega
  let S : Finset (Fin n) := SB.map (Function.Embedding.subtype (· ∈ B))
  have hScard : S.card = SB.card := Finset.card_map _
  let gIso : G.induce (S : Set (Fin n)) ≃g GBS :=
    { toFun := fun x ↦ ⟨⟨x.1, by obtain ⟨y, _, hy⟩ := Finset.mem_map.mp x.2; exact hy ▸ y.2⟩,
        by obtain ⟨y, hy, hyval⟩ := Finset.mem_map.mp x.2
           exact (Subtype.ext hyval : y = ⟨x.1, _⟩) ▸ hy⟩
      invFun := fun y ↦ ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  refine ⟨S, hScard ▸ hSBcard1, hScard ▸ hSBcard4,
    Connected.mk (nonempty := ⟨gIso.symm ⟨v₀, hv₀SB⟩⟩) fun x y ↦ ?_, ?_⟩
  · simpa using ((hTSconn.mono hTSle) (gIso x) (gIso y)).map gIso.symm.toHom
  · rw [iso_ncard_edgeSet gIso, hScard]; exact hGBSedges

/-- **Quantitative local tree-or-unicyclic probability bound** (`arXiv:2610.25391v2`, Proof of
Lemma `lem:locally-tree-or-unicyclic`). -/
theorem prob_compl_eventLocalTreeOrUnicyclic_le {n : ℕ} {d : ℝ}
    (hd : 1 < d) (hn : 1 ≤ n) (hdn : d ≤ n) :
    (G(Fin n, erEdgeProb d n)).real (EventLocalTreeOrUnicyclic n (5 * erL d n))ᶜ ≤
      (Real.exp 1 ^ 2 * d ^ 3 / (Real.exp 1 * d - 1)) *
        (1 + Real.log n / (50 * Real.log (2 * Real.exp 1 * d))) ^ 2 *
        (n : ℝ) ^ (-(49 : ℝ) / 50) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_n : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hed1 : 1 < Real.exp 1 * d := by nlinarith [Real.add_one_lt_exp one_ne_zero]
  have hlog2ed : 0 < Real.log (2 * Real.exp 1 * d) := Real.log_pos (by nlinarith)
  have hmono := measureReal_mono (μ := G(Fin n, erEdgeProb d n)) (by
    simpa [show 4 * (5 * erL d n) + 1 = 20 * erL d n + 1 by omega] using
      compl_eventLocalTreeOrUnicyclic_subset n (5 * erL d n)) (measure_ne_top _ _)
  have h20L : 20 * (erL d n : ℝ) ≤ Real.log n / (50 * Real.log (2 * Real.exp 1 * d)) := by
    rw [erL_def]; exact (mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hlog_n
      (by positivity))) (by norm_num)).trans_eq (by ring)
  have hsq : ((20 * erL d n + 1 : ℕ) : ℝ) ^ 2 ≤
      (1 + Real.log n / (50 * Real.log (2 * Real.exp 1 * d))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
  have hpow_le : (Real.exp 1 * d) ^ (20 * erL d n + 1) ≤
      (Real.exp 1 * d) * (n : ℝ) ^ ((1 : ℝ) / 50) := by
    rw [pow_succ']; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hn0,
      mul_comm (Real.log (Real.exp 1 * d)), mul_comm (Real.log n)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log (Real.exp 1 * d) ≤ Real.log (2 * Real.exp 1 * d) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
    calc ((20 * erL d n : ℕ) : ℝ) * Real.log (Real.exp 1 * d)
        = (20 * (erL d n : ℝ)) * Real.log (Real.exp 1 * d) := by push_cast; rfl
      _ ≤ (Real.log n / (50 * Real.log (2 * Real.exp 1 * d))) * Real.log (2 * Real.exp 1 * d) :=
          mul_le_mul h20L hlog_le (Real.log_pos hed1).le (div_nonneg hlog_n (by positivity))
      _ = ((1 : ℝ) / 50) * Real.log n := by field_simp [hlog2ed.ne']
  refine (hmono.trans (two_surplus_tree_probability (m := 20 * erL d n + 1) hd hn hdn)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hsq (div_nonneg (by positivity) (mul_nonneg hn0.le
    (sub_pos.mpr hed1).le))) hpow_le (by positivity) (by positivity)).trans_eq ?_
  have hnrpow : (n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 50) = (n : ℝ) ^ (-(49 : ℝ) / 50) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; norm_num
  rw [← hnrpow]; have hden : Real.exp 1 * d - 1 ≠ 0 := (sub_pos.mpr hed1).ne'
  field_simp [hn0.ne', hden]

/-- **Asymptotic local tree-or-unicyclic property** (`arXiv:2610.25391v2`, Lemma
`lem:locally-tree-or-unicyclic`): for `d > 1`, `EventLocalTreeOrUnicyclic n (5 * erL d n)` holds
with probability tending to `1` as `n → ∞`. -/
theorem locally_tree_or_unicyclic_tendsto {d : ℝ} (hd : 1 < d) :
    Tendsto
      (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (EventLocalTreeOrUnicyclic n (5 * erL d n)))
      atTop (𝓝 1) := by
  let C : ℝ := Real.exp 1 ^ 2 * d ^ 3 / (Real.exp 1 * d - 1)
  let a : ℝ := (50 * Real.log (2 * Real.exp 1 * d))⁻¹
  have ht_mul_log : Tendsto (fun x : ℝ ↦ Real.log x * x ^ (-(49 / 100 : ℝ))) atTop (𝓝 0) :=
    (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 49 / 100)).tendsto_div_nhds_zero
      |>.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
                    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le])
  have ht_lin : Tendsto (fun x : ℝ ↦ (1 + a * Real.log x) * x ^ (-(49 / 100 : ℝ)))
      atTop (𝓝 0) := by
    simpa [add_mul, mul_assoc] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 49 / 100)).add (ht_mul_log.const_mul a)
  have ht_bound : Tendsto (fun x : ℝ ↦ C * (1 + a * Real.log x) ^ 2 * x ^ (-(49 : ℝ) / 50))
      atTop (𝓝 0) := by
    have hsq := (ht_lin.pow 2).const_mul C
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hsq
    refine hsq.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [mul_pow, ← Real.rpow_natCast (x ^ (-(49 / 100 : ℝ))) 2, ← Real.rpow_mul hx.le]
    norm_num; ring
  have ht_compl : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      (EventLocalTreeOrUnicyclic n (5 * erL d n))ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht_bound.comp
      tendsto_natCast_atTop_atTop) (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil d))] with n hn
    simpa [C, a, div_eq_mul_inv, mul_comm] using prob_compl_eventLocalTreeOrUnicyclic_le hd
      (le_trans (le_max_left _ _) hn)
      ((Nat.le_ceil d).trans (by exact_mod_cast le_trans (le_max_right _ _) hn))
  refine (by simpa using tendsto_const_nhds.sub ht_compl : Tendsto (fun n : ℕ ↦ 1 -
    (G(Fin n, erEdgeProb d n)).real (EventLocalTreeOrUnicyclic n (5 * erL d n))ᶜ) atTop (𝓝 1)).congr
    fun n ↦ by rw [probReal_compl_eq_one_sub ((Set.toFinite _).measurableSet)]; ring

/-! ### 4. Edge-Product MGF and Joint Degree Bounds -/

private def edgeDegWeight {V : Type*} [DecidableEq V] (W : Finset V) (e : Sym2 V) : ℕ :=
  (W.filter (fun v ↦ v ∈ e)).card

private lemma edgeDegWeight_le_two {V : Type*} [DecidableEq V] (W : Finset V) (e : Sym2 V) :
    edgeDegWeight W e ≤ 2 := by
  induction e using Sym2.ind with | _ a b =>
    refine (Finset.card_le_card (t := {a, b}) fun v hv ↦ ?_).trans Finset.card_le_two
    simpa [Sym2.mem_iff] using (Finset.mem_filter.mp hv).2

private lemma sum_edgeDegWeight_eq_sum_ncard {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) :
    ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, edgeDegWeight W e =
      ∑ v ∈ W, (G.neighborSet v).ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  simp only [edgeDegWeight, Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [G.ncard_neighborSet v, ← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
    ← Finset.sum_filter]
  exact (Finset.sum_bij (fun u _ ↦ s(v, u)) (fun u hu ↦ by simp [(G.mem_neighborFinset v u).mp hu])
    (fun a ha b _ hab ↦ (Sym2.eq_iff.mp hab).elim (·.2)
      fun h ↦ absurd h.2.symm ((G.mem_neighborFinset v a).mp ha).ne)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at he
      induction e using Sym2.ind with | _ x y => rcases Sym2.mem_iff.mp he.2 with rfl | rfl <;>
        [exact ⟨y, (G.mem_neighborFinset v y).mpr he.1, rfl⟩;
         exact ⟨x, (G.mem_neighborFinset v x).mpr he.1.symm, Sym2.eq_swap⟩])
    (fun _ _ ↦ rfl)).symm

private lemma sum_edgeDegWeight_nonDiag_le (n : ℕ) (W : Finset (Fin n)) :
    ∑ e ∈ nonDiagSym2 (Fin n), edgeDegWeight W e ≤ W.card * n := by
  classical
  have htop : nonDiagSym2 (Fin n) = (Set.toFinite (⊤ : SimpleGraph (Fin n)).edgeSet).toFinset := by
    ext e; induction e using Sym2.ind with | _ a b => simp [mem_nonDiagSym2]
  rw [htop, sum_edgeDegWeight_eq_sum_ncard]
  refine (Finset.sum_le_sum fun v _ ↦ ?_).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  rw [(⊤ : SimpleGraph (Fin n)).ncard_neighborSet v]
  exact ((⊤ : SimpleGraph (Fin n)).degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)

private lemma exp_mul_sub_one_le {x : ℕ} (hx : x ≤ 2) (s : ℝ) :
    Real.exp (s * x) - 1 ≤ (x : ℝ) / 2 * (Real.exp (2 * s) - 1) := by
  match x with
  | 0 => simp
  | 1 =>
    have hsq := sq_nonneg (Real.exp s - 1); simp only [Nat.cast_one, mul_one]
    have hexp2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [two_mul, Real.exp_add]
    nlinarith
  | 2 => simp [mul_comm]
  | k + 3 => omega

private lemma measureReal_eq_sum_singleton_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) :
    μ.real A = ∑ x ∈ @Finset.filter α (· ∈ A) (Classical.decPred _) Finset.univ, μ.real {x} := by
  conv_lhs => rw [show A = ⋃ x ∈ @Finset.filter α (· ∈ A) (Classical.decPred _) Finset.univ,
    ({x} : Set α) by ext y; simp]
  exact measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ measurableSet_singleton _)

/-- **Edge-product MGF bound** (`arXiv:2610.25391v2`, Lemma `lem:joint-degree-bound` and
`section/rapid-mixing.tex`). -/
theorem binomialRandom_cond_mgf_edgeWeight_le {n : ℕ} {d s : ℝ} (hd : 0 ≤ d) (hdn : d ≤ n)
    (hs : 0 ≤ s) (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (W : Finset (Fin n)) :
    (∑ G ∈ (Set.toFinite {G : SimpleGraph (Fin n) | J ≤ G}).toFinset,
        (G(Fin n, erEdgeProb d n)).real {G} *
          Real.exp (s * ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ))) ≤
      (erEdgeProb d n : ℝ) ^ J.edgeFinset.card *
        Real.exp (2 * s * J.edgeFinset.card + (W.card * d / 2) * (Real.exp (2 * s) - 1)) := by
  classical
  let p : ℝ := (erEdgeProb d n : ℝ); have hp0 : 0 ≤ p := (erEdgeProb d n).2.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (erEdgeProb d n).2.2
  let U := nonDiagSym2 (Fin n); let K := U \ J.edgeFinset
  have hJU : J.edgeFinset ⊆ U := fun _ he ↦
    mem_nonDiagSym2.mpr (J.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
  have hJKcard : K.card + J.edgeFinset.card = n.choose 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hJU
    rwa [card_nonDiagSym2 (Fin n), Fintype.card_fin] at h1
  let mkG : Finset (Sym2 (Fin n)) → SimpleGraph (Fin n) := fun E ↦
    SimpleGraph.fromEdgeSet ((J.edgeFinset ∪ E : Finset _) : Set (Sym2 (Fin n)))
  have hmkG_edgeSet : ∀ E ∈ K.powerset,
      (mkG E).edgeSet = ((J.edgeFinset ∪ E : Finset _) : Set (Sym2 (Fin n))) := fun E hE ↦ by
    rw [edgeSet_fromEdgeSet]; ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_union, Sym2.mem_diagSet]
    exact ⟨(·.1), fun h ↦ ⟨h, h.elim (fun he ↦ mem_nonDiagSym2.mp (hJU he))
      fun he ↦ mem_nonDiagSym2.mp (((Finset.mem_powerset.mp hE).trans Finset.sdiff_subset) he)⟩⟩
  have hsum_eq : (∑ G ∈ (Set.toFinite {G : SimpleGraph (Fin n) | J ≤ G}).toFinset,
        (G(Fin n, erEdgeProb d n)).real {G} *
          Real.exp (s * ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ))) =
      ∑ E ∈ K.powerset, (G(Fin n, erEdgeProb d n)).real {mkG E} *
        Real.exp (s * ∑ v ∈ W, (((mkG E).neighborSet v).ncard : ℝ)) := by
    symm; refine Finset.sum_bij (fun E _ ↦ mkG E) (fun E hE ↦ ?_) (fun E₁ hE₁ E₂ hE₂ heq ↦ ?_)
      (fun G hG ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Set.Finite.mem_toFinset]; intro u v huv; rw [← mem_edgeSet, hmkG_edgeSet E hE]
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_edgeFinset.mpr huv))
    · have hd1 := Disjoint.mono_right (Finset.mem_powerset.mp hE₁) disjoint_sdiff_self_right
      have hd2 := Disjoint.mono_right (Finset.mem_powerset.mp hE₂) disjoint_sdiff_self_right
      have heeq : J.edgeFinset ∪ E₁ = J.edgeFinset ∪ E₂ := by
        rw [← Finset.coe_inj, ← hmkG_edgeSet E₁ hE₁, ← hmkG_edgeSet E₂ hE₂, heq]
      rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heeq]
    · rw [Set.Finite.mem_toFinset] at hG
      refine ⟨G.edgeFinset \ J.edgeFinset, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
        (fun e he ↦ mem_nonDiagSym2.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)))
        Finset.Subset.rfl), ?_⟩
      ext u v; simp only [mkG, Finset.union_sdiff_of_subset (edgeFinset_mono hG), fromEdgeSet_adj,
        Finset.mem_coe, mem_edgeFinset, mem_edgeSet]; exact ⟨(·.1), fun h ↦ ⟨h, h.ne⟩⟩
  have hterm_le : ∀ E ∈ K.powerset, (G(Fin n, erEdgeProb d n)).real {mkG E} *
        Real.exp (s * ∑ v ∈ W, (((mkG E).neighborSet v).ncard : ℝ)) ≤
      (p ^ J.edgeFinset.card * Real.exp (2 * s * J.edgeFinset.card)) *
        ((∏ e ∈ E, p * Real.exp (s * (edgeDegWeight W e : ℝ))) * ∏ _e ∈ K \ E, (1 - p)) := by
    intro E hE; have hEU : E ⊆ K := Finset.mem_powerset.mp hE
    have hdisj : Disjoint J.edgeFinset E := Disjoint.mono_right hEU disjoint_sdiff_self_right
    have hncard : (mkG E).edgeSet.ncard = J.edgeFinset.card + E.card := by
      rw [hmkG_edgeSet E hE, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
    have hcomp : n.choose 2 - (mkG E).edgeSet.ncard = (K \ E).card := by
      rw [hncard, Finset.card_sdiff_of_subset hEU]; omega
    have hdeg_split : ∑ v ∈ W, (((mkG E).neighborSet v).ncard : ℝ) =
        (∑ e ∈ J.edgeFinset, (edgeDegWeight W e : ℝ)) + ∑ e ∈ E, (edgeDegWeight W e : ℝ) := by
      have hnat := sum_edgeDegWeight_eq_sum_ncard (mkG E) W
      rw [show (Set.toFinite (mkG E).edgeSet).toFinset = J.edgeFinset ∪ E by
        ext e; simp [hmkG_edgeSet E hE], Finset.sum_union hdisj] at hnat; exact_mod_cast hnat.symm
    have hJdeg : ∑ e ∈ J.edgeFinset, (edgeDegWeight W e : ℝ) ≤ 2 * J.edgeFinset.card := by
      exact_mod_cast (Finset.sum_le_sum fun e _ ↦ edgeDegWeight_le_two W e).trans_eq
        (by simp [mul_comm] : ∑ _e ∈ J.edgeFinset, 2 = 2 * J.edgeFinset.card)
    have hexp_split : Real.exp (s * ∑ v ∈ W, (((mkG E).neighborSet v).ncard : ℝ)) ≤
        Real.exp (2 * s * J.edgeFinset.card) * ∏ e ∈ E, Real.exp (s * edgeDegWeight W e) := by
      rw [hdeg_split, mul_add, Real.exp_add]; conv_lhs => rhs; rw [Finset.mul_sum, Real.exp_sum]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
        hJdeg hs).trans_eq (by ring))) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    rw [binomialRandom_real_singleton, Fintype.card_fin, hcomp, hncard, pow_add]
    refine (mul_le_mul_of_nonneg_left hexp_split (by positivity)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]; ring
  have hprod_bound : ∏ e ∈ K, (p * Real.exp (s * edgeDegWeight W e) + (1 - p)) ≤
      Real.exp ((W.card * d / 2) * (Real.exp (2 * s) - 1)) := by
    have hle : ∀ e ∈ K, p * Real.exp (s * edgeDegWeight W e) + (1 - p) ≤
        Real.exp (p * ((edgeDegWeight W e : ℝ) / 2 * (Real.exp (2 * s) - 1))) := fun e _ ↦ by
      rw [show p * Real.exp (s * edgeDegWeight W e) + (1 - p) =
        p * (Real.exp (s * edgeDegWeight W e) - 1) + 1 by ring]
      exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (exp_mul_sub_one_le (edgeDegWeight_le_two W e) s) hp0))
    refine (Finset.prod_le_prod₀
      (fun e _ ↦ add_nonneg (mul_nonneg hp0 (Real.exp_nonneg _)) hp1) hle).trans ?_
    rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr
    have hsumK : ∑ e ∈ K, (edgeDegWeight W e : ℝ) ≤ W.card * n := by
      exact_mod_cast (Finset.sum_le_sum_of_subset (f := edgeDegWeight W) Finset.sdiff_subset).trans
        (sum_edgeDegWeight_nonDiag_le n W)
    have hexp_pos : 0 ≤ Real.exp (2 * s) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
    calc ∑ e ∈ K, p * ((edgeDegWeight W e : ℝ) / 2 * (Real.exp (2 * s) - 1))
        = p / 2 * (Real.exp (2 * s) - 1) * ∑ e ∈ K, (edgeDegWeight W e : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ p / 2 * (Real.exp (2 * s) - 1) * (W.card * n) :=
          mul_le_mul_of_nonneg_left hsumK (by positivity)
      _ = _ := by
          dsimp only [p]; rw [erEdgeProb_coe_eq_div hd hdn]
          exact (Nat.eq_zero_or_pos n).elim (fun h ↦ by subst h; simp
            [Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x]) fun hn0 ↦ by
              field_simp [(Nat.cast_ne_zero.mpr hn0.ne')]
  refine ((hsum_eq.trans_le (Finset.sum_le_sum hterm_le)).trans_eq
    (by rw [← Finset.mul_sum, Finset.prod_add])).trans
    ((mul_le_mul_of_nonneg_left hprod_bound (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]))

private lemma prob_sum_degree_ge_le {n : ℕ} {d s C : ℝ} (hd : 0 ≤ d) (hdn : d ≤ n) (hs : 0 ≤ s)
    (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (W : Finset (Fin n))
    (A : Set (SimpleGraph (Fin n)))
    (hA : ∀ G ∈ A, C ≤ ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ) ∧ J ≤ G) :
    (G(Fin n, erEdgeProb d n)).real A ≤ (erEdgeProb d n : ℝ) ^ J.edgeFinset.card *
      Real.exp (-s * C + 2 * s * J.edgeFinset.card +
        (W.card * d / 2) * (Real.exp (2 * s) - 1)) := by
  classical
  have _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [measureReal_eq_sum_singleton_filter _ A]
  let AF := @Finset.filter (SimpleGraph (Fin n)) (· ∈ A) (Classical.decPred _) Finset.univ
  have hterm : ∀ G ∈ AF, (G(Fin n, erEdgeProb d n)).real {G} ≤ Real.exp (-s * C) *
      ((G(Fin n, erEdgeProb d n)).real {G} *
        Real.exp (s * ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ))) := fun G hG ↦ by
    have hC := (hA G (Finset.mem_filter.mp hG).2).1
    have h1 : 1 ≤ Real.exp (-s * C) * Real.exp (s * ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)) :=
      (Real.one_le_exp (by nlinarith)).trans_eq (Real.exp_add _ _)
    exact (mul_one _).symm.trans_le
      ((mul_le_mul_of_nonneg_left h1 measureReal_nonneg).trans_eq (by ring))
  refine (((Finset.sum_le_sum hterm).trans (by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun G hG ↦ (Set.Finite.mem_toFinset _).mpr (hA G (Finset.mem_filter.mp hG).2).2)
      fun _ _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_nonneg _))
      (Real.exp_nonneg _))).trans (mul_le_mul_of_nonneg_left
    (binomialRandom_cond_mgf_edgeWeight_le hd hdn hs J W) (Real.exp_nonneg _))).trans_eq ?_
  rw [← mul_assoc, mul_comm (Real.exp (-s * C)), mul_assoc, ← Real.exp_add]; ring_nf

/-- **Joint high-degree bound** (`arXiv:2610.25391v2`, Lemma `lem:joint-degree-bound`). -/
theorem joint_degree_bound {n : ℕ} {d D z : ℝ} (hd : 0 < d) (hdn : d ≤ n) (hz : 0 < z)
    (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (S : Finset (Fin n)) :
    (G(Fin n, erEdgeProb d n)).real
        ({G : SimpleGraph (Fin n) | ∀ v ∈ S, D < ((G.neighborSet v).ncard : ℝ)} ∩ {G | J ≤ G}) ≤
      (erEdgeProb d n : ℝ) ^ J.edgeFinset.card * Real.exp (-z * D * S.card +
        2 * z * J.edgeFinset.card + (S.card * d / 2) * (Real.exp (2 * z) - 1)) := by
  simpa [mul_assoc] using prob_sum_degree_ge_le hd.le hdn hz.le J S
    ({G : SimpleGraph (Fin n) | ∀ v ∈ S, D < ((G.neighborSet v).ncard : ℝ)} ∩ {G | J ≤ G})
    fun G ⟨h1, h2⟩ ↦ ⟨(by simp [mul_comm] : D * S.card = ∑ _v ∈ S, D).trans_le
      (Finset.sum_le_sum fun v hv ↦ (h1 v hv).le), h2⟩

private lemma cond_prob_eq_div {n : ℕ} (p : unitInterval) (J : SimpleGraph (Fin n))
    [DecidableRel J.Adj] (A : Set (SimpleGraph (Fin n))) :
    ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | J ≤ G}]).real A =
      (G(Fin n, p)).real (A ∩ {G : SimpleGraph (Fin n) | J ≤ G}) /
        (p : ℝ) ^ J.edgeFinset.card := by
  rw [measureReal_def, ProbabilityTheory.cond_apply (Set.toFinite {G | J ≤ G}).measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, ← measureReal_def, ← measureReal_def,
    binomialRandom_real_le p (Set.toFinite _), ← card_edgeFinset_eq_ncard J, div_eq_inv_mul]

/-- **Conditional joint high-degree bound** (`arXiv:2610.25391v2`,
Lemma `lem:joint-degree-bound`). -/
theorem cond_joint_degree_bound {n : ℕ} {d D z : ℝ} (hd : 0 < d) (hdn : d ≤ n) (hz : 0 < z)
    (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (S : Finset (Fin n)) :
    ((G(Fin n, erEdgeProb d n))[|{G : SimpleGraph (Fin n) | J ≤ G}]).real
        {G : SimpleGraph (Fin n) | ∀ v ∈ S, D < ((G.neighborSet v).ncard : ℝ)} ≤
      Real.exp (-z * D * S.card + 2 * z * J.edgeFinset.card +
        (S.card * d / 2) * (Real.exp (2 * z) - 1)) := by
  have hp : 0 < (erEdgeProb d n : ℝ) := by
    rw [erEdgeProb_coe_eq_div hd.le hdn]; exact div_pos hd (lt_of_lt_of_le hd hdn)
  rw [cond_prob_eq_div _ J]; exact div_le_of_le_mul₀ (pow_nonneg hp.le _) (Real.exp_nonneg _)
    (by rw [mul_comm]; exact joint_degree_bound hd hdn hz J S)

/-- High-degree vertex-set specialization of `cond_joint_degree_bound`
for `S ⊆ highDegVerts G D`. -/
theorem cond_joint_highDegVerts_bound {n D : ℕ} {d z : ℝ} (hd : 0 < d) (hdn : d ≤ n) (hz : 0 < z)
    (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (S : Finset (Fin n)) :
    ((G(Fin n, erEdgeProb d n))[|{G : SimpleGraph (Fin n) | J ≤ G}]).real
        {G : SimpleGraph (Fin n) | S ⊆ highDegVerts G D} ≤
      Real.exp (-z * D * S.card + 2 * z * J.edgeFinset.card +
        (S.card * d / 2) * (Real.exp (2 * z) - 1)) := by
  have hsub : {G : SimpleGraph (Fin n) | S ⊆ highDegVerts G D} ⊆
      {G : SimpleGraph (Fin n) | ∀ v ∈ S, (D : ℝ) < ((G.neighborSet v).ncard : ℝ)} :=
    fun G hG v hv ↦ by exact_mod_cast mem_highDegVerts.mp (hG hv)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (cond_joint_degree_bound hd hdn hz J S)

/-- **Conditional MGF of vertex-degree sum** (`arXiv:2610.25391v2`, `section/rapid-mixing.tex`). -/
theorem mgf_sum_degree_cond_le {n : ℕ} {d s : ℝ} (hd : 0 < d) (hdn : d ≤ n) (hs : 0 ≤ s)
    (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (W : Finset (Fin n)) :
    ∫ G, Real.exp (s * ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ))
        ∂((G(Fin n, erEdgeProb d n))[|{G : SimpleGraph (Fin n) | J ≤ G}]) ≤
      Real.exp (2 * s * J.edgeFinset.card + (W.card * d / 2) * (Real.exp (2 * s) - 1)) := by
  classical
  have _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  have hp : 0 < (erEdgeProb d n : ℝ) := by
    rw [erEdgeProb_coe_eq_div hd.le hdn]; exact div_pos hd (lt_of_lt_of_le hd hdn)
  let B : Set (SimpleGraph (Fin n)) := {G | J ≤ G}
  have hcond_id : ∀ G : SimpleGraph (Fin n),
      ((G(Fin n, erEdgeProb d n))[|B]).real {G} •
        Real.exp (s * ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)) =
      ((erEdgeProb d n : ℝ) ^ J.edgeFinset.card)⁻¹ *
        if G ∈ B then (G(Fin n, erEdgeProb d n)).real {G} *
          Real.exp (s * ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)) else 0 := fun G ↦ by
    rw [smul_eq_mul, cond_prob_eq_div _ J]; by_cases hGB : G ∈ B
    · rw [show ({G} : Set (SimpleGraph (Fin n))) ∩ B = {G} by ext x; simp [hGB],
        ite_eq_left_iff.mpr (fun h ↦ absurd hGB h)]; ring
    · rw [Set.singleton_inter_of_notMem hGB, measureReal_empty, zero_div, zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hGB), mul_zero]
  rw [integral_fintype Integrable.of_finite, Finset.sum_congr rfl fun G _ ↦ hcond_id G,
    ← Finset.mul_sum, show (∑ x : SimpleGraph (Fin n), if x ∈ B then
      (G(Fin n, erEdgeProb d n)).real {x} * Real.exp (s * ∑ v ∈ W, ((x.neighborSet v).ncard : ℝ))
      else 0) = ∑ G ∈ (Set.toFinite B).toFinset, (G(Fin n, erEdgeProb d n)).real {G} *
        Real.exp (s * ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)) by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext G; simp [B]) fun _ _ ↦ rfl,
    inv_mul_le_iff₀ (pow_pos hp J.edgeFinset.card)]
  exact binomialRandom_cond_mgf_edgeWeight_le hd.le hdn hs J W

/-- **Subgraph degree-sum tail bound** (`arXiv:2610.25391v2`, `section/rapid-mixing.tex`). -/
theorem prob_sum_degree_gt_le {n : ℕ} {d s M : ℝ} (hd : 0 < d) (hdn : d ≤ n) (hs : 0 ≤ s)
    (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (W : Finset (Fin n)) :
    (G(Fin n, erEdgeProb d n)).real
        ({G : SimpleGraph (Fin n) | M * Real.log n < ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)} ∩
          {G | J ≤ G}) ≤
      (d / n) ^ J.edgeFinset.card * (n : ℝ) ^ (-s * M) *
        Real.exp (2 * s * J.edgeFinset.card + (W.card * d / 2) * (Real.exp (2 * s) - 1)) := by
  have hle := prob_sum_degree_ge_le hd.le hdn hs J W
    ({G : SimpleGraph (Fin n) | M * Real.log n < ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)} ∩
      {G | J ≤ G}) fun G ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩
  rw [erEdgeProb_coe_eq_div hd.le hdn] at hle; refine hle.trans_eq ?_
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le hd hdn), show Real.exp (-s * (M * Real.log n) +
    2 * s * J.edgeFinset.card + (W.card * d / 2) * (Real.exp (2 * s) - 1)) =
      Real.exp (Real.log n * (-s * M)) * Real.exp (2 * s * J.edgeFinset.card +
        (W.card * d / 2) * (Real.exp (2 * s) - 1)) by rw [← Real.exp_add]; congr 1; ring]; ring

/-- **Tree degree-sum tail bound** (`arXiv:2610.25391v2`, `section/rapid-mixing.tex`). -/
theorem prob_tree_sum_degree_gt_le {n : ℕ} {d s M : ℝ} (hd : 0 < d) (hdn : d ≤ n) (hs : 0 ≤ s)
    (W : Finset (Fin n)) (F : SimpleGraph (W : Set (Fin n))) (hF : F.IsTree) :
    (G(Fin n, erEdgeProb d n)).real
        ({G : SimpleGraph (Fin n) | M * Real.log n < ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)} ∩
          {G | F.map (Function.Embedding.subtype (· ∈ W)) ≤ G}) ≤
      (d / n) ^ (W.card - 1) * (n : ℝ) ^ (-s * M) *
        Real.exp (2 * s * ((W.card - 1 : ℕ) : ℝ) + (W.card * d / 2) * (Real.exp (2 * s) - 1)) := by
  classical
  have h := prob_sum_degree_gt_le (M := M) hd hdn hs
    (F.map (Function.Embedding.subtype (· ∈ W))) W
  have hcard : (F.map (Function.Embedding.subtype (· ∈ W))).edgeFinset.card = W.card - 1 := by
    rw [card_edgeFinset_eq_ncard,
      ncard_edgeSet_map_of_injective (Function.Embedding.subtype (· ∈ W)) F]
    exact isTree_edgeSet_ncard_coe W hF
  simpa only [hcard] using h

end Papers.arxiv_2610_25391
