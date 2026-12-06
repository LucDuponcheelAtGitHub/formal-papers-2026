module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v2), https://arxiv.org/abs/2610.02681v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_02681.GraphDefs
public import Papers.arxiv_2610_02681.MatrixDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_02681.BalancedCliques
import Papers.arxiv_2610_02681.SpectralCompression
import Papers.arxiv_2610_02681.StructuralPartition

/-!
# Spectral Structure Theorem for Clique Editing

This module formalizes the spectral structure theorem from Section 3.1 of Leyou Xu and Bo Zhou,
*Positive discrepancy of graphs far from Turán graphs* (`arXiv:2610.02681v2`), proved under standard
Lean axioms:

* Ordered-pair edit-distance and blowup-graph infrastructure (`blowupGraph`, `reducedFullGraph`),
  relating the labeled edit distance of block blowups to the reduced graph on `Fin K` and bounding
  the induced $P_3$ count of the $\delta$-full reduced graph via the spectral obstruction lemma.
* `exists_card_threshold_clusterEditDist_le`: for every $\eta \in (0, 1)$, there exists an integer
  $N_\eta \ge 2$ such that every $n$-vertex graph $G$ with $n \ge N_\eta$ admitting a positive
  semidefinite perturbation $R$ with $R_{ii} \le 2$, $\|R\|_F \le n^{2/3}$, and
  $\lambda_n(A(G) + R) \ge -\frac{\eta^4}{4 \cdot 10^9} n^{1/4}$ satisfies
  $\mathrm{ed}_c(G) \le \eta n^2$ (Theorem 3.5).
-/

public section

namespace Papers.arxiv_2610_02681

open Finset
open scoped BigOperators Matrix Real symmDiff

/-! ### 1. Ordered-Pair Edit Distance and Block Blowup Graphs -/

/-- Symmetric-difference simple graph whose edges are the pairs on which `G` and `H` disagree. -/
private def diffGraph {V : Type*} (G H : SimpleGraph V) : SimpleGraph V where
  Adj u v := (G.Adj u v ∧ ¬ H.Adj u v) ∨ (H.Adj u v ∧ ¬ G.Adj u v)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, fun h' ↦ h1.2 h'.symm⟩)
    (fun h1 ↦ Or.inr ⟨h1.1.symm, fun h' ↦ h1.2 h'.symm⟩)⟩
  loopless := ⟨fun v h ↦ h.elim (fun h1 ↦ G.loopless.irrefl v h1.1)
    (fun h1 ↦ H.loopless.irrefl v h1.1)⟩

private theorem two_mul_labeledEditDist_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred fun p : V × V ↦ (diffGraph G H).Adj p.1 p.2] :
    2 * labeledEditDist G H =
      #((Finset.univ : Finset (V × V)).filter fun p ↦ (diffGraph G H).Adj p.1 p.2) := by
  let D : SimpleGraph V := diffGraph G H
  let _ : DecidableRel D.Adj := fun u v ↦ ‹DecidablePred _› (u, v)
  have hedge : D.edgeFinset = G.edgeFinset ∆ H.edgeFinset := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_symmDiff]
    rfl
  have hdeg : ∀ u : V, D.degree u = #(Finset.univ.filter fun v : V ↦ D.Adj u v) := by
    intro u
    rw [← D.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [labeledEditDist_def, ← hedge, ← D.sum_degrees_eq_twice_card_edges]
  simp_rw [hdeg, card_filter]
  rw [Fintype.sum_prod_type]

/-- Block blowup graph on `V` making each `parts i` a clique, keeping vertices outside
`⋃ i, parts i` isolated, and connecting `parts i` completely to `parts j` (`i ≠ j`) precisely when
`Q.Adj i j`. -/
private def blowupGraph {V : Type*} {K : ℕ} (parts : Fin K → Finset V)
    (Q : SimpleGraph (Fin K)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i j : Fin K, u ∈ parts i ∧ v ∈ parts j ∧ (i = j ∨ Q.Adj i j)
  symm := ⟨fun _ _ ⟨hne, i, j, hu, hv, hij⟩ ↦
    ⟨hne.symm, j, i, hv, hu, hij.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private theorem blowupGraph_adj_of_mem {V : Type*} {K : ℕ} {parts : Fin K → Finset V}
    (hdisj : ∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j))
    (Q : SimpleGraph (Fin K)) {i j : Fin K} {u v : V} (hu : u ∈ parts i) (hv : v ∈ parts j) :
    (blowupGraph parts Q).Adj u v ↔ u ≠ v ∧ (i = j ∨ Q.Adj i j) := by
  constructor
  · rintro ⟨hne, i', j', hu', hv', hij'⟩
    have hi : i' = i := by
      by_contra hne_i
      exact Finset.disjoint_left.mp (hdisj i' i hne_i) hu' hu
    have hj : j' = j := by
      by_contra hne_j
      exact Finset.disjoint_left.mp (hdisj j' j hne_j) hv' hv
    subst hi; subst hj
    exact ⟨hne, hij'⟩
  · rintro ⟨hne, hij⟩
    exact ⟨hne, i, j, hu, hv, hij⟩

private theorem isUnionOfCliques_blowupGraph {V : Type*} {K : ℕ} {parts : Fin K → Finset V}
    (hdisj : ∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j))
    {Q : SimpleGraph (Fin K)} (hQ : IsUnionOfCliques Q) :
    IsUnionOfCliques (blowupGraph parts Q) := by
  rw [isUnionOfCliques_iff] at hQ ⊢
  rintro u v w ⟨_, i₁, j₁, hu, hv₁, hij₁⟩ ⟨_, j₂, k₂, hv₂, hw, hjk₂⟩ huw
  have hj : j₁ = j₂ := by
    by_contra hne_j
    exact Finset.disjoint_left.mp (hdisj j₁ j₂ hne_j) hv₁ hv₂
  subst hj
  refine ⟨huw, i₁, k₂, hu, hw, ?_⟩
  by_cases hik : i₁ = k₂
  · exact Or.inl hik
  · refine Or.inr ?_
    rcases hij₁ with rfl | hadj₁
    · exact hjk₂.resolve_left hik
    · rcases hjk₂ with rfl | hadj₂
      · exact hadj₁
      · exact hQ hadj₁ hadj₂ hik

private theorem labeledEditDist_blowupGraph {V : Type*} [Fintype V] [DecidableEq V]
    {K m : ℕ} {parts : Fin K → Finset V}
    (hcard : ∀ i : Fin K, #(parts i) = m)
    (hdisj : ∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j))
    (Q₁ Q₂ : SimpleGraph (Fin K)) [DecidableRel Q₁.Adj] [DecidableRel Q₂.Adj]
    [DecidableRel (blowupGraph parts Q₁).Adj] [DecidableRel (blowupGraph parts Q₂).Adj] :
    labeledEditDist (blowupGraph parts Q₁) (blowupGraph parts Q₂) =
      labeledEditDist Q₁ Q₂ * m ^ 2 := by
  classical
  let E_Q : Finset (Fin K × Fin K) :=
    Finset.univ.filter fun q : Fin K × Fin K ↦ (diffGraph Q₁ Q₂).Adj q.1 q.2
  let E_V : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦
      (diffGraph (blowupGraph parts Q₁) (blowupGraph parts Q₂)).Adj p.1 p.2
  have hEV_eq : E_V = E_Q.biUnion fun q ↦ parts q.1 ×ˢ parts q.2 := by
    ext ⟨u, v⟩
    simp only [E_V, E_Q, mem_filter, mem_univ, true_and, mem_biUnion, mem_product, Prod.exists]
    constructor
    · intro hdiff
      have hex : ∃ i j : Fin K, u ∈ parts i ∧ v ∈ parts j := by
        rcases hdiff with ⟨⟨_, i, j, hu, hv, _⟩, _⟩ | ⟨⟨_, i, j, hu, hv, _⟩, _⟩ <;>
          exact ⟨i, j, hu, hv⟩
      rcases hex with ⟨i, j, hu, hv⟩
      have h1 := blowupGraph_adj_of_mem hdisj Q₁ hu hv
      have h2 := blowupGraph_adj_of_mem hdisj Q₂ hu hv
      have hij_ne : i ≠ j := by
        rintro rfl
        rcases hdiff with ⟨hadj1, hnadj2⟩ | ⟨hadj2, hnadj1⟩
        · exact hnadj2 (h2.mpr ⟨(h1.mp hadj1).1, Or.inl rfl⟩)
        · exact hnadj1 (h1.mpr ⟨(h2.mp hadj2).1, Or.inl rfl⟩)
      refine ⟨i, j, ?_, hu, hv⟩
      rcases hdiff with ⟨hadj1, hnadj2⟩ | ⟨hadj2, hnadj1⟩
      · have huv : u ≠ v := (h1.mp hadj1).1
        exact Or.inl ⟨(h1.mp hadj1).2.resolve_left hij_ne,
          fun hq2 ↦ hnadj2 (h2.mpr ⟨huv, Or.inr hq2⟩)⟩
      · have huv : u ≠ v := (h2.mp hadj2).1
        exact Or.inr ⟨(h2.mp hadj2).2.resolve_left hij_ne,
          fun hq1 ↦ hnadj1 (h1.mpr ⟨huv, Or.inr hq1⟩)⟩
    · rintro ⟨i, j, hq_diff, hu, hv⟩
      have hij_ne : i ≠ j := by
        rintro rfl
        exact (diffGraph Q₁ Q₂).loopless.irrefl i hq_diff
      have huv : u ≠ v := by
        rintro rfl
        exact Finset.disjoint_left.mp (hdisj i j hij_ne) hu hv
      have h1 := blowupGraph_adj_of_mem hdisj Q₁ hu hv
      have h2 := blowupGraph_adj_of_mem hdisj Q₂ hu hv
      rcases hq_diff with ⟨hq1, hnq2⟩ | ⟨hq2, hnq1⟩
      · exact Or.inl ⟨h1.mpr ⟨huv, Or.inr hq1⟩,
          fun hb2 ↦ hnq2 ((h2.mp hb2).2.resolve_left hij_ne)⟩
      · exact Or.inr ⟨h2.mpr ⟨huv, Or.inr hq2⟩,
          fun hb1 ↦ hnq1 ((h1.mp hb1).2.resolve_left hij_ne)⟩
  have hrect_disj : ∀ q₁ ∈ E_Q, ∀ q₂ ∈ E_Q, q₁ ≠ q₂ →
      Disjoint (parts q₁.1 ×ˢ parts q₁.2) (parts q₂.1 ×ˢ parts q₂.2) := by
    intro q₁ _ q₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_product.mp hx₁ with ⟨h1l, h1r⟩
    rcases mem_product.mp hx₂ with ⟨h2l, h2r⟩
    have hf : q₁.1 = q₂.1 := by
      by_contra h; exact Finset.disjoint_left.mp (hdisj q₁.1 q₂.1 h) h1l h2l
    have hs : q₁.2 = q₂.2 := by
      by_contra h; exact Finset.disjoint_left.mp (hdisj q₁.2 q₂.2 h) h1r h2r
    exact hne (Prod.ext hf hs)
  have hcard_EV : #E_V = #E_Q * m ^ 2 := by
    rw [hEV_eq, card_biUnion hrect_disj]
    simp [card_product, hcard, sq]
  have h2V : 2 * labeledEditDist (blowupGraph parts Q₁) (blowupGraph parts Q₂) = #E_V := by
    rw [labeledEditDist_congr_decidable (blowupGraph parts Q₁) (blowupGraph parts Q₂)]
    exact two_mul_labeledEditDist_eq_card_filter _ _
  have h2Q : 2 * labeledEditDist Q₁ Q₂ = #E_Q := by
    rw [labeledEditDist_congr_decidable Q₁ Q₂]
    exact two_mul_labeledEditDist_eq_card_filter _ _
  have hmul2 : 2 * labeledEditDist (blowupGraph parts Q₁) (blowupGraph parts Q₂) =
      2 * (labeledEditDist Q₁ Q₂ * m ^ 2) := by
    rw [h2V, hcard_EV, ← h2Q, mul_assoc]
  exact Nat.mul_left_cancel Nat.zero_lt_two hmul2

/-! ### 2. Reduced $\delta$-Full Graph, Induced $P_3$ Bound, and Regularized Blowup -/

/-- Reduced simple graph on `Fin K` whose edges are the distinct pairs `(i, j)` for which
`(parts i, parts j)` is `δ`-full in `G`. -/
private def reducedFullGraph {V : Type*} (G : SimpleGraph V) (δ : ℝ) {K : ℕ}
    (parts : Fin K → Finset V) : SimpleGraph (Fin K) where
  Adj i j := i ≠ j ∧ IsDeltaFull G δ (parts i) (parts j)
  symm := ⟨fun _ _ ⟨hne, hfull⟩ ↦ ⟨hne.symm, hfull.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private theorem inducedP3Count_reducedFullGraph_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16) (hs : 0 ≤ s)
    (hlam : -s ≤ graphLeastEigenvalue G)
    {K m : ℕ} (hm : 0 < m) (hm_gt : 6 * s < (m : ℝ))
    {parts : Fin K → Finset V} (hcard : ∀ i : Fin K, #(parts i) = m)
    (hdisj : ∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j)) :
    inducedP3Count (reducedFullGraph G δ parts) ≤ #(deltaExceptionalPairs G δ parts) * K := by
  classical
  let Q := reducedFullGraph G δ parts
  let Exc := deltaExceptionalPairs G δ parts
  let P3s := (Finset.univ : Finset (Finset (Fin K))).filter (IsInducedP3 Q)
  have hsub : P3s ⊆ (Exc ×ˢ (Finset.univ : Finset (Fin K))).image
      (fun pb : (Fin K × Fin K) × Fin K ↦ ({pb.1.1, pb.2, pb.1.2} : Finset (Fin K))) := by
    intro U hU
    have hp3 : IsInducedP3 Q U := (mem_filter.mp hU).2
    rw [isInducedP3_iff] at hp3
    rcases hp3 with ⟨i, j, k, hij, hjk, hik, rfl, hadj_ij, hadj_jk, hnadj_ik⟩
    have hex_ord : ∃ a c : Fin K, a < c ∧ a ≠ j ∧ j ≠ c ∧
        ({a, j, c} : Finset (Fin K)) = {i, j, k} ∧
        Q.Adj a j ∧ Q.Adj j c ∧ ¬ Q.Adj a c := by
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · exact ⟨i, k, hlt, hij, hjk, rfl, hadj_ij, hadj_jk, hnadj_ik⟩
      · refine ⟨k, i, hgt, hjk.symm, hij.symm, ?_, hadj_jk.symm, hadj_ij.symm,
          fun h ↦ hnadj_ik h.symm⟩
        ext x; simp only [mem_insert, mem_singleton]; tauto
    rcases hex_ord with ⟨a, c, hac_lt, haj, hjc, hset_eq, hadj_aj, hadj_jc, hnadj_ac⟩
    have hac_ne : a ≠ c := ne_of_lt hac_lt
    have hPa_ne : (parts a).Nonempty := card_pos.mp (hcard a ▸ hm)
    have hPc_ne : (parts c).Nonempty := card_pos.mp (hcard c ▸ hm)
    have hnfull_ac : ¬ IsDeltaFull G δ (parts a) (parts c) :=
      fun hf ↦ hnadj_ac ⟨hac_ne, hf⟩
    have hnempty_ac : ¬ IsDeltaEmpty G δ (parts a) (parts c) := by
      intro hempty
      exact not_exists_deltaFull_deltaFull_deltaEmpty_of_leastEigenvalue_ge
        G hδ0 hδ1 hs hlam (parts a) (parts j) (parts c)
        (hdisj a j haj) (hdisj j c hjc) (hdisj a c hac_ne)
        (by rw [hcard, hcard]) (by rw [hcard, hcard]) (by rw [hcard]; exact hm_gt)
        hadj_aj.2 hadj_jc.2 hempty
    have hexc_ac : IsDeltaExceptional G δ (parts a) (parts c) :=
      (isDeltaExceptional_iff_not_isDeltaEmpty_and_not_isDeltaFull
        (hdisj a c hac_ne) hPa_ne hPc_ne).mpr ⟨hnempty_ac, hnfull_ac⟩
    rw [mem_image]
    refine ⟨((a, c), j), ?_, hset_eq⟩
    simp [Exc, mem_deltaExceptionalPairs, hac_lt, hexc_ac]
  have hP3_eq : inducedP3Count Q = #P3s := by
    rw [inducedP3Count_def]
  rw [hP3_eq]
  calc #P3s ≤ #((Exc ×ˢ (Finset.univ : Finset (Fin K))).image
        (fun pb : (Fin K × Fin K) × Fin K ↦ ({pb.1.1, pb.2, pb.1.2} : Finset (Fin K)))) :=
        card_le_card hsub
    _ ≤ #(Exc ×ˢ (Finset.univ : Finset (Fin K))) := card_image_le
    _ = #Exc * K := by simp [card_product]

private theorem labeledEditDist_blowup_reducedFullGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℝ} (hδ0 : 0 < δ)
    {K m : ℕ} (hm : 0 < m) (hK_inv : 1 / δ ≤ (K : ℝ))
    {V₀ : Finset V} {parts : Fin K → Finset V}
    (hV₀_le : (#V₀ : ℝ) ≤ δ * (Fintype.card V : ℝ))
    (hcard : ∀ i : Fin K, #(parts i) = m)
    (hdisj : ∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j))
    (hunion : V₀ ∪ Finset.univ.biUnion parts = Finset.univ)
    (hexc : (#(deltaExceptionalPairs G δ parts) : ℝ) ≤ δ * (K : ℝ) ^ 2)
    [DecidableRel (blowupGraph parts (reducedFullGraph G δ parts)).Adj] :
    (labeledEditDist G (blowupGraph parts (reducedFullGraph G δ parts)) : ℝ) ≤
      3 * δ * (Fintype.card V : ℝ) ^ 2 := by
  classical
  let n : ℕ := Fintype.card V
  let Q := reducedFullGraph G δ parts
  let G' := blowupGraph parts Q
  have hKm_le_n : (K : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have hnat : K * m ≤ n := by
      have hbi : #(Finset.univ.biUnion parts) = K * m := by
        rw [card_biUnion (fun i _ j _ hij ↦ hdisj i j hij)]
        simp [hcard]
      calc K * m = #(Finset.univ.biUnion parts) := hbi.symm
        _ ≤ #(Finset.univ : Finset V) := card_le_card (subset_univ _)
        _ = n := card_univ
    exact_mod_cast hnat
  have hKm_sq_le : (K : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc (K : ℝ) ^ 2 * (m : ℝ) ^ 2 = ((K : ℝ) * (m : ℝ)) * ((K : ℝ) * (m : ℝ)) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) := mul_self_le_mul_self (by positivity) hKm_le_n
      _ = (n : ℝ) ^ 2 := (sq _).symm
  let D_pairs : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ (diffGraph G G').Adj p.1 p.2
  let R₁ : Finset (V × V) := (V₀ ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ V₀)
  let R₂ : Finset (V × V) := (Finset.univ : Finset (Fin K)).biUnion fun i ↦ parts i ×ˢ parts i
  let OrdNonExc : Finset (Fin K × Fin K) :=
    Finset.univ.filter fun q : Fin K × Fin K ↦
      q.1 ≠ q.2 ∧ ¬ IsDeltaExceptional G δ (parts q.1) (parts q.2)
  let R₃ : Finset (V × V) :=
    OrdNonExc.biUnion fun q ↦
      (parts q.1 ×ˢ parts q.2).filter fun p ↦ (diffGraph G G').Adj p.1 p.2
  let Exc := deltaExceptionalPairs G δ parts
  let OrdExc : Finset (Fin K × Fin K) := Exc ∪ Exc.image Prod.swap
  let R₄ : Finset (V × V) := OrdExc.biUnion fun q ↦ parts q.1 ×ˢ parts q.2
  have hcover : D_pairs ⊆ R₁ ∪ R₂ ∪ R₃ ∪ R₄ := by
    intro ⟨u, v⟩ hp
    have hadj_diff : (diffGraph G G').Adj u v := (mem_filter.mp hp).2
    have hu_univ : u ∈ V₀ ∪ Finset.univ.biUnion parts := by rw [hunion]; exact mem_univ u
    have hv_univ : v ∈ V₀ ∪ Finset.univ.biUnion parts := by rw [hunion]; exact mem_univ v
    rcases mem_union.mp hu_univ with hu0 | hu_bi
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_product.mpr ⟨hu0, mem_univ v⟩))))
    · rcases mem_union.mp hv_univ with hv0 | hv_bi
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_right _ (mem_product.mpr ⟨mem_univ u, hv0⟩))))
      · rcases mem_biUnion.mp hu_bi with ⟨i, _, hui⟩
        rcases mem_biUnion.mp hv_bi with ⟨j, _, hvj⟩
        by_cases hij : i = j
        · subst hij
          exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_biUnion.mpr ⟨i, mem_univ i, mem_product.mpr ⟨hui, hvj⟩⟩)))
        · by_cases hexc_ij : IsDeltaExceptional G δ (parts i) (parts j)
          · refine mem_union_right _ (mem_biUnion.mpr ⟨(i, j), ?_, mem_product.mpr ⟨hui, hvj⟩⟩)
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact mem_union_left _ (mem_deltaExceptionalPairs.mpr ⟨hlt, hexc_ij⟩)
            · exact mem_union_right _ (mem_image.mpr
                ⟨(j, i), mem_deltaExceptionalPairs.mpr ⟨hgt, hexc_ij.symm⟩, rfl⟩)
          · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨(i, j), ?_, ?_⟩))
            · exact mem_filter.mpr ⟨mem_univ _, hij, hexc_ij⟩
            · exact mem_filter.mpr ⟨mem_product.mpr ⟨hui, hvj⟩, hadj_diff⟩
  have hR₁_le : (#R₁ : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have hnat : #R₁ ≤ #V₀ * n + n * #V₀ := by
      calc #R₁ ≤ #(V₀ ×ˢ (Finset.univ : Finset V)) + #((Finset.univ : Finset V) ×ˢ V₀) :=
            card_union_le _ _
        _ = #V₀ * n + n * #V₀ := by simp [card_product, n]
    have hcast : (#R₁ : ℝ) ≤ 2 * (#V₀ : ℝ) * (n : ℝ) := by
      have : (#R₁ : ℝ) ≤ (#V₀ : ℝ) * (n : ℝ) + (n : ℝ) * (#V₀ : ℝ) := by exact_mod_cast hnat
      linarith
    have hmul : 2 * (#V₀ : ℝ) * (n : ℝ) ≤ 2 * (δ * (n : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith [show 2 * (δ * (n : ℝ)) * (n : ℝ) = 2 * δ * (n : ℝ) ^ 2 by ring]
  have hR₂_le : (#R₂ : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    have hnat : #R₂ ≤ K * m ^ 2 := by
      calc #R₂ ≤ ∑ i : Fin K, #(parts i ×ˢ parts i) := card_biUnion_le
        _ = K * m ^ 2 := by simp [card_product, hcard, sq]
    have hcast : (#R₂ : ℝ) ≤ (K : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast hnat
    have h1_le_Kδ : 1 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ0).mp hK_inv
    have hKm2 : (K : ℝ) * (m : ℝ) ^ 2 ≤ δ * (n : ℝ) ^ 2 := by
      calc (K : ℝ) * (m : ℝ) ^ 2
          ≤ ((K : ℝ) * δ) * ((K : ℝ) * (m : ℝ) ^ 2) :=
            le_mul_of_one_le_left (by positivity) h1_le_Kδ
        _ = δ * ((K : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
        _ ≤ δ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hKm_sq_le hδ0.le
    exact hcast.trans hKm2
  have hR₃_le : (#R₃ : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    have hslice : ∀ q ∈ OrdNonExc,
        (#((parts q.1 ×ˢ parts q.2).filter fun p ↦ (diffGraph G G').Adj p.1 p.2) : ℝ) ≤
          δ * (m : ℝ) ^ 2 := by
      intro ⟨i, j⟩ hq
      rcases (mem_filter.mp hq).2 with ⟨hij, hnexc⟩
      have hPi_ne : (parts i).Nonempty := card_pos.mp (hcard i ▸ hm)
      have hPj_ne : (parts j).Nonempty := card_pos.mp (hcard j ▸ hm)
      by_cases hfull : IsDeltaFull G δ (parts i) (parts j)
      · have hQ_ij : Q.Adj i j := ⟨hij, hfull⟩
        have hfilt_eq : ((parts i ×ˢ parts j).filter fun p ↦ (diffGraph G G').Adj p.1 p.2) =
            (parts i ×ˢ parts j).filter (fun p ↦ Gᶜ.Adj p.1 p.2) := by
          ext ⟨u, v⟩
          simp only [mem_filter, mem_product, and_congr_right_iff]
          intro ⟨hu, hv⟩
          have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (hdisj i j hij) hu (h ▸ hv)
          have hG'_uv : G'.Adj u v :=
            (blowupGraph_adj_of_mem hdisj Q hu hv).mpr ⟨huv, Or.inr hQ_ij⟩
          simp [diffGraph, hG'_uv, SimpleGraph.compl_adj, huv]
        rw [hfilt_eq, ← pairEdgeCount_eq_card_filter]
        simpa [hcard, sq] using hfull.pairEdgeCount_compl_le
      · have hempty : IsDeltaEmpty G δ (parts i) (parts j) := by
          rcases isDeltaEmpty_or_isDeltaFull_or_isDeltaExceptional G δ
              (hdisj i j hij) hPi_ne hPj_ne with he | hf | hx
          · exact he
          · exact False.elim (hfull hf)
          · exact False.elim (hnexc hx)
        have hnQ_ij : ¬ Q.Adj i j := fun h ↦ hfull h.2
        have hfilt_eq : ((parts i ×ˢ parts j).filter fun p ↦ (diffGraph G G').Adj p.1 p.2) =
            (parts i ×ˢ parts j).filter (fun p ↦ G.Adj p.1 p.2) := by
          ext ⟨u, v⟩
          simp only [mem_filter, mem_product, and_congr_right_iff]
          intro ⟨hu, hv⟩
          have hnG'_uv : ¬ G'.Adj u v := fun hG' ↦
            hnQ_ij (((blowupGraph_adj_of_mem hdisj Q hu hv).mp hG').2.resolve_left hij)
          simp [diffGraph, hnG'_uv]
        rw [hfilt_eq, ← pairEdgeCount_eq_card_filter]
        simpa [hcard, sq] using hempty.pairEdgeCount_le
    have hOrd_card : (#OrdNonExc : ℝ) ≤ (K : ℝ) ^ 2 := by
      have hnat : #OrdNonExc ≤ K * K :=
        (card_le_card (subset_univ OrdNonExc)).trans (by simp)
      simpa [sq] using (by exact_mod_cast hnat : (#OrdNonExc : ℝ) ≤ (K : ℝ) * (K : ℝ))
    calc (#R₃ : ℝ)
        ≤ ∑ q ∈ OrdNonExc,
            (#((parts q.1 ×ˢ parts q.2).filter fun p ↦ (diffGraph G G').Adj p.1 p.2) : ℝ) := by
          exact_mod_cast (card_biUnion_le : #R₃ ≤ _)
      _ ≤ ∑ _ ∈ OrdNonExc, δ * (m : ℝ) ^ 2 := Finset.sum_le_sum hslice
      _ = (#OrdNonExc : ℝ) * (δ * (m : ℝ) ^ 2) := by simp
      _ ≤ (K : ℝ) ^ 2 * (δ * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hOrd_card (by positivity)
      _ = δ * ((K : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
      _ ≤ δ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hKm_sq_le hδ0.le
  have hR₄_le : (#R₄ : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have hOrdExc_nat : #OrdExc ≤ 2 * #Exc := by
      calc #OrdExc ≤ #Exc + #(Exc.image Prod.swap) := card_union_le _ _
        _ ≤ #Exc + #Exc := Nat.add_le_add_left card_image_le _
        _ = 2 * #Exc := (two_mul _).symm
    have hR₄_nat : #R₄ ≤ #OrdExc * m ^ 2 := by
      calc #R₄ ≤ ∑ q ∈ OrdExc, #(parts q.1 ×ˢ parts q.2) := card_biUnion_le
        _ = #OrdExc * m ^ 2 := by simp [card_product, hcard, sq]
    have hR₄_exc : (#R₄ : ℝ) ≤ 2 * (#Exc : ℝ) * (m : ℝ) ^ 2 := by
      have hnat : #R₄ ≤ 2 * #Exc * m ^ 2 :=
        hR₄_nat.trans (Nat.mul_le_mul_right _ hOrdExc_nat)
      exact_mod_cast hnat
    calc (#R₄ : ℝ) ≤ 2 * (#Exc : ℝ) * (m : ℝ) ^ 2 := hR₄_exc
      _ ≤ 2 * (δ * (K : ℝ) ^ 2) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 2 * δ * ((K : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
      _ ≤ 2 * δ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hKm_sq_le (by positivity)
  have hD_nat : #D_pairs ≤ #R₁ + #R₂ + #R₃ + #R₄ := by
    calc #D_pairs ≤ #(R₁ ∪ R₂ ∪ R₃ ∪ R₄) := card_le_card hcover
      _ ≤ #(R₁ ∪ R₂ ∪ R₃) + #R₄ := card_union_le _ _
      _ ≤ #(R₁ ∪ R₂) + #R₃ + #R₄ := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ #R₁ + #R₂ + #R₃ + #R₄ :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  have h2ed : 2 * (labeledEditDist G G' : ℝ) = (#D_pairs : ℝ) := by
    have hnat : 2 * labeledEditDist G G' = #D_pairs := by
      rw [labeledEditDist_congr_decidable G G']
      exact two_mul_labeledEditDist_eq_card_filter G G'
    exact_mod_cast hnat
  have hD_real : (#D_pairs : ℝ) ≤ (#R₁ : ℝ) + (#R₂ : ℝ) + (#R₃ : ℝ) + (#R₄ : ℝ) := by
    exact_mod_cast hD_nat
  linarith

/-! ### 3. Core Perturbed Low-Rank Reduction -/

private theorem clusterEditDist_le_of_lowRank_approx_and_perturbation.{u}
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {r K_rd : ℕ} (hK_rd_pos : 1 ≤ K_rd)
    (hpart : ∀ {W : Type u} [Fintype W] [DecidableEq W] (G₀ : SimpleGraph W) [DecidableRel G₀.Adj]
      (B : Matrix W W ℝ),
      K_rd ≤ Fintype.card W →
      B.PosSemidef →
      B.rank ≤ r →
      Matrix.l2OpNorm B ≤ 2 * (Fintype.card W : ℝ) →
      PaperLib.Matrix.frobNorm (G₀.adjMatrix ℝ - B) ^ 2 ≤
        ((η ^ 2 / 100) ^ 2 / 100) * (Fintype.card W : ℝ) ^ 2 →
      ∃ (K m : ℕ) (V₀ : Finset W) (parts : Fin K → Finset W),
        1 / (η ^ 2 / 100) ≤ (K : ℝ) ∧ K ≤ K_rd ∧
        (Fintype.card W : ℝ) / (K_rd : ℝ) ≤ (m : ℝ) ∧
        (∀ i : Fin K, #(parts i) = m) ∧
        (#V₀ : ℝ) ≤ (η ^ 2 / 100) * (Fintype.card W : ℝ) ∧
        (∀ i : Fin K, Disjoint V₀ (parts i)) ∧
        (∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j)) ∧
        (V₀ ∪ Finset.univ.biUnion parts = Finset.univ) ∧
        (#(deltaExceptionalPairs G₀ (η ^ 2 / 100) parts) : ℝ) ≤ (η ^ 2 / 100) * (K : ℝ) ^ 2)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Matrix V V ℝ)
    (hn2 : 2 ≤ Fintype.card V)
    (hn_Krd : (13 * K_rd) ^ 3 ≤ Fintype.card V)
    (hn_xi : ⌈(4 / ((η ^ 2 / 100) ^ 2 / 100)) ^ 3⌉₊ ≤ Fintype.card V)
    (hR_psd : R.PosSemidef)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (hlam_C : -(η ^ 4 / (4 * 10 ^ 9)) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤
      leastEigenvalue (G.adjMatrix ℝ + R))
    (hB_psd : B.PosSemidef)
    (hB_rank : B.rank ≤ r)
    (hB_op : Matrix.l2OpNorm B ≤ 2 * (Fintype.card V : ℝ))
    (hB_frob : PaperLib.Matrix.frobNorm ((G.adjMatrix ℝ + R) - B) ^ 2 ≤
      (((η ^ 2 / 100) ^ 2 / 100) / 4) * (Fintype.card V : ℝ) ^ 2) :
    (clusterEditDist G : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2 := by
  classical
  let δ : ℝ := η ^ 2 / 100
  let ξ : ℝ := δ ^ 2 / 100
  let τ : ℝ := ξ / 4
  let n : ℕ := Fintype.card V
  have hδ0 : 0 < δ := by positivity
  have hη_sq_lt : η ^ 2 < 1 := by nlinarith
  have hδ1 : δ < 1 / 16 := by change η ^ 2 / 100 < 1 / 16; linarith
  have hξ0 : 0 < ξ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow hn_ge1 (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx3 : x ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hx2 : x ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hR_frob_sq : 2 * PaperLib.Matrix.frobNorm R ^ 2 ≤ (ξ / 2) * (n : ℝ) ^ 2 := by
    have h4xi_cube : (4 / ξ) ^ 3 ≤ x ^ 3 := by
      rw [hx3]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn_xi)
    have h4xi_le_x : 4 / ξ ≤ x := by
      by_contra hlt
      push Not at hlt
      have hpow : x ^ 3 < (4 / ξ) ^ 3 := pow_lt_pow_left₀ hlt hx_pos.le (by norm_num)
      linarith
    have h4xi_le_x2 : 4 / ξ ≤ x ^ 2 := by
      have hx_le_x2 : x ≤ x ^ 2 := by nlinarith
      exact h4xi_le_x.trans hx_le_x2
    have h4_le : 4 ≤ x ^ 2 * ξ := (div_le_iff₀ hξ0).mp h4xi_le_x2
    have hR_sq : PaperLib.Matrix.frobNorm R ^ 2 ≤ x ^ 4 := by
      have h1 : PaperLib.Matrix.frobNorm R ≤ x ^ 2 := by rwa [hx2]
      calc PaperLib.Matrix.frobNorm R ^ 2
          = PaperLib.Matrix.frobNorm R * PaperLib.Matrix.frobNorm R := sq _
        _ ≤ x ^ 2 * x ^ 2 := mul_self_le_mul_self (PaperLib.Matrix.frobNorm_nonneg R) h1
        _ = x ^ 4 := by ring
    calc 2 * PaperLib.Matrix.frobNorm R ^ 2 ≤ 2 * x ^ 4 := by linarith
      _ = (4 * x ^ 4) / 2 := by ring
      _ ≤ ((x ^ 2 * ξ) * x ^ 4) / 2 := by
          have hx4_nn : 0 ≤ x ^ 4 := by positivity
          have := mul_le_mul_of_nonneg_right h4_le hx4_nn
          linarith
      _ = (ξ / 2) * (x ^ 3) ^ 2 := by ring
      _ = (ξ / 2) * (n : ℝ) ^ 2 := by rw [hx3]
  have hAB_frob : PaperLib.Matrix.frobNorm (G.adjMatrix ℝ - B) ^ 2 ≤ ξ * (n : ℝ) ^ 2 := by
    have heq : G.adjMatrix ℝ - B = ((G.adjMatrix ℝ + R) - B) - R := by abel
    calc PaperLib.Matrix.frobNorm (G.adjMatrix ℝ - B) ^ 2
        = PaperLib.Matrix.frobNorm (((G.adjMatrix ℝ + R) - B) - R) ^ 2 := by rw [heq]
      _ ≤ 2 * PaperLib.Matrix.frobNorm ((G.adjMatrix ℝ + R) - B) ^ 2 +
            2 * PaperLib.Matrix.frobNorm R ^ 2 :=
          frobNorm_sub_sq_le_two_mul _ _
      _ ≤ 2 * (τ * (n : ℝ) ^ 2) + (ξ / 2) * (n : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hB_frob (by norm_num)) hR_frob_sq
      _ = ξ * (n : ℝ) ^ 2 := by simp only [τ]; ring
  have hKrd_le_n : K_rd ≤ n := by
    have h1 : K_rd ≤ (13 * K_rd) ^ 3 := by
      have : 1 ≤ 13 * K_rd := by omega
      calc K_rd ≤ 13 * K_rd := by omega
        _ ≤ (13 * K_rd) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans hn_Krd
  obtain ⟨K, m, V₀, parts, hK_inv, _, hm_ge_div, hparts_card, hV₀_le, _, hparts_disj,
      hV₀_union, hexc_bound⟩ :=
    hpart G B hKrd_le_n hB_psd hB_rank hB_op hAB_frob
  have h13K_le_x : 13 * (K_rd : ℝ) ≤ x := by
    have hcube : (13 * (K_rd : ℝ)) ^ 3 ≤ x ^ 3 := by
      rw [hx3]; exact_mod_cast hn_Krd
    by_contra hlt
    push Not at hlt
    have hpow : x ^ 3 < (13 * (K_rd : ℝ)) ^ 3 := pow_lt_pow_left₀ hlt hx_pos.le (by norm_num)
    linarith
  have hm_ge_13 : 13 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) := by
    have hKrd_real_pos : (0 : ℝ) < (K_rd : ℝ) := by positivity
    have hdiv : 13 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) / (K_rd : ℝ) := by
      rw [← hx2, ← hx3, le_div_iff₀ hKrd_real_pos]
      have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
      calc 13 * x ^ 2 * (K_rd : ℝ) = (13 * (K_rd : ℝ)) * x ^ 2 := by ring
        _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right h13K_le_x hx2_nn
        _ = x ^ 3 := by ring
    exact hdiv.trans hm_ge_div
  have hm_pos : 0 < m := by
    have hm_real_pos : (0 : ℝ) < (m : ℝ) :=
      lt_of_lt_of_le (by rw [← hx2]; positivity) hm_ge_13
    exact Nat.cast_pos.mp hm_real_pos
  let s : ℝ := 2 * (n : ℝ) ^ (2 / 3 : ℝ)
  have hs_nn : 0 ≤ s := by positivity
  have hm_gt_6s : 6 * s < (m : ℝ) := by
    have hx2_pos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← hx2]; positivity
    change 6 * (2 * (n : ℝ) ^ (2 / 3 : ℝ)) < (m : ℝ)
    linarith
  have hlam_G : -s ≤ graphLeastEigenvalue G := by
    have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian
    have hweyl := leastEigenvalue_sub_ge (G.isSymm_adjMatrix.add hR_symm) hR_symm
    rw [add_sub_cancel_right, ← graphLeastEigenvalue_def] at hweyl
    have hop_le : Matrix.l2OpNorm R ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      (l2OpNorm_le_frobNorm R).trans hR_frob
    have hrpow_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hcoeff_le : η ^ 4 / (4 * 10 ^ 9) ≤ 1 := by
      have hη4 : η ^ 4 ≤ 1 := pow_le_one₀ hη0.le hη1.le
      linarith
    have hterm_le : (η ^ 4 / (4 * 10 ^ 9)) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      calc (η ^ 4 / (4 * 10 ^ 9)) * (n : ℝ) ^ (1 / 4 : ℝ)
          ≤ 1 * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (1 / 4 : ℝ) := one_mul _
        _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := hrpow_le
    change -(2 * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ graphLeastEigenvalue G
    linarith
  let Q := reducedFullGraph G δ parts
  have hp3_Q : (inducedP3Count Q : ℝ) ≤ δ * (K : ℝ) ^ 3 := by
    have hp3_nat := inducedP3Count_reducedFullGraph_le G hδ0 hδ1 hs_nn hlam_G
      hm_pos hm_gt_6s hparts_card hparts_disj
    have hp3_real : (inducedP3Count Q : ℝ) ≤
        (#(deltaExceptionalPairs G δ parts) : ℝ) * (K : ℝ) := by exact_mod_cast hp3_nat
    calc (inducedP3Count Q : ℝ)
        ≤ (#(deltaExceptionalPairs G δ parts) : ℝ) * (K : ℝ) := hp3_real
      _ ≤ (δ * (K : ℝ) ^ 2) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right hexc_bound (Nat.cast_nonneg K)
      _ = δ * (K : ℝ) ^ 3 := by ring
  have hed_Q : (clusterEditDist Q : ℝ) ≤ 3 * √δ * (K : ℝ) ^ 2 := by
    have hlem := clusterEditDist_le_three_mul_sqrt_card_mul_inducedP3Count Q
    rw [Fintype.card_fin] at hlem
    have hprod_le : (K : ℝ) * (inducedP3Count Q : ℝ) ≤ δ * ((K : ℝ) ^ 2) ^ 2 := by
      calc (K : ℝ) * (inducedP3Count Q : ℝ)
          ≤ (K : ℝ) * (δ * (K : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hp3_Q (Nat.cast_nonneg K)
        _ = δ * ((K : ℝ) ^ 2) ^ 2 := by ring
    have hsqrt_le : √((K : ℝ) * (inducedP3Count Q : ℝ)) ≤ √δ * (K : ℝ) ^ 2 := by
      calc √((K : ℝ) * (inducedP3Count Q : ℝ))
          ≤ √(δ * ((K : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = √δ * √(((K : ℝ) ^ 2) ^ 2) := Real.sqrt_mul hδ0.le _
        _ = √δ * (K : ℝ) ^ 2 := by rw [Real.sqrt_sq (sq_nonneg _)]
    linarith
  obtain ⟨Qstar, _, hQstar_clq, hed_Qstar⟩ :=
    exists_isUnionOfCliques_labeledEditDist_eq_clusterEditDist Q
  let G' := blowupGraph parts Q
  let H := blowupGraph parts Qstar
  have hH_clq : IsUnionOfCliques H := isUnionOfCliques_blowupGraph hparts_disj hQstar_clq
  have hed_GG' : (labeledEditDist G G' : ℝ) ≤ 3 * δ * (n : ℝ) ^ 2 :=
    labeledEditDist_blowup_reducedFullGraph_le G hδ0 hm_pos hK_inv hV₀_le hparts_card
      hparts_disj hV₀_union hexc_bound
  have hKm_le_n : (K : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have hnat : K * m ≤ n := by
      have hbi : #(Finset.univ.biUnion parts) = K * m := by
        rw [card_biUnion (fun i _ j _ hij ↦ hparts_disj i j hij)]
        simp [hparts_card]
      calc K * m = #(Finset.univ.biUnion parts) := hbi.symm
        _ ≤ #(Finset.univ : Finset V) := card_le_card (subset_univ _)
        _ = n := card_univ
    exact_mod_cast hnat
  have hed_G'H : (labeledEditDist G' H : ℝ) ≤ 3 * √δ * (n : ℝ) ^ 2 := by
    have hblow : labeledEditDist G' H = labeledEditDist Q Qstar * m ^ 2 :=
      labeledEditDist_blowupGraph hparts_card hparts_disj Q Qstar
    have hblow_real : (labeledEditDist G' H : ℝ) =
        (clusterEditDist Q : ℝ) * (m : ℝ) ^ 2 := by
      rw [hblow, hed_Qstar]
      push_cast; rfl
    have hKm_sq : (K : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc (K : ℝ) ^ 2 * (m : ℝ) ^ 2 = ((K : ℝ) * (m : ℝ)) * ((K : ℝ) * (m : ℝ)) := by ring
        _ ≤ (n : ℝ) * (n : ℝ) := mul_self_le_mul_self (by positivity) hKm_le_n
        _ = (n : ℝ) ^ 2 := (sq _).symm
    calc (labeledEditDist G' H : ℝ)
        = (clusterEditDist Q : ℝ) * (m : ℝ) ^ 2 := hblow_real
      _ ≤ (3 * √δ * (K : ℝ) ^ 2) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hed_Q (sq_nonneg _)
      _ = 3 * √δ * ((K : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
      _ ≤ 3 * √δ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hKm_sq (by positivity)
  have hed_GH : (labeledEditDist G H : ℝ) ≤ (3 * δ + 3 * √δ) * (n : ℝ) ^ 2 := by
    have htri : (labeledEditDist G H : ℝ) ≤
        (labeledEditDist G G' : ℝ) + (labeledEditDist G' H : ℝ) := by
      exact_mod_cast labeledEditDist_triangle G G' H
    linarith
  have hclq_le : (clusterEditDist G : ℝ) ≤ (labeledEditDist G H : ℝ) := by
    exact_mod_cast clusterEditDist_le_of_isUnionOfCliques G hH_clq
  have hsqrt_δ : √δ = η / 10 := by
    change √(η ^ 2 / 100) = η / 10
    rw [Real.sqrt_div (sq_nonneg η), Real.sqrt_sq hη0.le,
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcoeff : 3 * δ + 3 * √δ ≤ η := by
    rw [hsqrt_δ]
    change 3 * (η ^ 2 / 100) + 3 * (η / 10) ≤ η
    have hη2_le_η : η ^ 2 ≤ η := by nlinarith
    linarith
  calc (clusterEditDist G : ℝ)
      ≤ (labeledEditDist G H : ℝ) := hclq_le
    _ ≤ (3 * δ + 3 * √δ) * (n : ℝ) ^ 2 := hed_GH
    _ ≤ η * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-! ### 4. Main Spectral Structure Theorem -/

/-- Spectral structure theorem: for every `η ∈ (0, 1)`, there is an integer `N_η ≥ 2` such that
every `n`-vertex graph `G` with `n ≥ N_η` admitting a positive semidefinite matrix `R` with
`R i i ≤ 2`, `PaperLib.Matrix.frobNorm R ≤ n^{2/3}`, and
`leastEigenvalue (G.adjMatrix ℝ + R) ≥ -(η^4 / (4 · 10^9)) n^{1/4}` satisfies
`clusterEditDist G ≤ η n^2`. -/
theorem exists_card_threshold_clusterEditDist_le.{u}
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ N_η : ℕ, 2 ≤ N_η ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : Matrix V V ℝ),
        N_η ≤ Fintype.card V →
        R.PosSemidef →
        (∀ i, R i i ≤ 2) →
        PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) →
        -(η ^ 4 / (4 * 10 ^ 9)) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤
          leastEigenvalue (G.adjMatrix ℝ + R) →
        (clusterEditDist G : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2 := by
  let δ : ℝ := η ^ 2 / 100
  let ξ : ℝ := δ ^ 2 / 100
  let τ : ℝ := ξ / 4
  have hδ0 : 0 < δ := by positivity
  have hη_sq_lt : η ^ 2 < 1 := by nlinarith
  have hδ1 : δ < 1 / 16 := by change η ^ 2 / 100 < 1 / 16; linarith
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by
    have hδ_sq_lt : δ ^ 2 < 1 := by nlinarith
    change (δ ^ 2 / 100) / 4 < 1
    linarith
  let r : ℕ := max 1 ⌈4 * ((τ / 1024) ^ 4) ^ (-2 : ℝ)⌉₊
  have hr1 : 1 ≤ r := le_max_left _ _
  obtain ⟨Nstar, hNstar⟩ := exists_lowRank_posSemidef_approx.{u} hτ0 hτ1
  obtain ⟨K_rd, hK_rd_pos, hpart⟩ :=
    exists_equipartition_few_exceptional_of_lowRank_posSemidef_approx hr1 hδ0 hδ1
  let N_η : ℕ := max 2 (max Nstar (max ((13 * K_rd) ^ 3) ⌈(4 / ξ) ^ 3⌉₊))
  refine ⟨N_η, le_max_left _ _, ?_⟩
  intro V _ _ G _ R hn hR_psd hR_diag hR_frob hlam
  have hn_r1 : max Nstar (max ((13 * K_rd) ^ 3) ⌈(4 / ξ) ^ 3⌉₊) ≤ Fintype.card V :=
    (le_max_right 2 _).trans hn
  have hn_r2 : max ((13 * K_rd) ^ 3) ⌈(4 / ξ) ^ 3⌉₊ ≤ Fintype.card V :=
    (le_max_right Nstar _).trans hn_r1
  have hn2 : 2 ≤ Fintype.card V := (le_max_left 2 _).trans hn
  have hn_Nstar : Nstar ≤ Fintype.card V := (le_max_left Nstar _).trans hn_r1
  have hn_Krd : (13 * K_rd) ^ 3 ≤ Fintype.card V := (le_max_left _ _).trans hn_r2
  have hn_xi : ⌈(4 / ξ) ^ 3⌉₊ ≤ Fintype.card V := (le_max_right _ _).trans hn_r2
  have hA_diag : ∀ i : V, (G.adjMatrix ℝ) i i = 0 := fun i ↦ by
    simp [SimpleGraph.adjMatrix_apply]
  have hA_bin : ∀ i j : V, (G.adjMatrix ℝ) i j = 0 ∨ (G.adjMatrix ℝ) i j = 1 := fun i j ↦ by
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  have hlam_τ : -(τ / 1000) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤
      leastEigenvalue (G.adjMatrix ℝ + R) := by
    have hτ_eq : τ / 1000 = η ^ 4 / (4 * 10 ^ 9) := by simp only [τ, ξ, δ]; ring
    rwa [hτ_eq]
  obtain ⟨B, hB_psd, hB_rank_real, hB_op, hB_frob⟩ :=
    hNstar (G.adjMatrix ℝ) R hn_Nstar G.isSymm_adjMatrix hA_diag hA_bin
      hR_psd hR_diag hR_frob hlam_τ
  have hB_rank : B.rank ≤ r := by
    have hr_ge : 4 * ((τ / 1024) ^ 4) ^ (-2 : ℝ) ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    exact Nat.cast_le.mp (hB_rank_real.trans hr_ge)
  exact clusterEditDist_le_of_lowRank_approx_and_perturbation
    hη0 hη1 hK_rd_pos hpart G R B hn2 hn_Krd hn_xi
    hR_psd hR_frob hlam hB_psd hB_rank hB_op hB_frob

end Papers.arxiv_2610_02681
