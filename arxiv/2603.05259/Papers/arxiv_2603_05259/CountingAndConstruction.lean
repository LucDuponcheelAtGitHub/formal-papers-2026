/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garreth Kemp, Sanjaye Ramgoolam,
   "Gauge-string duality, monomial bases and graph determinants", arXiv:2603.05259 (v2),
   https://arxiv.org/abs/2603.05259v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05259.DegeneracyGraph
public import Papers.arxiv_2603_05259.CassTower
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Artinian.Module

/-!
# General Counting Proof, Constructive `L = 1, 2` Bases, and Properties of the Monomial Basis

Formalization of Sections 4, 5, and 7 of Garreth Kemp and Sanjaye Ramgoolam,
*Gauge-string duality, monomial bases and graph determinants* (`arXiv:2603.05259v2`).

## Main declarations

* **Section 4 (`\label{sec:Counting}`, lines 613--810)**: `sum_partMultiplicity` (`eq:DimAi`),
  `sum_mul_partMultiplicity` (`eq:DimAip1`), `monomialExponents_zero`,
  `card_monomialExponents_zero`, `card_filter_partSize_ge_eq_sum_partMultiplicity` (`eq:IdenSd2`),
  `sum_card_filter_partSize_ge`, `lemma1_L2`, `sum_card_thresholdSet_step`
  (`eq:IdenSd2d3`, `eq:l2sum`, `eq:Lemmaithite`), `lemma2_L3`,
  `thresholdPrefixBox`, `sum_thresholdSet_prefix_eq` (`eq:IdenSd2d3dL`), `genCountProp`
  (`\label{GenCountProp}`, `eq:CountingforDL`), `card_monomialExponents_eq_dim_last`.
* **Section 5 (`\label{sec:PfConst}`, lines 822--906)**: `lagrangeProjector_L1_eq_proj`
  (`projprod`), `proj_L1_mem_span_pow`, `basisMonomials_L1`, `thresholdSet_L2_eq_filter`,
  `lagrangeProjector_L2_eq`, `proj_L2_mem_span_monomials`, `basisMonomials_L2`, `remarkL2Graph`,
  `remarkL2Graph_card_thresholdSet_one`, `remarkL2Graph_card_thresholdSet_two`,
  `remarkL2Graph_card_monomialExponents`, `remarkL2Graph_monomialExponents`.
* **Section 7 (`\label{sec:Props}`, lines 1040--1106)**: `layeredTree_monomialExponents_eq_of_iso`,
  `monomialExponents_eq_of_block_iso`, `monomialExponents_eq_of_perm_partSize_L2` (Sec. 7.1);
  `thresholdSet_antitone`, `card_thresholdSet_antitone`, `isLowerSet_monomialExponents`,
  `evalGenAlgHom`, `evalGenAlgHom_surjective`, `quotientKerEvalGenAlgEquiv` (Sec. 7.2);
  `adjoin_range_comp_perm`, `generator_order_dependence_witness` (Sec. 7.3).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_05259

/-! ### Section 4: General Counting Proof -/

section GeneralCounting

/-- Multiplicity sum for layer dimension (`eq:DimAi`, lines 625 and 631):
`∑_{l = 1}^{d_{i+2}^{max}} m_l(c_{i+1}) = D_{i+1}`. -/
theorem sum_partMultiplicity {n : ℕ} (G : DegeneracyGraphData n) (i : Fin n) :
    ∑ l ∈ Finset.Icc 1 (G.maxDaughters i), G.partMultiplicity i l = G.dim i.castSucc := by
  simp_rw [G.partMultiplicity_eq_sum_ite]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin (G.dim i.castSucc),
      (∑ l ∈ Finset.Icc 1 (G.maxDaughters i), if G.partSize i a = l then 1 else 0) = 1 := fun a ↦ by
    rw [Finset.sum_eq_single (G.partSize i a) (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨G.partSize_pos i a, G.partSize_le_maxDaughters i a⟩) h)]
    simp
  simp [hinner]

/-- Weighted multiplicity sum for the next layer dimension (`eq:DimAip1`, lines 626 and 633):
`∑_{l = 1}^{d_{i+2}^{max}} l * m_l(c_{i+1}) = D_{i+2}`. -/
theorem sum_mul_partMultiplicity {n : ℕ} (G : DegeneracyGraphData n) (i : Fin n) :
    ∑ l ∈ Finset.Icc 1 (G.maxDaughters i), l * G.partMultiplicity i l = G.dim i.succ := by
  simp_rw [G.partMultiplicity_eq_sum_ite, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin (G.dim i.castSucc),
      (∑ l ∈ Finset.Icc 1 (G.maxDaughters i), l * if G.partSize i a = l then 1 else 0) =
        G.partSize i a := fun a ↦ by
    rw [Finset.sum_eq_single (G.partSize i a) (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨G.partSize_pos i a, G.partSize_le_maxDaughters i a⟩) h)]
    simp
  simp_rw [hinner]
  exact G.sum_partSize i

/-- Explicit exponent set for `L = 1` (Section 4.1, lines 639--640):
`S(A₁) = {![0], ![1], ..., ![D₁ - 1]}`. -/
theorem monomialExponents_zero (G : DegeneracyGraphData 0) :
    G.monomialExponents = (Finset.range (G.dim 0)).image fun k ↦ ![k] := by
  ext m
  simp only [DegeneracyGraphData.mem_monomialExponents, Finset.mem_image, Finset.mem_range]
  have hts : G.thresholdSet 0 (fun r : Fin 0 ↦ m r.succ + 1) = Finset.univ :=
    G.thresholdSet_last (fun r : Fin 0 ↦ m r.succ + 1)
  rw [hts, Finset.card_univ, Fintype.card_fin]
  exact ⟨fun hm ↦ ⟨m 0, hm, funext fun i ↦ by fin_cases i; rfl⟩, fun ⟨_, hk, h⟩ ↦ h ▸ hk⟩

/-- Monomial count for `L = 1` (Section 4.1, lines 639--640): `|S(A₁)| = D₁`. -/
theorem card_monomialExponents_zero (G : DegeneracyGraphData 0) :
    G.monomialExponents.card = G.dim 0 := by
  rw [monomialExponents_zero, Finset.card_image_of_injective _ (fun _ _ h ↦ congrFun h 0),
    Finset.card_range]

/-- Tail-sum identity expressing the number of layer-`i` nodes with at least `d` daughters in
terms of part multiplicities (`eq:IdenSd2`, lines 662 and 679). -/
theorem card_filter_partSize_ge_eq_sum_partMultiplicity {n : ℕ} (G : DegeneracyGraphData n)
    (i : Fin n) (d : ℕ) :
    (Finset.univ.filter fun a : Fin (G.dim i.castSucc) ↦ d ≤ G.partSize i a).card =
      ∑ l ∈ Finset.Icc d (G.maxDaughters i), G.partMultiplicity i l := by
  rw [Finset.card_filter]; simp_rw [G.partMultiplicity_eq_sum_ite]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hd : d ≤ G.partSize i a
  · simp only [hd, ↓reduceIte]
    rw [Finset.sum_eq_single (G.partSize i a) (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hd, G.partSize_le_maxDaughters i a⟩) h)]
    simp
  · simp only [hd, ↓reduceIte]
    refine (Finset.sum_eq_zero fun l hl ↦ ?_).symm
    have hne : G.partSize i a ≠ l := fun heq ↦ hd (heq ▸ (Finset.mem_Icc.mp hl).1)
    simp [hne]

/-- Single-step counting identity proved by reversing the double sum over thresholds and
multiplicities (Section 4.2, lines 669--676 and 683). -/
theorem sum_card_filter_partSize_ge {n : ℕ} (G : DegeneracyGraphData n) (i : Fin n) :
    ∑ d ∈ Finset.Icc 1 (G.maxDaughters i),
      (Finset.univ.filter fun a : Fin (G.dim i.castSucc) ↦ d ≤ G.partSize i a).card =
      G.dim i.succ := by
  simp_rw [card_filter_partSize_ge_eq_sum_partMultiplicity G i]
  have hsplit : ∀ d ∈ Finset.Icc 1 (G.maxDaughters i),
      (∑ l ∈ Finset.Icc d (G.maxDaughters i), G.partMultiplicity i l) =
        ∑ l ∈ Finset.Icc 1 (G.maxDaughters i),
          if d ≤ l then G.partMultiplicity i l else 0 := fun d hd ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp only [Finset.mem_Icc, Finset.mem_filter]
    have hd1 := (Finset.mem_Icc.mp hd).1; omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  have hinner : ∀ l ∈ Finset.Icc 1 (G.maxDaughters i),
      (∑ d ∈ Finset.Icc 1 (G.maxDaughters i), if d ≤ l then G.partMultiplicity i l else 0) =
        l * G.partMultiplicity i l := fun l hl ↦ by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 (G.maxDaughters i)).filter (fun d ↦ d ≤ l) = Finset.Icc 1 l := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
      have hlM := (Finset.mem_Icc.mp hl).2; omega
    rw [hfilt, Finset.sum_const, Nat.card_Icc, smul_eq_mul, show l + 1 - 1 = l by omega]
  rw [Finset.sum_congr rfl hinner]
  exact sum_mul_partMultiplicity G i

/-- Lemma 1 (`\label{lemma1}`, lines 651--656): for `L = 2`,
`∑_{d₂ = 1}^{d₂^{max}} |S^{(1)}_{[d₂]}| = D₂`. -/
theorem lemma1_L2 (G : DegeneracyGraphData 1) :
    ∑ d₂ ∈ Finset.Icc 1 (G.maxDaughters 0), (G.thresholdSet 0 ![d₂]).card = G.dim 1 := by
  have hterm : ∀ d₂ : ℕ, G.thresholdSet 0 ![d₂] =
      Finset.univ.filter fun a : Fin (G.dim 0) ↦ d₂ ≤ G.partSize 0 a := fun d₂ ↦ by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.mem_thresholdSet_penultimate ![d₂] a
  simp_rw [hterm]; exact sum_card_filter_partSize_ge G 0

/-- Truncated two-layer step identity (`eq:IdenSd2d3`, `eq:l2sum`, `eq:Lemmaithite`, lines 700,
765, and 800): summing `|S^{(i+1)}_{[l, d_{i+3}, ..., d_L]}|` over `1 ≤ l ≤ d_{i+2}^{max}`
recovers `|S^{(i+2)}_{[d_{i+3}, ..., d_L]}|`. -/
theorem sum_card_thresholdSet_step {n : ℕ} (G : DegeneracyGraphData n) (i : Fin n)
    (d : Fin n → ℕ) :
    ∑ l ∈ Finset.Icc 1 (G.maxDaughters i),
      (G.thresholdSet i.castSucc (Function.update d i l)).card =
      (G.thresholdSet i.succ d).card := by
  let S : Finset (Fin (G.dim i.succ)) := G.thresholdSet i.succ d
  let deg : Fin (G.dim i.castSucc) → ℕ := fun a ↦ (G.block i a ∩ S).card
  have hdeg_le : ∀ a, deg a ≤ G.maxDaughters i := fun a ↦
    le_trans (Finset.card_le_card Finset.inter_subset_left)
      (by rw [G.card_block]; exact G.partSize_le_maxDaughters i a)
  have hterm : ∀ l ∈ Finset.Icc 1 (G.maxDaughters i),
      (G.thresholdSet i.castSucc (Function.update d i l)).card =
        (Finset.univ.filter fun a : Fin (G.dim i.castSucc) ↦ l ≤ deg a).card := fun l _ ↦ by
    congr 1; ext a; rw [G.mem_thresholdSet_castSucc, Finset.mem_filter]
    have hS : G.thresholdSet i.succ (Function.update d i l) = S :=
      G.toLayeredTree.thresholdSet_congr_ge fun k hk ↦
        Function.update_of_ne (fun h ↦ by subst h; exact Nat.not_succ_le_self _ hk) l d
    simp only [Finset.mem_univ, true_and, Function.update_self, hS, deg]
  rw [Finset.sum_congr rfl hterm]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ a : Fin (G.dim i.castSucc),
      (∑ l ∈ Finset.Icc 1 (G.maxDaughters i), if l ≤ deg a then 1 else 0) = deg a := fun a ↦ by
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 (G.maxDaughters i)).filter (fun l ↦ l ≤ deg a) =
        Finset.Icc 1 (deg a) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_Icc]; have ha := hdeg_le a; omega
    rw [hfilt, Nat.card_Icc]; omega
  simp_rw [hinner, deg]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (G.dim i.castSucc)))
      (fun a ↦ G.block i a ∩ S) := fun _ _ _ _ hne ↦
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (G.disjoint_block i hne))
  rw [← Finset.card_biUnion hdisj]; congr 1; ext b
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  refine ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hb ↦ ?_⟩
  obtain ⟨a, ha⟩ := Finset.mem_biUnion.mp (G.biUnion_block i ▸ Finset.mem_univ b)
  exact ⟨a, ha.2, hb⟩

/-- Lemma 2 (`\label{lem2}`, lines 689--694): for `L = 3`,
`∑_{d₃ = 1}^{d₃^{max}} ∑_{d₂ = 1}^{d₂^{max}} |S^{(1)}_{[d₂, d₃]}| = D₃`. -/
theorem lemma2_L3 (G : DegeneracyGraphData 2) :
    ∑ d₃ ∈ Finset.Icc 1 (G.maxDaughters 1),
      ∑ d₂ ∈ Finset.Icc 1 (G.maxDaughters 0),
        (G.thresholdSet 0 ![d₂, d₃]).card = G.dim 2 := by
  have hinner : ∀ d₃ : ℕ,
      (∑ d₂ ∈ Finset.Icc 1 (G.maxDaughters 0), (G.thresholdSet 0 ![d₂, d₃]).card) =
        (G.thresholdSet 1 ![1, d₃]).card := fun d₃ ↦ by
    have hupd : ∀ d₂ : ℕ, (![d₂, d₃] : Fin 2 → ℕ) = Function.update ![1, d₃] 0 d₂ := fun d₂ ↦ by
      ext r; fin_cases r <;> rfl
    rw [Finset.sum_congr rfl fun d₂ _ ↦ by rw [hupd d₂]]
    exact sum_card_thresholdSet_step G 0 ![1, d₃]
  simp_rw [hinner]
  have hpen : ∀ d₃ : ℕ, G.thresholdSet 1 ![1, d₃] =
      Finset.univ.filter fun a : Fin (G.dim 1) ↦ d₃ ≤ G.partSize 1 a := fun d₃ ↦ by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.mem_thresholdSet_penultimate ![1, d₃] a
  simp_rw [hpen]; exact sum_card_filter_partSize_ge G 1

/-- Prefix threshold box varying coordinates `j < i` over `1 .. G.maxDaughters j` and fixing
coordinates `j ≥ i` to `d j`. -/
@[expose] noncomputable def thresholdPrefixBox {n : ℕ} (G : DegeneracyGraphData n)
    (i : Fin (n + 1)) (d : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun j : Fin n ↦
    if j.val < i.val then Finset.Icc 1 (G.maxDaughters j) else {d j}

/-- Iterated prefix-sum collapse (`eq:IdenSd2d3dL`, lines 739 and 804): summing
`|S^{(1)}_{[l₂, ..., l_{i+1}, d_{i+2}, ..., d_L]}|` over `1 ≤ l_k ≤ d_k^{max}` for `k ≤ i + 1`
equals `|S^{(i+1)}_{[d_{i+2}, ..., d_L]}|`. -/
theorem sum_thresholdSet_prefix_eq {n : ℕ} (G : DegeneracyGraphData n)
    (i : Fin (n + 1)) (d : Fin n → ℕ) :
    ∑ t ∈ thresholdPrefixBox G i d, (G.thresholdSet 0 t).card = (G.thresholdSet i d).card := by
  induction i using Fin.induction generalizing d with
  | zero =>
    have hbox : thresholdPrefixBox G 0 d = {d} := by
      ext t; simp only [thresholdPrefixBox, Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]
      exact forall_congr' fun j ↦ by simp
    rw [hbox, Finset.sum_singleton]
  | succ j ih =>
    have hlt_iff : ∀ {k : Fin n}, k ≠ j → (k.val < j.castSucc.val ↔ k.val < j.succ.val) :=
      fun {k} hkj ↦ by
        have : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hbiUnion : thresholdPrefixBox G j.succ d =
        (Finset.Icc 1 (G.maxDaughters j)).biUnion
          fun l ↦ thresholdPrefixBox G j.castSucc (Function.update d j l) := by
      ext t; simp only [thresholdPrefixBox, Finset.mem_biUnion, Fintype.mem_piFinset]
      constructor
      · intro ht
        have htj := ht j
        simp only [Fin.val_succ, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte] at htj
        refine ⟨t j, htj, fun k ↦ ?_⟩
        by_cases hkj : k = j
        · subst hkj; simp
        · simpa only [hlt_iff hkj, Function.update_of_ne hkj] using ht k
      · rintro ⟨l, hl, ht⟩ k
        by_cases hkj : k = j
        · subst hkj; have htk := ht k
          simp only [Fin.val_castSucc, lt_self_iff_false, ↓reduceIte, Function.update_self,
            Finset.mem_singleton] at htk
          simpa only [Fin.val_succ, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, htk] using hl
        · simpa only [← hlt_iff hkj, Function.update_of_ne hkj] using ht k
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (G.maxDaughters j) : Set ℕ)
        (fun l ↦ thresholdPrefixBox G j.castSucc (Function.update d j l)) := by
      intro l₁ _ l₂ _ hne
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
      have h1 := Fintype.mem_piFinset.mp ht₁ j; have h2 := Fintype.mem_piFinset.mp ht₂ j
      simp only [Fin.val_castSucc, lt_self_iff_false, ↓reduceIte, Function.update_self,
        Finset.mem_singleton] at h1 h2
      exact h1.symm.trans h2
    rw [hbiUnion, Finset.sum_biUnion hdisj]; simp_rw [ih]
    exact sum_card_thresholdSet_step G j d

/-- General Counting Proposition (`\label{GenCountProp}`, `eq:CountingforDL`, lines 617--622):
`∑_{d ∈ thresholdBox} |S^{(1)}_{[d]}| = D_L`. -/
theorem genCountProp {n : ℕ} (G : DegeneracyGraphData n) :
    ∑ d ∈ G.thresholdBox, (G.thresholdSet 0 d).card = G.dim (Fin.last n) := by
  have hbox : thresholdPrefixBox G (Fin.last n) (fun _ ↦ 1) = G.thresholdBox := by
    ext t
    change t ∈ thresholdPrefixBox G (Fin.last n) (fun _ ↦ 1) ↔
      t ∈ Fintype.piFinset fun r : Fin n ↦ Finset.Icc 1 (G.maxDaughters r)
    simp only [thresholdPrefixBox, Fintype.mem_piFinset]
    exact forall_congr' fun j ↦ by simp [j.isLt]
  rw [← hbox, sum_thresholdSet_prefix_eq, G.thresholdSet_last, Finset.card_univ, Fintype.card_fin]

/-- Total monomial count equals the final-layer dimension `D_L` (`GenCountProp`, line 616). -/
theorem card_monomialExponents_eq_dim_last {n : ℕ} (G : DegeneracyGraphData n) :
    G.monomialExponents.card = G.dim (Fin.last n) := by
  rw [← G.biUnion_monomialBlock_eq_monomialExponents, Finset.card_biUnion]
  · simp_rw [G.card_monomialBlock]; exact genCountProp G
  · intro d₁ hd₁ d₂ hd₂ hne
    exact G.disjoint_monomialBlock
      (fun r ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd₁ r)).1)
      (fun r ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd₂ r)).1) hne

end GeneralCounting

/-! ### Section 5: Constructive Proofs for `L = 1, 2` -/

section ConstructiveL1L2

section L1Algebras

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : DegeneracyGraphData 0) {P : Fin (G.dim 0) → A}
variable (hP : CompleteOrthogonalIdempotents P) (x : Fin (G.dim 0) → K)
variable (hx : Pairwise (fun a a' ↦ x a ≠ x a')) (C₁ : A) (hC₁ : C₁ = ∑ a, x a • P a)

include hP hx hC₁

/-- One-layer Lagrange projector reconstruction (`projprod`, lines 831--838):
`Q_J(C₁) = P_J` whenever `C₁ = ∑ a, x_a P_a` has pairwise distinct eigenvalues `x_a`. -/
theorem lagrangeProjector_L1_eq_proj (J : Fin (G.dim 0)) :
    Algebra.lagrangeProjector Finset.univ J x C₁ = P J :=
  Algebra.lagrangeProjector_eq_idem_oneLayer hP x hx C₁ hC₁ J

/-- In the `L = 1` case, every projector `P_J` lies in the `K`-span of
`{1, C₁, ..., C₁^{D₁ - 1}}` (Section 5.1, lines 839--842). -/
theorem proj_L1_mem_span_pow (J : Fin (G.dim 0)) :
    P J ∈ Submodule.span K (Set.range fun k : Fin (G.dim 0) ↦ C₁ ^ k.val) := by
  refine Submodule.span_mono ?_ (Algebra.idem_mem_span_oneLayer hP x hx C₁ hC₁ J)
  rintro y ⟨m, hm, rfl⟩; rw [Fintype.card_fin] at hm; exact ⟨⟨m, hm⟩, rfl⟩

/-- Constructive `L = 1` monomial basis indexed by `G.monomialExponents`
(Section 5.1, lines 839--842). -/
noncomputable def basisMonomials_L1 (bP : Module.Basis (Fin (G.dim 0)) K A)
    (hbP : ∀ a, bP a = P a) : Module.Basis G.monomialExponents K A := by
  have hspan : ⊤ ≤ Submodule.span K
      (Set.range fun m : G.monomialExponents ↦ genMonomial ![C₁] m.1) := by
    rw [← bP.span_eq, Submodule.span_le]
    rintro _ ⟨J, rfl⟩; rw [hbP J]
    refine Submodule.span_mono ?_ (proj_L1_mem_span_pow G hP x hx C₁ hC₁ J)
    rintro _ ⟨k, rfl⟩
    have hk : ![k.val] ∈ G.monomialExponents := by
      rw [monomialExponents_zero, Finset.mem_image]
      exact ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩
    exact ⟨⟨![k.val], hk⟩, by simp [genMonomial_def]⟩
  have hcard : Fintype.card G.monomialExponents = Module.finrank K A := by
    rw [Fintype.card_coe, card_monomialExponents_zero, Module.finrank_eq_card_basis bP,
      Fintype.card_fin]
  exact basisOfTopLeSpanOfCardEqFinrank
    (fun m : G.monomialExponents ↦ genMonomial ![C₁] m.1) hspan hcard

/-- Evaluation of `basisMonomials_L1` on an exponent tuple `m ∈ G.monomialExponents`. -/
@[simp]
theorem basisMonomials_L1_apply (bP : Module.Basis (Fin (G.dim 0)) K A)
    (hbP : ∀ a, bP a = P a) (m : G.monomialExponents) :
    basisMonomials_L1 G hP x hx C₁ hC₁ bP hbP m = genMonomial ![C₁] m.1 := by
  simp [basisMonomials_L1]

end L1Algebras

/-- For `L = 2`, `G.thresholdSet 0 ![d]` is the set of layer-1 nodes whose block has size
at least `d`. -/
theorem thresholdSet_L2_eq_filter (G : DegeneracyGraphData 1) (d : ℕ) :
    G.thresholdSet 0 ![d] =
      Finset.univ.filter fun a' : Fin (G.dim 0) ↦ d ≤ (G.block 0 a').card := by
  ext a'
  exact (G.mem_thresholdSet_penultimate ![d] a').trans (by simp [G.card_block])

section L2Algebras

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : DegeneracyGraphData 1) {P₁ : Fin (G.dim 0) → A} {P₂ : Fin (G.dim 1) → A}
variable (hP₁ : CompleteOrthogonalIdempotents P₁)
variable (hP₂ : CompleteOrthogonalIdempotents P₂)
variable (hpart : ∀ a, P₁ a = ∑ b ∈ G.block 0 a, P₂ b) (x₁ : Fin (G.dim 0) → K)
variable (hx₁ : Pairwise (fun a a' ↦ x₁ a ≠ x₁ a')) (C₁ : A) (hC₁ : C₁ = ∑ a, x₁ a • P₁ a)
variable (x₂ : Fin (G.dim 1) → K)
variable (hx₂ : ∀ a, ∀ b ∈ G.block 0 a, ∀ b' ∈ G.block 0 a, b ≠ b' → x₂ b ≠ x₂ b')
variable (C₂ : A) (hC₂ : C₂ = ∑ b, x₂ b • P₂ b)

include hP₁ hP₂ hpart hx₁ hC₁ hx₂ hC₂

/-- Two-layer Lagrange projector equation (Section 5.2, lines 866--888):
`Q_b(C₂) Q_a(C₁) = P^{(2)}_b + ∑_{a' ∉ S^{(1)}_{[d₂]}} ∑_{b' ∈ B^{(2)}_{a'}} Q_a(x^{(1)}_{a'})
Q_b(x^{(2)}_{b'}) P^{(2)}_{b'}`. -/
theorem lagrangeProjector_L2_eq (a : Fin (G.dim 0)) (b : Fin (G.dim 1)) (hb : b ∈ G.block 0 a) :
    let S₁ : Finset (Fin (G.dim 0)) := G.thresholdSet 0 ![G.partSize 0 a]
    Algebra.lagrangeProjector (G.block 0 a) b x₂ C₂ *
        Algebra.lagrangeProjector S₁ a x₁ C₁ =
      P₂ b + ∑ a' ∈ Finset.univ \ S₁, ∑ b' ∈ G.block 0 a',
        ((∏ u ∈ S₁.erase a, (x₁ a - x₁ u)⁻¹ * (x₁ a' - x₁ u)) *
          (∏ v ∈ (G.block 0 a).erase b, (x₂ b - x₂ v)⁻¹ * (x₂ b' - x₂ v))) • P₂ b' := by
  intro S₁
  have hS₁ : S₁ = Finset.univ.filter fun a' : Fin (G.dim 0) ↦
      (G.block 0 a).card ≤ (G.block 0 a').card := by
    rw [show S₁ = G.thresholdSet 0 ![G.partSize 0 a] from rfl,
      thresholdSet_L2_eq_filter, G.card_block]
  have hid := Algebra.lagrangeProjector_twoLayer_eq hP₁ hP₂ (G.block 0) hpart
    x₁ hx₁ C₁ hC₁ x₂ (fun a' b₁ hb₁ b₂ hb₂ hne ↦ hx₂ a' b₁ hb₁ b₂ hb₂ hne) C₂ hC₂ a b hb
  dsimp only at hid; rw [← hS₁] at hid
  exact eq_add_of_sub_eq hid.symm

/-- Every final-layer projector `P^{(2)}_b` in an `L = 2` system lies in the `K`-span of the
staircase monomials indexed by `G.monomialExponents` (Section 5.2, lines 888--890). -/
theorem proj_L2_mem_span_monomials (b : Fin (G.dim 1)) :
    P₂ b ∈ Submodule.span K
      (Set.range fun m : G.monomialExponents ↦ genMonomial ![C₁, C₂] m.1) := by
  refine Submodule.span_mono ?_
    (Algebra.idem_mem_span_twoLayer_all hP₁ hP₂ (G.block 0) hpart x₁ hx₁ C₁ hC₁ x₂
      (fun a' b₁ hb₁ b₂ hb₂ hne ↦ hx₂ a' b₁ hb₁ b₂ hb₂ hne) C₂ hC₂ b)
  rintro y ⟨m₁, m₂, hm, rfl⟩
  have hmemE : ![m₁, m₂] ∈ G.monomialExponents := by
    rw [DegeneracyGraphData.mem_monomialExponents]
    have hfun : (fun r : Fin 1 ↦ (![m₁, m₂] : Fin 2 → ℕ) r.succ + 1) = ![m₂ + 1] := by
      ext r; fin_cases r; rfl
    rw [hfun, thresholdSet_L2_eq_filter]; exact hm
  exact ⟨⟨![m₁, m₂], hmemE⟩, by simp [genMonomial_def, Fin.prod_univ_two]⟩

/-- Constructive `L = 2` monomial basis indexed by `G.monomialExponents`
(Section 5.2, lines 846--890). -/
noncomputable def basisMonomials_L2 (bP₂ : Module.Basis (Fin (G.dim 1)) K A)
    (hbP₂ : ∀ b, bP₂ b = P₂ b) : Module.Basis G.monomialExponents K A := by
  have hspan : ⊤ ≤ Submodule.span K
      (Set.range fun m : G.monomialExponents ↦ genMonomial ![C₁, C₂] m.1) := by
    rw [← bP₂.span_eq, Submodule.span_le]
    rintro _ ⟨b, rfl⟩; rw [hbP₂ b]
    exact proj_L2_mem_span_monomials G hP₁ hP₂ hpart x₁ hx₁ C₁ hC₁ x₂ hx₂ C₂ hC₂ b
  have hcard : Fintype.card G.monomialExponents = Module.finrank K A := by
    rw [Fintype.card_coe, card_monomialExponents_eq_dim_last G, Module.finrank_eq_card_basis bP₂,
      Fintype.card_fin]
    rfl
  exact basisOfTopLeSpanOfCardEqFinrank
    (fun m : G.monomialExponents ↦ genMonomial ![C₁, C₂] m.1) hspan hcard

/-- Evaluation of `basisMonomials_L2` on an exponent tuple `m ∈ G.monomialExponents`. -/
@[simp]
theorem basisMonomials_L2_apply (bP₂ : Module.Basis (Fin (G.dim 1)) K A)
    (hbP₂ : ∀ b, bP₂ b = P₂ b) (m : G.monomialExponents) :
    basisMonomials_L2 G hP₁ hP₂ hpart x₁ hx₁ C₁ hC₁ x₂ hx₂ C₂ hC₂ bP₂ hbP₂ m =
      genMonomial ![C₁, C₂] m.1 := by
  simp [basisMonomials_L2]

end L2Algebras

/-- The `L = 2` degeneracy graph from the Remark of Section 5.2 (lines 902--905), with
`D₁ = 4`, `D₂ = 6`, and weakly increasing partition `p₁ = (1, 1, 2, 2)` (sorting `(2, 2, 1, 1)`).
-/
@[expose] def remarkL2Graph : DegeneracyGraphData 1 where
  dim := ![4, 6]
  dim_pos i := by fin_cases i <;> decide
  dim_strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  partSize i a :=
    match i with
    | ⟨0, _⟩ => (![1, 1, 2, 2] : Fin 4 → ℕ) a
  partSize_pos i a := by fin_cases i; fin_cases a <;> decide
  sum_partSize i := by fin_cases i; decide
  partSize_zero_mono _ a b hab := by fin_cases a <;> fin_cases b <;> simp_all

/-- In the Section 5.2 remark (`p₁ = (2, 2, 1, 1)`), `|S^{(1)}_{[1]}| = 4`. -/
theorem remarkL2Graph_card_thresholdSet_one :
    (remarkL2Graph.thresholdSet 0 ![1]).card = 4 := by
  rw [thresholdSet_L2_eq_filter]; simp_rw [remarkL2Graph.card_block]; decide

/-- In the Section 5.2 remark (`p₁ = (2, 2, 1, 1)`), `|S^{(1)}_{[2]}| = 2`. -/
theorem remarkL2Graph_card_thresholdSet_two :
    (remarkL2Graph.thresholdSet 0 ![2]).card = 2 := by
  rw [thresholdSet_L2_eq_filter]; simp_rw [remarkL2Graph.card_block]; decide

/-- In the Section 5.2 remark (`p₁ = (2, 2, 1, 1)`), `|S(A₁ → A₂)| = 6 < 4 * 2`. -/
theorem remarkL2Graph_card_monomialExponents :
    remarkL2Graph.monomialExponents.card = 6 ∧ remarkL2Graph.monomialExponents.card < 4 * 2 := by
  have h6 : remarkL2Graph.monomialExponents.card = 6 :=
    card_monomialExponents_eq_dim_last remarkL2Graph
  exact ⟨h6, by omega⟩

/-- Explicit exponent set for the Section 5.2 remark (`p₁ = (2, 2, 1, 1)`, line 904):
`{![0, 0], ![1, 0], ![2, 0], ![3, 0], ![0, 1], ![1, 1]}`. -/
theorem remarkL2Graph_monomialExponents :
    remarkL2Graph.monomialExponents =
      {![0, 0], ![1, 0], ![2, 0], ![3, 0], ![0, 1], ![1, 1]} := by
  ext m; rw [DegeneracyGraphData.mem_monomialExponents]
  have hfun : (fun r : Fin 1 ↦ m r.succ + 1) = ![m 1 + 1] := by ext r; fin_cases r; rfl
  rw [hfun]
  have hge3 : ∀ k : ℕ, (remarkL2Graph.thresholdSet 0 ![k + 3]).card = 0 := fun k ↦ by
    rw [thresholdSet_L2_eq_filter]; simp_rw [remarkL2Graph.card_block]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _; fin_cases a <;> simp [remarkL2Graph]
  have hvec : ∀ a b : ℕ, m = ![a, b] ↔ m 0 = a ∧ m 1 = b := fun a b ↦
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
      fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, hvec]
  rcases h1 : m 1 with _ | _ | k
  · rw [remarkL2Graph_card_thresholdSet_one]; omega
  · rw [remarkL2Graph_card_thresholdSet_two]; omega
  · rw [hge3 k]; omega

end ConstructiveL1L2

/-! ### Section 7: Properties of the Monomial Basis -/

section MonomialBasisProperties

/-! #### Section 7.1: Partitions, Compositions, and Symmetries -/

/-- General tree-isomorphism invariance of monomial exponents (Section 7.1, lines 1049--1056):
any layer-wise bijection of rooted layered trees preserving parent incidence (including layer-1
relabelings of an arbitrary composition `c₁` and iterated wreath-product symmetries on higher
layers) preserves all threshold-set cardinalities and yields the identical monomial exponent set.
-/
theorem layeredTree_monomialExponents_eq_of_iso {n : ℕ} (T₁ T₂ : Matrix.LayeredTree n)
    (σ : (i : Fin (n + 1)) → Fin (T₁.width i) ≃ Fin (T₂.width i))
    (hpar : ∀ (i : Fin n) (b : Fin (T₁.width i.succ)),
      σ i.castSucc (T₁.parent i b) = T₂.parent i (σ i.succ b)) :
    T₁.monomialExponents = T₂.monomialExponents := by
  have hts : ∀ (i : Fin (n + 1)) (d : Fin n → ℕ) (a : Fin (T₁.width i)),
      a ∈ T₁.thresholdSet i d ↔ σ i a ∈ T₂.thresholdSet i d := by
    intro i
    induction i using Fin.reverseInduction with
    | last => intro d a; simp
    | cast j ih =>
      intro d a; rw [T₁.mem_thresholdSet_castSucc, T₂.mem_thresholdSet_castSucc]
      have hcard : (T₁.children j a ∩ T₁.thresholdSet j.succ d).card =
          (T₂.children j (σ j.castSucc a) ∩ T₂.thresholdSet j.succ d).card := by
        refine Finset.card_nbij' (σ j.succ) (σ j.succ).symm ?_ ?_
          (fun b _ ↦ (σ j.succ).symm_apply_apply b)
          (fun b _ ↦ (σ j.succ).apply_symm_apply b)
        · intro b hb
          simp only [Finset.mem_coe, Finset.mem_inter, Matrix.LayeredTree.mem_children] at hb ⊢
          exact ⟨(hpar j b).symm.trans (congrArg (σ j.castSucc) hb.1), (ih d b).mp hb.2⟩
        · intro b hb
          simp only [Finset.mem_coe, Finset.mem_inter, Matrix.LayeredTree.mem_children] at hb ⊢
          have h1 : σ j.castSucc (T₁.parent j ((σ j.succ).symm b)) = σ j.castSucc a := by
            rw [hpar j, (σ j.succ).apply_symm_apply, hb.1]
          exact ⟨(σ j.castSucc).injective h1,
            (ih d _).mpr (by rw [(σ j.succ).apply_symm_apply]; exact hb.2)⟩
      rw [hcard]
  ext m; simp only [Matrix.LayeredTree.mem_monomialExponents]
  have hcard0 : (T₁.thresholdSet 0 (fun r ↦ m r.succ + 1)).card =
      (T₂.thresholdSet 0 (fun r ↦ m r.succ + 1)).card := by
    refine Finset.card_nbij' (σ 0) (σ 0).symm ?_ ?_
      (fun a _ ↦ (σ 0).symm_apply_apply a) (fun a _ ↦ (σ 0).apply_symm_apply a)
    · intro a ha; exact (hts 0 _ a).mp ha
    · intro a ha; exact (hts 0 _ _).mpr (by rw [(σ 0).apply_symm_apply]; exact ha)
  rw [hcard0]

/-- Block-isomorphism invariance of `DegeneracyGraphData.monomialExponents` across all layers
(Section 7.1, lines 1054--1056). -/
theorem monomialExponents_eq_of_block_iso {n : ℕ} (G₁ G₂ : DegeneracyGraphData n)
    (σ : (i : Fin (n + 1)) → Fin (G₁.dim i) ≃ Fin (G₂.dim i))
    (hblock : ∀ (i : Fin n) (a : Fin (G₁.dim i.castSucc)) (b : Fin (G₁.dim i.succ)),
      b ∈ G₁.block i a ↔ σ i.succ b ∈ G₂.block i (σ i.castSucc a)) :
    G₁.monomialExponents = G₂.monomialExponents := by
  refine layeredTree_monomialExponents_eq_of_iso G₁.toLayeredTree G₂.toLayeredTree σ fun i b ↦ ?_
  have hb1 : b ∈ G₁.block i (G₁.parentOf i b) := (G₁.mem_block_iff_parentOf_eq i _ b).mpr rfl
  exact ((G₂.mem_block_iff_parentOf_eq i _ _).mp ((hblock i _ b).mp hb1)).symm

/-- Layer-1 permutation invariance for `L = 2` (Section 7.1, lines 1051--1056): any permutation
`σ` of layer 1 aligning `G₂.partSize 0` with `G₁.partSize 0` yields the identical monomial
exponent set. -/
theorem monomialExponents_eq_of_perm_partSize_L2 (G₁ G₂ : DegeneracyGraphData 1)
    (hdim : G₁.dim = G₂.dim) (σ : Equiv.Perm (Fin (G₁.dim 0)))
    (hpart : ∀ a : Fin (G₁.dim 0),
      G₂.partSize 0 (Fin.cast (congrFun hdim 0) a) = G₁.partSize 0 (σ a)) :
    G₁.monomialExponents = G₂.monomialExponents := by
  let e₀ : Fin (G₁.dim 0) ≃ Fin (G₂.dim 0) := σ.symm.trans (finCongr (congrFun hdim 0))
  have hpart' : ∀ a : Fin (G₁.dim 0), G₂.partSize 0 (e₀ a) = G₁.partSize 0 a := fun a ↦ by
    simpa [e₀] using hpart (σ.symm a)
  ext m; simp only [DegeneracyGraphData.mem_monomialExponents]
  have hfun : (fun r : Fin 1 ↦ m r.succ + 1) = ![m 1 + 1] := by ext r; fin_cases r; rfl
  rw [hfun, thresholdSet_L2_eq_filter, thresholdSet_L2_eq_filter]
  simp_rw [G₁.card_block, G₂.card_block]
  have hcard :
      (Finset.univ.filter fun a : Fin (G₁.dim 0) ↦ m 1 + 1 ≤ G₁.partSize 0 a).card =
        (Finset.univ.filter fun a : Fin (G₂.dim 0) ↦ m 1 + 1 ≤ G₂.partSize 0 a).card := by
    refine Finset.card_nbij' e₀ e₀.symm ?_ ?_
      (fun a _ ↦ e₀.symm_apply_apply a) (fun a _ ↦ e₀.apply_symm_apply a)
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rwa [hpart' a]
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rwa [← hpart' (e₀.symm a), e₀.apply_symm_apply]
  rw [hcard]

/-! #### Section 7.2: Order Ideal Property and Polynomial Quotient Presentation -/

/-- Threshold subset antitonicity (Section 7.2, line 1070): lowering thresholds enlarges
`S^{(i)}_{[d]}`. -/
theorem thresholdSet_antitone {n : ℕ} (G : DegeneracyGraphData n) (i : Fin (n + 1))
    {a b : Fin n → ℕ} (h : ∀ r, b r ≤ a r) : G.thresholdSet i a ⊆ G.thresholdSet i b :=
  G.toLayeredTree.thresholdSet_antitone i h

/-- Cardinality antitonicity of threshold subsets (Section 7.2, line 1075). -/
theorem card_thresholdSet_antitone {n : ℕ} (G : DegeneracyGraphData n) (i : Fin (n + 1))
    {a b : Fin n → ℕ} (h : ∀ r, b r ≤ a r) :
    (G.thresholdSet i a).card ≤ (G.thresholdSet i b).card :=
  Finset.card_le_card (thresholdSet_antitone G i h)

/-- Order ideal (downward-closed) property of `G.monomialExponents` under the coordinatewise
partial order on `Fin (n + 1) → ℕ` (Section 7.2, lines 1062 and 1083). -/
theorem isLowerSet_monomialExponents {n : ℕ} (G : DegeneracyGraphData n) :
    IsLowerSet (G.monomialExponents : Set (Fin (n + 1) → ℕ)) :=
  G.toLayeredTree.isLowerSet_monomialExponents

section PolynomialQuotient

variable {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
variable [FiniteDimensional K A] [IsSemisimpleRing A] [Nontrivial A] {n : ℕ}

/-- Canonical multivariate polynomial evaluation homomorphism `K[X₁, ..., X_L] →ₐ[K] A` sending
`X_k` to the generator `T.gen k` (Section 7.2, lines 1086--1092). -/
@[expose] noncomputable def evalGenAlgHom (T : CassGeneratorTower K A n) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] A := MvPolynomial.aeval T.gen

/-- Evaluation of `evalGenAlgHom` on a coordinate indeterminate `X k` yields `T.gen k`. -/
@[simp]
theorem evalGenAlgHom_X (T : CassGeneratorTower K A n) (k : Fin (n + 1)) :
    evalGenAlgHom T (MvPolynomial.X k) = T.gen k := MvPolynomial.aeval_X T.gen k

/-- Evaluation of `evalGenAlgHom` on a polynomial monomial `∏ k, X k ^ m k` yields
`genMonomial T.gen m`. -/
theorem evalGenAlgHom_monomial (T : CassGeneratorTower K A n) (m : Fin (n + 1) → ℕ) :
    evalGenAlgHom T (∏ k : Fin (n + 1), MvPolynomial.X k ^ m k) = genMonomial T.gen m := by
  simp [evalGenAlgHom, genMonomial_def, map_prod]

/-- Surjectivity of `evalGenAlgHom T : K[X₁, ..., X_L] →ₐ[K] A` (Section 7.2, lines 1086--1092).
-/
theorem evalGenAlgHom_surjective (T : CassGeneratorTower K A n) :
    Function.Surjective (evalGenAlgHom T) := by
  rw [← AlgHom.range_eq_top, evalGenAlgHom, MvPolynomial.aeval_range, T.adjoin_range_eq_top]

/-- Canonical polynomial quotient isomorphism
`K[X₁, ..., X_L] / ker(evalGenAlgHom T) ≃ₐ[K] A` (Section 7.2, lines 1086--1092). -/
noncomputable def quotientKerEvalGenAlgEquiv (T : CassGeneratorTower K A n) :
    (MvPolynomial (Fin (n + 1)) K ⧸ RingHom.ker (evalGenAlgHom T)) ≃ₐ[K] A :=
  Ideal.quotientKerAlgEquivOfSurjective (evalGenAlgHom_surjective T)

/-- Action of `quotientKerEvalGenAlgEquiv` on a coset `Ideal.Quotient.mk _ p`. -/
@[simp]
theorem quotientKerEvalGenAlgEquiv_mk (T : CassGeneratorTower K A n)
    (p : MvPolynomial (Fin (n + 1)) K) :
    quotientKerEvalGenAlgEquiv T (Ideal.Quotient.mk _ p) = MvPolynomial.aeval T.gen p :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (evalGenAlgHom_surjective T) p

end PolynomialQuotient

/-! #### Section 7.3: Dependence on the Order of Generators -/

/-- Permuting the ordering of generators preserves the generated algebra
`Algebra.adjoin K (Set.range gen)` (Section 7.3, lines 1103--1105). -/
theorem adjoin_range_comp_perm {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {n : ℕ} (gen : Fin (n + 1) → A) (σ : Equiv.Perm (Fin (n + 1))) :
    Algebra.adjoin K (Set.range (gen ∘ σ)) = Algebra.adjoin K (Set.range gen) := by
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

/-- Any finite direct product `Fin m → K` of a field `K` is a semisimple ring. -/
theorem isSemisimpleRing_fin_fun (K : Type*) [Field K] (m : ℕ) :
    IsSemisimpleRing (Fin m → K) :=
  IsArtinianRing.isSemisimpleRing_of_isReduced (Fin m → K)

/-- Concrete witness of generator-order dependence (Section 7.3, lines 1101--1105): in the
4-dimensional CASS algebra `Fin 4 → AlgebraicClosure ℚ`, the generating pair
`C₁ = ![0, 0, 1, 1]` and `C₂ = ![0, 1, 0, 2]` yields two valid `L = 2` towers `T₁` for
`(C₁, C₂)` and `T₂` for `(C₂, C₁)` with the same final algebra dimension `4`, different
first-layer dimensions `T₁.dim 0 = 2 ≠ 3 = T₂.dim 0`, and distinct monomial exponent sets
`T₁.degeneracyGraph.monomialExponents ≠ T₂.degeneracyGraph.monomialExponents`. -/
theorem generator_order_dependence_witness :
    let K := AlgebraicClosure ℚ
    have : IsSemisimpleRing (Fin 4 → K) := isSemisimpleRing_fin_fun K 4
    let C₁ : Fin 4 → K := ![0, 0, 1, 1]
    let C₂ : Fin 4 → K := ![0, 1, 0, 2]
    ∃ (T₁ T₂ : CassGeneratorTower K (Fin 4 → K) 1),
      T₁.gen = ![C₁, C₂] ∧ T₂.gen = ![C₂, C₁] ∧
      T₁.dim 0 = 2 ∧ T₂.dim 0 = 3 ∧ T₁.dim 0 ≠ T₂.dim 0 ∧
      T₁.dim 1 = 4 ∧ T₂.dim 1 = 4 ∧
      T₁.degeneracyGraph.monomialExponents ≠ T₂.degeneracyGraph.monomialExponents := by
  intro K _ C₁ C₂
  let one4 : Fin 4 → K := ![1, 1, 1, 1]
  have hone4 : (1 : Fin 4 → K) = one4 := by ext i; fin_cases i <;> rfl
  have htop1 : Algebra.adjoin K (Set.range (![C₁, C₂] : Fin 2 → Fin 4 → K)) = ⊤ := by
    rw [eq_top_iff]; intro f _
    let S := Algebra.adjoin K (Set.range (![C₁, C₂] : Fin 2 → Fin 4 → K))
    have hC₁ : C₁ ∈ S := Algebra.subset_adjoin ⟨0, rfl⟩
    have hC₂ : C₂ ∈ S := Algebra.subset_adjoin ⟨1, rfl⟩
    have hsingle : ∀ i : Fin 4, Pi.single i (1 : K) ∈ S := fun i ↦ by
      fin_cases i
      · convert S.mul_mem (S.sub_mem S.one_mem hC₁) (S.sub_mem S.one_mem hC₂)
        rw [hone4]; ext j; fin_cases j <;> simp [one4, C₁, C₂]
      · convert S.mul_mem (S.sub_mem S.one_mem hC₁) hC₂
        rw [hone4]; ext j; fin_cases j <;> simp [one4, C₁, C₂]
      · convert S.sub_mem hC₁ (S.smul_mem (S.mul_mem hC₁ hC₂) (2 : K)⁻¹)
        ext j; fin_cases j <;> simp [C₁, C₂]
      · convert S.smul_mem (S.mul_mem hC₁ hC₂) (2 : K)⁻¹
        ext j; fin_cases j <;> simp [C₁, C₂]
    rw [show f = ∑ i : Fin 4, f i • Pi.single i (1 : K) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    exact S.sum_mem fun i _ ↦ S.smul_mem (hsingle i) (f i)
  have htop2 : Algebra.adjoin K (Set.range (![C₂, C₁] : Fin 2 → Fin 4 → K)) = ⊤ := by
    rw [show (![C₂, C₁] : Fin 2 → Fin 4 → K) = (![C₁, C₂] : Fin 2 → Fin 4 → K) ∘ Equiv.swap 0 1 by
      ext i; fin_cases i <;> rfl, adjoin_range_comp_perm, htop1]
  let E₁ : Subalgebra K (Fin 4 → K) :=
    { carrier := { f | f 0 = f 1 ∧ f 2 = f 3 }
      mul_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩, one_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩, zero_mem' := ⟨rfl, rfl⟩
      algebraMap_mem' := fun _ ↦ ⟨rfl, rfl⟩ }
  have hsub1 : genSubalgebra K ![C₁, C₂] 0 = E₁ := by
    rw [genSubalgebra_zero]; apply le_antisymm
    · rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact ⟨rfl, rfl⟩
    · intro f hf
      have hC₁ : C₁ ∈ Algebra.adjoin K ({C₁} : Set (Fin 4 → K)) := Algebra.subset_adjoin rfl
      rw [show f = f 0 • (1 - C₁) + f 2 • C₁ by
        rw [hone4]; ext i; fin_cases i <;> simp [one4, C₁, hf.1, hf.2]]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.sub_mem _
        (Subalgebra.one_mem _) hC₁) _) (Subalgebra.smul_mem _ hC₁ _)
  let E₂ : Subalgebra K (Fin 4 → K) :=
    { carrier := { f | f 0 = f 2 }
      mul_mem' := fun {a b} ha hb ↦ show a 0 * b 0 = a 2 * b 2 by rw [ha, hb], one_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ show a 0 + b 0 = a 2 + b 2 by rw [ha, hb], zero_mem' := rfl
      algebraMap_mem' := fun _ ↦ rfl }
  have hsub2 : genSubalgebra K ![C₂, C₁] 0 = E₂ := by
    rw [genSubalgebra_zero]; apply le_antisymm
    · rw [Algebra.adjoin_le_iff]; rintro _ rfl; rfl
    · intro f hf
      let S₂ := Algebra.adjoin K ({C₂} : Set (Fin 4 → K))
      have hC₂ : C₂ ∈ S₂ := Algebra.subset_adjoin rfl
      let u₀ : Fin 4 → K := (2 : K)⁻¹ • ((C₂ - 1) * (C₂ - (2 : K) • 1))
      let u₁ : Fin 4 → K := -(C₂ * (C₂ - (2 : K) • 1))
      let u₂ : Fin 4 → K := (2 : K)⁻¹ • (C₂ * (C₂ - 1))
      have hu₀ : u₀ ∈ S₂ := S₂.smul_mem
        (S₂.mul_mem (S₂.sub_mem hC₂ S₂.one_mem) (S₂.sub_mem hC₂ (S₂.smul_mem S₂.one_mem _))) _
      have hu₁ : u₁ ∈ S₂ :=
        S₂.neg_mem (S₂.mul_mem hC₂ (S₂.sub_mem hC₂ (S₂.smul_mem S₂.one_mem _)))
      have hu₂ : u₂ ∈ S₂ := S₂.smul_mem (S₂.mul_mem hC₂ (S₂.sub_mem hC₂ S₂.one_mem)) _
      have hdecomp : f = f 0 • u₀ + f 1 • u₁ + f 3 • u₂ := by
        have hu0 : u₀ = ![1, 0, 1, 0] := by
          dsimp only [u₀]; rw [hone4]; ext i; fin_cases i <;> simp [one4, C₂]
        have hu1 : u₁ = ![0, 1, 0, 0] := by
          dsimp only [u₁]; rw [hone4]; ext i; fin_cases i <;> simp [one4, C₂]; norm_num
        have hu2 : u₂ = ![0, 0, 0, 1] := by
          dsimp only [u₂]; rw [hone4]; ext i; fin_cases i <;> simp [one4, C₂]; norm_num
        rw [hu0, hu1, hu2]; ext i; fin_cases i <;> simp [show f 2 = f 0 from hf.symm]
      rw [hdecomp]
      exact S₂.add_mem (S₂.add_mem (S₂.smul_mem hu₀ _) (S₂.smul_mem hu₁ _)) (S₂.smul_mem hu₂ _)
  let eqv1 : E₁ ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun f ↦ ![f.1 0, f.1 2], invFun := fun v ↦ ⟨![v 0, v 0, v 1, v 1], ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun f ↦ Subtype.ext (by ext i; fin_cases i <;> simp [f.2.1, f.2.2])
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  let eqv2 : E₂ ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun f ↦ ![f.1 0, f.1 1, f.1 3], invFun := fun v ↦ ⟨![v 0, v 1, v 0, v 2], rfl⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun f ↦ Subtype.ext (by ext i; fin_cases i <;> first | rfl | exact f.2)
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  have hfr10 : Module.finrank K (genSubalgebra K ![C₁, C₂] 0) = 2 := by
    rw [hsub1, eqv1.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hfr20 : Module.finrank K (genSubalgebra K ![C₂, C₁] 0) = 3 := by
    rw [hsub2, eqv2.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hfr_last : ∀ g : Fin 2 → Fin 4 → K, Algebra.adjoin K (Set.range g) = ⊤ →
      Module.finrank K (genSubalgebra K g 1) = 4 := fun g hg ↦ by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, genSubalgebra_last, hg,
      Subalgebra.topEquiv.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hfr11 : Module.finrank K (genSubalgebra K ![C₁, C₂] 1) = 4 := hfr_last _ htop1
  have hfr21 : Module.finrank K (genSubalgebra K ![C₂, C₁] 1) = 4 := hfr_last _ htop2
  let T₁ : CassGeneratorTower K (Fin 4 → K) 1 :=
    { gen := ![C₁, C₂], adjoin_range_eq_top := htop1
      finrank_strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  let T₂ : CassGeneratorTower K (Fin 4 → K) 1 :=
    { gen := ![C₂, C₁], adjoin_range_eq_top := htop2
      finrank_strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  have hmem_iff : ∀ T : CassGeneratorTower K (Fin 4 → K) 1,
      (![2, 0] : Fin 2 → ℕ) ∈ T.degeneracyGraph.monomialExponents ↔ 2 < T.dim 0 := fun T ↦ by
    rw [DegeneracyGraphData.mem_monomialExponents]
    have hts : T.degeneracyGraph.thresholdSet 0 (fun r : Fin 1 ↦ (![2, 0] : Fin 2 → ℕ) r.succ + 1) =
        Finset.univ :=
      T.degeneracyGraph.toLayeredTree.thresholdSet_eq_univ_of_le_one 0 fun r ↦ by
        fin_cases r; decide
    rw [hts, Finset.card_univ, Fintype.card_fin, T.degeneracyGraph_dim]; rfl
  have hneExp : T₁.degeneracyGraph.monomialExponents ≠ T₂.degeneracyGraph.monomialExponents := by
    intro heq
    have h1 : 2 < T₁.dim 0 := (hmem_iff T₁).mp (heq ▸ (hmem_iff T₂).mpr (by
      change 2 < Module.finrank K (genSubalgebra K ![C₂, C₁] 0); omega))
    change 2 < Module.finrank K (genSubalgebra K ![C₁, C₂] 0) at h1; omega
  exact ⟨T₁, T₂, rfl, rfl, hfr10, hfr20,
    by change Module.finrank K (genSubalgebra K ![C₁, C₂] 0) ≠
        Module.finrank K (genSubalgebra K ![C₂, C₁] 0); omega,
    hfr11, hfr21, hneExp⟩

end MonomialBasisProperties

end Papers.arxiv_2603_05259
