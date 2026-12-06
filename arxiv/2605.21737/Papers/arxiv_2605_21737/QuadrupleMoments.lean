module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737, https://arxiv.org/abs/2605.21737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21737.Defs
public import Papers.arxiv_2605_21737.PrimeShells
public import Papers.arxiv_2605_21737.SmoothPairsAndDivisors

/-!
# Quadruple Correlation Concentration Bounds (Equations (8)–(9))

This module formalizes the second-moment concentration estimates for the four-tuple correlation
sums `crossCorrelationSum` and `sameShellLindSum` under `bernoulliSubsetMeasure N p`,
corresponding to Equations (8) and (9) (`\label{eqn: concentration}` and
`\label{eqn: concentration 2}`) of Max Wenqiang Xu's paper *Escaping Chaos in Random Multiplicative
Functions* (`arXiv:2605.21737`).

By splitting both quadruple index sets into diagonal pairs (`crossDiagTuples`) and off-diagonal
pairs (`crossOffTuples`, `lindOffTuples`), using zero-expectation cancellation of unpaired 8-tuples
(`integral_list_prod_centeredWeight_eq_zero_of_count_eq_one`), pairing rigidity
(`IsPairedQuadruples`), and the subpolynomial divisor cardinality bounds from
`SmoothPairsAndDivisors`, both second moments normalized by $(\rho_N(1-\rho_N)N)^4$ tend to `0`
whenever $\rho_N(1-\rho_N)N \to \infty$.

## Main declarations

- `Papers.arxiv_2605_21737.integral_sq_crossCorrelationSum_le`
- `Papers.arxiv_2605_21737.integral_sq_sameShellLindSum_le`
- `Papers.arxiv_2605_21737.tendsto_integral_sq_crossCorrelationSum_div`
- `Papers.arxiv_2605_21737.tendsto_integral_sq_sameShellLindSum_div`

## Source correspondence

Corresponds to Section 2 Equations (8)–(9) (`\label{eqn: concentration}`, `main.tex:267-282`) of
`arXiv:2605.21737`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set SteinhausMultiplicative
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_21737

private def quadTerm (w : ℕ → ℝ) (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  w t.1.1 * w t.1.2 * w t.2.1 * w t.2.2

private def tupleList (t : (ℕ × ℕ) × (ℕ × ℕ)) : List ℕ :=
  [t.1.1, t.1.2, t.2.1, t.2.2]

private lemma tupleList_coe_eq (t : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tupleList t : Multiset ℕ) = tupleMultiset t := by
  rw [tupleMultiset_def]
  rfl

private lemma tupleList_append_coe (t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)) :
    ((tupleList t₁ ++ tupleList t₂ : List ℕ) : Multiset ℕ) =
      tupleMultiset t₁ + tupleMultiset t₂ := by
  rw [← tupleList_coe_eq, ← tupleList_coe_eq]
  rfl

private lemma toFinset_append_tupleList (t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)) :
    (tupleList t₁ ++ tupleList t₂).toFinset = (tupleMultiset t₁ + tupleMultiset t₂).toFinset := by
  ext x
  rw [List.mem_toFinset, Multiset.mem_toFinset, ← tupleList_append_coe]
  exact (Multiset.mem_coe (a := x) (l := tupleList t₁ ++ tupleList t₂)).symm

private lemma count_append_tupleList (t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)) (x : ℕ) :
    (tupleList t₁ ++ tupleList t₂).count x = (tupleMultiset t₁ + tupleMultiset t₂).count x := by
  rw [← tupleList_append_coe]
  exact (Multiset.coe_count x (tupleList t₁ ++ tupleList t₂)).symm

private lemma quadTerm_mul_quadTerm (w : ℕ → ℝ) (t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)) :
    quadTerm w t₁ * quadTerm w t₂ = ((tupleList t₁ ++ tupleList t₂).map w).prod := by
  simp only [quadTerm, tupleList, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  ring

private lemma mem_Icc_of_mem_tupleList_cross {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ crossTuples N) {x : ℕ} (hx : x ∈ tupleList t) : x ∈ Finset.Icc 1 N := by
  rw [mem_crossTuples] at ht
  simp only [tupleList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr (by tauto)

private lemma crossCorrelationSum_eq_sum_crossTuples (N : ℕ) (w : ℕ → ℝ) :
    crossCorrelationSum N w = ∑ t ∈ crossTuples N, quadTerm w t := by
  rw [crossCorrelationSum_def, sum_crossTuples_eq_nested]
  simp only [quadTerm]

private lemma sameShellLindSum_eq_sum_lindTuples (N : ℕ) (w : ℕ → ℝ) :
    sameShellLindSum N w = ∑ t ∈ lindTuples N, quadTerm w t := by
  rw [sameShellLindSum_def, sum_lindTuples_eq_nested]
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦
    Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  have hiff : (n₁ * n₂ = m₁ * m₂ ∧ m₁ ≠ n₁ ∧ m₂ ≠ n₂ ∧
      m₁.maxPrimeFac = n₁.maxPrimeFac ∧ n₁.maxPrimeFac = m₂.maxPrimeFac ∧
      m₂.maxPrimeFac = n₂.maxPrimeFac) ↔
      (n₁ * n₂ = m₁ * m₂ ∧ m₁ ≠ n₁ ∧ m₂ ≠ n₂ ∧
      m₁.maxPrimeFac = n₁.maxPrimeFac ∧ m₂.maxPrimeFac = n₂.maxPrimeFac ∧
      n₁.maxPrimeFac = n₂.maxPrimeFac) :=
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h6, h5.trans h6⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h6.trans h5.symm, h5⟩⟩
  simp only [hiff, quadTerm]

private lemma crossDiagTuples_ne_fst_snd {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ crossDiagTuples N) : t.1.1 ≠ t.1.2 := by
  rw [mem_crossDiagTuples, mem_crossTuples] at ht
  intro h
  exact ht.1.2.2.2.2.2.1 (ht.2.1.trans h.symm)

private lemma toFinset_append_crossDiagTuples {N : ℕ} {t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht₁ : t₁ ∈ crossDiagTuples N) (ht₂ : t₂ ∈ crossDiagTuples N) :
    (tupleList t₁ ++ tupleList t₂).toFinset =
      ({t₁.1.1, t₁.1.2} : Finset ℕ) ∪ {t₂.1.1, t₂.1.2} := by
  have hd1 : t₁.2.1 = t₁.1.2 ∧ t₁.2.2 = t₁.1.1 := (mem_crossDiagTuples.mp ht₁).2
  have hd2 : t₂.2.1 = t₂.1.2 ∧ t₂.2.2 = t₂.1.1 := (mem_crossDiagTuples.mp ht₂).2
  ext x
  simp only [List.mem_toFinset, List.mem_append, tupleList, hd1.1, hd1.2, hd2.1, hd2.2,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.union_sdiff_self_eq_union (s := s) (t := t),
    Finset.sum_union disjoint_sdiff_self_right]
  exact add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ hf _)

private lemma integral_sq_sum_crossDiagTuples_le (N : ℕ) (p : I) :
    ∫ b, (∑ t ∈ crossDiagTuples N, quadTerm (centeredWeight N (p : ℝ) b) t) ^ 2
        ∂bernoulliSubsetMeasure N p ≤
      ((crossDiagTuples N).card : ℝ) ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4 +
        4 * (N : ℝ) * ((crossDiagTuples N).card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 3 +
        2 * ((crossDiagTuples N).card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by
  classical
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  let D := crossDiagTuples N
  let DD := D ×ˢ D
  let cardOf : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun t₁ t₂ ↦
    (tupleList t₁ ++ tupleList t₂).toFinset.card
  let P4 := DD.filter fun p₂ ↦ cardOf p₂.1 p₂.2 = 4
  let P3 := DD.filter fun p₂ ↦ cardOf p₂.1 p₂.2 = 3
  let P2 := DD.filter fun p₂ ↦ cardOf p₂.1 p₂.2 ≤ 2
  have hsq : ∀ b : Finset.Icc 1 N → Bool,
      (∑ t ∈ D, quadTerm (centeredWeight N (p : ℝ) b) t) ^ 2 =
        ∑ q ∈ DD, ((tupleList q.1 ++ tupleList q.2).map
          (centeredWeight N (p : ℝ) b)).prod := fun b ↦ by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, quadTerm_mul_quadTerm]
    rw [← Finset.sum_product']
  change ∫ b, (∑ t ∈ D, quadTerm (centeredWeight N (p : ℝ) b) t) ^ 2
      ∂bernoulliSubsetMeasure N p ≤ _
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
  have hcount_ge2 : ∀ t₁ ∈ D, ∀ t₂ ∈ D,
      ∀ x ∈ tupleList t₁ ++ tupleList t₂, 2 ≤ (tupleList t₁ ++ tupleList t₂).count x := by
    intro t₁ ht₁ t₂ ht₂ x hx
    rw [mem_crossDiagTuples] at ht₁ ht₂
    have hcount_pair : ∀ t : (ℕ × ℕ) × (ℕ × ℕ), t.2.1 = t.1.2 → t.2.2 = t.1.1 →
        ∀ y : ℕ, (tupleList t).count y = 2 * [t.1.1, t.1.2].count y := fun t h1 h2 y ↦ by
      simp only [tupleList, h1, h2, List.count_cons, List.count_nil]
      ring
    rw [List.count_append, hcount_pair t₁ ht₁.2.1 ht₁.2.2, hcount_pair t₂ ht₂.2.1 ht₂.2.2]
    have h12 : 1 ≤ [t₁.1.1, t₁.1.2].count x + [t₂.1.1, t₂.1.2].count x := by
      rw [List.mem_append] at hx
      rcases hx with h | h
      · have hmem : x ∈ [t₁.1.1, t₁.1.2] := by
          simp only [tupleList, ht₁.2.1, ht₁.2.2, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with rfl | rfl | rfl | rfl <;> tauto
        exact Nat.le_add_right_of_le (List.count_pos_iff.mpr hmem)
      · have hmem : x ∈ [t₂.1.1, t₂.1.2] := by
          simp only [tupleList, ht₂.2.1, ht₂.2.2, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with rfl | rfl | rfl | rfl <;> tauto
        exact Nat.le_add_left_of_le (List.count_pos_iff.mpr hmem)
    omega
  have hmem_icc : ∀ t₁ ∈ D, ∀ t₂ ∈ D,
      ∀ x ∈ tupleList t₁ ++ tupleList t₂, x ∈ Finset.Icc 1 N := by
    intro t₁ ht₁ t₂ ht₂ x hx
    rw [List.mem_append] at hx
    rcases hx with h | h
    · exact mem_Icc_of_mem_tupleList_cross (mem_crossDiagTuples.mp ht₁).1 h
    · exact mem_Icc_of_mem_tupleList_cross (mem_crossDiagTuples.mp ht₂).1 h
  have hcard_le4 : ∀ q ∈ DD, cardOf q.1 q.2 ≤ 4 := fun q hq ↦ by
    rw [Finset.mem_product] at hq
    dsimp only [cardOf]
    rw [toFinset_append_crossDiagTuples hq.1 hq.2]
    calc (({q.1.1.1, q.1.1.2} : Finset ℕ) ∪ {q.2.1.1, q.2.1.2}).card
        ≤ ({q.1.1.1, q.1.1.2} : Finset ℕ).card + ({q.2.1.1, q.2.1.2} : Finset ℕ).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + 2 := add_le_add Finset.card_le_two Finset.card_le_two
      _ = 4 := rfl
  have hsplit : (∑ q ∈ DD, ∫ b, ((tupleList q.1 ++ tupleList q.2).map
        (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p) ≤
      (∑ _q ∈ P4, ((p : ℝ) * (1 - (p : ℝ))) ^ 4) +
        (∑ _q ∈ P3, ((p : ℝ) * (1 - (p : ℝ))) ^ 3) +
        (∑ _q ∈ P2, ((p : ℝ) * (1 - (p : ℝ))) ^ 2) := by
    have hpart : DD ⊆ P4 ∪ (P3 ∪ P2) := fun q hq ↦ by
      have hc : cardOf q.1 q.2 ≤ 4 := hcard_le4 q hq
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter]
      by_cases h4 : cardOf q.1 q.2 = 4
      · exact Or.inl ⟨hq, h4⟩
      · by_cases h3 : cardOf q.1 q.2 = 3
        · exact Or.inr (Or.inl ⟨hq, h3⟩)
        · exact Or.inr (Or.inr ⟨hq, by omega⟩)
    have h_abs : ∑ q ∈ DD, ∫ b, ((tupleList q.1 ++ tupleList q.2).map
          (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p ≤
        ∑ q ∈ P4 ∪ (P3 ∪ P2), |∫ b, ((tupleList q.1 ++ tupleList q.2).map
          (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p| := by
      calc ∑ q ∈ DD, ∫ b, ((tupleList q.1 ++ tupleList q.2).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p
          ≤ ∑ q ∈ DD, |∫ b, ((tupleList q.1 ++ tupleList q.2).map
              (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ q ∈ P4 ∪ (P3 ∪ P2), |∫ b, ((tupleList q.1 ++ tupleList q.2).map
              (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p| :=
            Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ ↦ abs_nonneg _
    have hp1p_nn : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp h1p
    have hpow_mono : ∀ {a b : ℕ}, a ≤ b →
        ((p : ℝ) * (1 - (p : ℝ))) ^ b ≤ ((p : ℝ) * (1 - (p : ℝ))) ^ a := fun hab ↦
      pow_le_pow_of_le_one hp1p_nn (by nlinarith [p.2.1, p.2.2]) hab
    have hP4 : ∑ q ∈ P4, |∫ b, ((tupleList q.1 ++ tupleList q.2).map
          (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p| ≤
        ∑ _q ∈ P4, ((p : ℝ) * (1 - (p : ℝ))) ^ 4 := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_filter, Finset.mem_product] at hq
      have hbd := abs_integral_list_prod_centeredWeight_le p
        (hmem_icc q.1 hq.1.1 q.2 hq.1.2) (hcount_ge2 q.1 hq.1.1 q.2 hq.1.2)
      exact hbd.trans_eq (by dsimp only [cardOf] at hq; rw [hq.2])
    have hP3 : ∑ q ∈ P3, |∫ b, ((tupleList q.1 ++ tupleList q.2).map
          (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p| ≤
        ∑ _q ∈ P3, ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_filter, Finset.mem_product] at hq
      have hbd := abs_integral_list_prod_centeredWeight_le p
        (hmem_icc q.1 hq.1.1 q.2 hq.1.2) (hcount_ge2 q.1 hq.1.1 q.2 hq.1.2)
      exact hbd.trans_eq (by dsimp only [cardOf] at hq; rw [hq.2])
    have hP2 : ∑ q ∈ P2, |∫ b, ((tupleList q.1 ++ tupleList q.2).map
          (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p| ≤
        ∑ _q ∈ P2, ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_filter, Finset.mem_product] at hq
      have hbd := abs_integral_list_prod_centeredWeight_le p
        (hmem_icc q.1 hq.1.1 q.2 hq.1.2) (hcount_ge2 q.1 hq.1.1 q.2 hq.1.2)
      have hc2 : 2 ≤ cardOf q.1 q.2 := by
        have hsub : ({q.1.1.1, q.1.1.2} : Finset ℕ) ⊆
            (tupleList q.1 ++ tupleList q.2).toFinset := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [List.mem_toFinset, List.mem_append]
          left
          rcases hx with rfl | rfl <;> simp [tupleList]
        have h2c : ({q.1.1.1, q.1.1.2} : Finset ℕ).card = 2 :=
          Finset.card_pair (crossDiagTuples_ne_fst_snd hq.1.1)
        exact h2c ▸ Finset.card_le_card hsub
      exact hbd.trans (hpow_mono hc2)
    have hunion1 : ∑ q ∈ P4 ∪ (P3 ∪ P2), |∫ b, ((tupleList q.1 ++ tupleList q.2).map
          (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p| ≤
        (∑ q ∈ P4, |∫ b, ((tupleList q.1 ++ tupleList q.2).map
          (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p|) +
          ((∑ q ∈ P3, |∫ b, ((tupleList q.1 ++ tupleList q.2).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p|) +
            (∑ q ∈ P2, |∫ b, ((tupleList q.1 ++ tupleList q.2).map
              (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p|)) :=
      (sum_union_le_of_nonneg (fun _ ↦ abs_nonneg _)).trans
        (add_le_add le_rfl (sum_union_le_of_nonneg (fun _ ↦ abs_nonneg _)))
    linarith [h_abs, hunion1, hP4, hP3, hP2]
  have hP4_card : P4.card ≤ D.card ^ 2 := by
    calc P4.card ≤ DD.card := Finset.card_filter_le _ _
      _ = D.card ^ 2 := by rw [Finset.card_product, sq]
  have hP3_card : P3.card ≤ 4 * N * D.card := by
    let B := D.biUnion fun t₁ ↦
      ((Finset.range 4) ×ˢ Finset.Icc 1 N).image fun pk ↦
        if pk.1 = 0 then (t₁, ((t₁.1.1, pk.2), (pk.2, t₁.1.1)))
        else if pk.1 = 1 then (t₁, ((t₁.1.2, pk.2), (pk.2, t₁.1.2)))
        else if pk.1 = 2 then (t₁, ((pk.2, t₁.1.1), (t₁.1.1, pk.2)))
        else (t₁, ((pk.2, t₁.1.2), (t₁.1.2, pk.2)))
    have hsub : P3 ⊆ B := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      have ht1 : q.1 ∈ D := hq.1.1
      have ht2 : q.2 ∈ D := hq.1.2
      have hd2 : q.2.2.1 = q.2.1.2 ∧ q.2.2.2 = q.2.1.1 := (mem_crossDiagTuples.mp ht2).2
      have hct2 := mem_crossTuples.mp (mem_crossDiagTuples.mp ht2).1
      have hne1 := crossDiagTuples_ne_fst_snd ht1
      have hne2 := crossDiagTuples_ne_fst_snd ht2
      have hmem_t1 : q.2.1.1 ∈ ({q.1.1.1, q.1.1.2} : Finset ℕ) ∨
          q.2.1.2 ∈ ({q.1.1.1, q.1.1.2} : Finset ℕ) := by
        by_contra hnot
        push Not at hnot
        have hdisj : Disjoint ({q.1.1.1, q.1.1.2} : Finset ℕ) ({q.2.1.1, q.2.1.2} : Finset ℕ) := by
          rw [Finset.disjoint_right]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hnot ⊢
          rcases hx with rfl | rfl
          · exact fun h ↦ absurd h hnot.1
          · exact fun h ↦ absurd h hnot.2
        have htofin := toFinset_append_crossDiagTuples ht1 ht2
        have hc4 : cardOf q.1 q.2 = 4 := by
          dsimp only [cardOf]
          rw [htofin, Finset.card_union_of_disjoint hdisj, Finset.card_pair hne1,
            Finset.card_pair hne2]
        have h3 := hq.2
        omega
      refine Finset.mem_biUnion.mpr ⟨q.1, ht1, Finset.mem_image.mpr ?_⟩
      rcases hmem_t1 with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · refine ⟨(0, q.2.1.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_Icc.mpr hct2.2.1⟩, ?_⟩
          have ht2_eq : q.2 = ((q.1.1.1, q.2.1.2), (q.2.1.2, q.1.1.1)) := by
            ext <;> simp [h, hd2.1, hd2.2]
          simp [← ht2_eq]
        · refine ⟨(1, q.2.1.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_Icc.mpr hct2.2.1⟩, ?_⟩
          have ht2_eq : q.2 = ((q.1.1.2, q.2.1.2), (q.2.1.2, q.1.1.2)) := by
            ext <;> simp [h, hd2.1, hd2.2]
          simp [← ht2_eq]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · refine ⟨(2, q.2.1.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_Icc.mpr hct2.1⟩, ?_⟩
          have ht2_eq : q.2 = ((q.2.1.1, q.1.1.1), (q.1.1.1, q.2.1.1)) := by
            ext <;> simp [h, hd2.1, hd2.2]
          simp [← ht2_eq]
        · refine ⟨(3, q.2.1.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_Icc.mpr hct2.1⟩, ?_⟩
          have ht2_eq : q.2 = ((q.2.1.1, q.1.1.2), (q.1.1.2, q.2.1.1)) := by
            ext <;> simp [h, hd2.1, hd2.2]
          simp [← ht2_eq]
    calc P3.card ≤ B.card := Finset.card_le_card hsub
      _ ≤ ∑ _t₁ ∈ D, (((Finset.range 4) ×ˢ Finset.Icc 1 N).image _).card := Finset.card_biUnion_le
      _ ≤ ∑ _t₁ ∈ D, ((Finset.range 4) ×ˢ Finset.Icc 1 N).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = 4 * N * D.card := by
          simp [Finset.sum_const, Finset.card_product]
          ring
  have hP2_card : P2.card ≤ 2 * D.card := by
    let B := D.biUnion fun t₁ ↦
      ({(t₁, ((t₁.1.1, t₁.1.2), (t₁.1.2, t₁.1.1))),
        (t₁, ((t₁.1.2, t₁.1.1), (t₁.1.1, t₁.1.2)))} : Finset _)
    have hsub : P2 ⊆ B := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      have ht1 : q.1 ∈ D := hq.1.1
      have ht2 : q.2 ∈ D := hq.1.2
      have hd2 : q.2.2.1 = q.2.1.2 ∧ q.2.2.2 = q.2.1.1 := (mem_crossDiagTuples.mp ht2).2
      have hne1 := crossDiagTuples_ne_fst_snd ht1
      have hne2 := crossDiagTuples_ne_fst_snd ht2
      have hsub2 : ({q.2.1.1, q.2.1.2} : Finset ℕ) ⊆ {q.1.1.1, q.1.1.2} := by
        by_contra hnot
        rw [Finset.not_subset] at hnot
        rcases hnot with ⟨x, hx2, hx1⟩
        have hsub3 : insert x ({q.1.1.1, q.1.1.2} : Finset ℕ) ⊆
            (tupleList q.1 ++ tupleList q.2).toFinset := by
          intro y hy
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
          rw [List.mem_toFinset, List.mem_append]
          rcases hy with rfl | rfl | rfl
          · right
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
            rcases hx2 with rfl | rfl <;> simp [tupleList]
          · left; simp [tupleList]
          · left; simp [tupleList]
        have hc3 : 3 ≤ cardOf q.1 q.2 := by
          have := Finset.card_le_card hsub3
          rw [Finset.card_insert_of_notMem hx1, Finset.card_pair hne1] at this
          exact this
        have hle2 := hq.2
        omega
      have h21_mem : q.2.1.1 ∈ ({q.1.1.1, q.1.1.2} : Finset ℕ) :=
        hsub2 (Finset.mem_insert_self _ _)
      have h22_mem : q.2.1.2 ∈ ({q.1.1.1, q.1.1.2} : Finset ℕ) :=
        hsub2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h21_mem h22_mem
      refine Finset.mem_biUnion.mpr ⟨q.1, ht1, ?_⟩
      rcases h21_mem with h1 | h1 <;> rcases h22_mem with h2 | h2
      · exact absurd (h1.trans h2.symm) hne2
      · have heq : q.2 = ((q.1.1.1, q.1.1.2), (q.1.1.2, q.1.1.1)) := by
          ext <;> simp [h1, h2, hd2.1, hd2.2]
        simp [← heq]
      · have heq : q.2 = ((q.1.1.2, q.1.1.1), (q.1.1.1, q.1.1.2)) := by
          ext <;> simp [h1, h2, hd2.1, hd2.2]
        simp [← heq]
      · exact absurd (h1.trans h2.symm) hne2
    calc P2.card ≤ B.card := Finset.card_le_card hsub
      _ ≤ ∑ t₁ ∈ D, ({(t₁, ((t₁.1.1, t₁.1.2), (t₁.1.2, t₁.1.1))),
            (t₁, ((t₁.1.2, t₁.1.1), (t₁.1.1, t₁.1.2)))} : Finset _).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _t₁ ∈ D, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
      _ = 2 * D.card := by simp [Finset.sum_const, mul_comm]
  have hsum4 : ∑ _q ∈ P4, ((p : ℝ) * (1 - (p : ℝ))) ^ 4 ≤
      (D.card : ℝ) ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP4_card) (by positivity)
  have hsum3 : ∑ _q ∈ P3, ((p : ℝ) * (1 - (p : ℝ))) ^ 3 ≤
      4 * (N : ℝ) * (D.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP3_card) (by positivity)
  have hsum2 : ∑ _q ∈ P2, ((p : ℝ) * (1 - (p : ℝ))) ^ 2 ≤
      2 * (D.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP2_card) (by positivity)
  linarith

private lemma paired_abs_integral_le {N : ℕ} (p : I) {t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht₁ : t₁ ∈ crossOffTuples N) (ht₂ : t₂ ∈ crossOffTuples N) (hp_pair : IsPairedQuadruples t₁ t₂)
    {k : ℕ} (hcard : (tupleMultiset t₁ + tupleMultiset t₂).toFinset.card = k) :
    ∫ b, ((tupleList t₁ ++ tupleList t₂).map (centeredWeight N (p : ℝ) b)).prod
        ∂bernoulliSubsetMeasure N p ≤
      ((p : ℝ) * (1 - (p : ℝ))) ^ k := by
  have hL : ∀ n ∈ tupleList t₁ ++ tupleList t₂, n ∈ Finset.Icc 1 N := fun n hn ↦ by
    rw [List.mem_append] at hn
    rcases hn with h | h
    · exact mem_Icc_of_mem_tupleList_cross (mem_crossOffTuples.mp ht₁).1 h
    · exact mem_Icc_of_mem_tupleList_cross (mem_crossOffTuples.mp ht₂).1 h
  have hc2 : ∀ n ∈ tupleList t₁ ++ tupleList t₂,
      2 ≤ (tupleList t₁ ++ tupleList t₂).count n := fun n hn ↦ by
    have hne1 := (isPairedQuadruples_iff.mp hp_pair) n
    have hpos : 1 ≤ (tupleList t₁ ++ tupleList t₂).count n := List.count_pos_iff.mpr hn
    rw [count_append_tupleList] at hpos ⊢
    omega
  calc ∫ b, ((tupleList t₁ ++ tupleList t₂).map (centeredWeight N (p : ℝ) b)).prod
        ∂bernoulliSubsetMeasure N p
      ≤ |∫ b, ((tupleList t₁ ++ tupleList t₂).map (centeredWeight N (p : ℝ) b)).prod
          ∂bernoulliSubsetMeasure N p| := le_abs_self _
    _ ≤ ((p : ℝ) * (1 - (p : ℝ))) ^ (tupleList t₁ ++ tupleList t₂).toFinset.card :=
        abs_integral_list_prod_centeredWeight_le p hL hc2
    _ = ((p : ℝ) * (1 - (p : ℝ))) ^ k := by rw [toFinset_append_tupleList, hcard]

private lemma integral_sq_sum_subset_crossOffTuples_le (N : ℕ) (p : I)
    {S : Finset ((ℕ × ℕ) × (ℕ × ℕ))} (hS : S ⊆ crossOffTuples N) :
    ∫ b, (∑ t ∈ S, quadTerm (centeredWeight N (p : ℝ) b) t) ^ 2
        ∂bernoulliSubsetMeasure N p ≤
      24 * (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ) *
          ((p : ℝ) * (1 - (p : ℝ))) ^ 4 +
        81 * (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ) *
          ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := by
  classical
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hsq : ∀ b : Finset.Icc 1 N → Bool,
      (∑ t ∈ S, quadTerm (centeredWeight N (p : ℝ) b) t) ^ 2 =
        ∑ t₁ ∈ S, ∑ t₂ ∈ S, ((tupleList t₁ ++ tupleList t₂).map
          (centeredWeight N (p : ℝ) b)).prod := fun b ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t₂ _ ↦ quadTerm_mul_quadTerm _ t₁ t₂
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
  have hrow : ∀ t₁ ∈ S,
      ∫ b, (∑ t₂ ∈ S, ((tupleList t₁ ++ tupleList t₂).map
          (centeredWeight N (p : ℝ) b)).prod) ∂bernoulliSubsetMeasure N p =
        ∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
          ∫ b, ((tupleList t₁ ++ tupleList t₂).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p := fun t₁ ht₁ ↦ by
    rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _,
      ← Finset.sum_filter_add_sum_filter_not S (fun t₂ ↦ IsPairedQuadruples t₁ t₂)]
    have hzero : ∑ t₂ ∈ S.filter (fun t₂ ↦ ¬ IsPairedQuadruples t₁ t₂),
        ∫ b, ((tupleList t₁ ++ tupleList t₂).map
          (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p = 0 := by
      refine Finset.sum_eq_zero fun t₂ ht₂ ↦ ?_
      rw [Finset.mem_filter] at ht₂
      have hnot := ht₂.2
      rw [isPairedQuadruples_iff] at hnot
      push Not at hnot
      obtain ⟨x₀, hx₀⟩ := hnot
      have hcount1 : (tupleList t₁ ++ tupleList t₂).count x₀ = 1 :=
        (count_append_tupleList t₁ t₂ x₀).trans hx₀
      have hL : ∀ n ∈ tupleList t₁ ++ tupleList t₂, n ∈ Finset.Icc 1 N := fun n hn ↦ by
        rw [List.mem_append] at hn
        rcases hn with h | h
        · exact mem_Icc_of_mem_tupleList_cross (mem_crossOffTuples.mp (hS ht₁)).1 h
        · exact mem_Icc_of_mem_tupleList_cross (mem_crossOffTuples.mp (hS ht₂.1)).1 h
      exact integral_list_prod_centeredWeight_eq_zero_of_count_eq_one p hL hcount1
    rw [hzero, add_zero]
  rw [Finset.sum_congr rfl hrow,
    ← Finset.sum_filter_add_sum_filter_not S (fun t₁ ↦ (tupleMultiset t₁).Nodup)]
  have h4 : (∑ t₁ ∈ S.filter (fun t₁ ↦ (tupleMultiset t₁).Nodup),
        ∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
          ∫ b, ((tupleList t₁ ++ tupleList t₂).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p) ≤
      24 * (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ) *
        ((p : ℝ) * (1 - (p : ℝ))) ^ 4 := by
    have h_inner : ∀ t₁ ∈ S.filter (fun t₁ ↦ (tupleMultiset t₁).Nodup),
        (∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
          ∫ b, ((tupleList t₁ ++ tupleList t₂).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p) ≤
          24 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4 := fun t₁ ht₁ ↦ by
      rw [Finset.mem_filter] at ht₁
      have hterm : ∀ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
          ∫ b, ((tupleList t₁ ++ tupleList t₂).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p ≤
            ((p : ℝ) * (1 - (p : ℝ))) ^ 4 := fun t₂ ht₂ ↦ by
        rw [Finset.mem_filter] at ht₂
        exact paired_abs_integral_le p (hS ht₁.1) (hS ht₂.1) ht₂.2
          (paired_of_nodup_eq_multiset ht₁.2 ht₂.2).2
      have hcard_le24 : (S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂)).card ≤ 24 := by
        have hsub : S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂) ⊆
            (crossOffTuples N).filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂) :=
          Finset.filter_subset_filter _ hS
        exact (Finset.card_le_card hsub).trans (card_filter_paired_of_nodup_le N ht₁.2)
      calc (∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
            ∫ b, ((tupleList t₁ ++ tupleList t₂).map
              (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p)
          ≤ ∑ _t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
              ((p : ℝ) * (1 - (p : ℝ))) ^ 4 := Finset.sum_le_sum hterm
        _ = ((S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂)).card : ℝ) *
              ((p : ℝ) * (1 - (p : ℝ))) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 24 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le24) (by positivity)
    have hsub1 : S.filter (fun t₁ ↦ (tupleMultiset t₁).Nodup) ⊆
        (crossOffTuples N).filter (fun t₁ ↦ (tupleMultiset t₁).Nodup) :=
      Finset.filter_subset_filter _ hS
    calc (∑ t₁ ∈ S.filter (fun t₁ ↦ (tupleMultiset t₁).Nodup),
          ∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
            ∫ b, ((tupleList t₁ ++ tupleList t₂).map
              (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p)
        ≤ ∑ _t₁ ∈ S.filter (fun t₁ ↦ (tupleMultiset t₁).Nodup),
            (24 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4) := Finset.sum_le_sum h_inner
      _ = ((S.filter (fun t₁ ↦ (tupleMultiset t₁).Nodup)).card : ℝ) *
            (24 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ) *
            (24 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub1)) (by positivity)
      _ = 24 * (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ) *
            ((p : ℝ) * (1 - (p : ℝ))) ^ 4 := by ring
  have h3 : (∑ t₁ ∈ S.filter (fun t₁ ↦ ¬ (tupleMultiset t₁).Nodup),
        ∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
          ∫ b, ((tupleList t₁ ++ tupleList t₂).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p) ≤
      81 * (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ) *
        ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := by
    have h_inner : ∀ t₁ ∈ S.filter (fun t₁ ↦ ¬ (tupleMultiset t₁).Nodup),
        (∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
          ∫ b, ((tupleList t₁ ++ tupleList t₂).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p) ≤
          81 * ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := fun t₁ ht₁ ↦ by
      rw [Finset.mem_filter] at ht₁
      have hc3_t1 : (tupleMultiset t₁).toFinset.card = 3 := by
        rcases crossOffTuples_distinct_dichotomy (hS ht₁.1) with ⟨hnd, _⟩ | h3 | h3
        · exact absurd hnd ht₁.2
        · exact h3.2.2.2.2
        · exact h3.2.2.2.2
      have hterm : ∀ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
          ∫ b, ((tupleList t₁ ++ tupleList t₂).map
            (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p ≤
            ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := fun t₂ ht₂ ↦ by
        rw [Finset.mem_filter] at ht₂
        exact paired_abs_integral_le p (hS ht₁.1) (hS ht₂.1) ht₂.2
          (toFinset_append_tupleList t₁ t₂ ▸
            (toFinset_add_eq_of_paired_card_three (hS ht₁.1) hc3_t1 (hS ht₂.1) ht₂.2).2)
      have hcard_le81 : (S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂)).card ≤ 81 := by
        have hsub : S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂) ⊆
            (crossOffTuples N).filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂) :=
          Finset.filter_subset_filter _ hS
        exact (Finset.card_le_card hsub).trans
          (card_filter_paired_of_card_three_le (hS ht₁.1) hc3_t1)
      calc (∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
            ∫ b, ((tupleList t₁ ++ tupleList t₂).map
              (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p)
          ≤ ∑ _t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
              ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := Finset.sum_le_sum hterm
        _ = ((S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂)).card : ℝ) *
              ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 81 * ((p : ℝ) * (1 - (p : ℝ))) ^ 3 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le81) (by positivity)
    have hsub1 : S.filter (fun t₁ ↦ ¬ (tupleMultiset t₁).Nodup) ⊆
        (crossOffTuples N).filter (fun t₁ ↦ ¬ (tupleMultiset t₁).Nodup) :=
      Finset.filter_subset_filter _ hS
    calc (∑ t₁ ∈ S.filter (fun t₁ ↦ ¬ (tupleMultiset t₁).Nodup),
          ∑ t₂ ∈ S.filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂),
            ∫ b, ((tupleList t₁ ++ tupleList t₂).map
              (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p)
        ≤ ∑ _t₁ ∈ S.filter (fun t₁ ↦ ¬ (tupleMultiset t₁).Nodup),
            (81 * ((p : ℝ) * (1 - (p : ℝ))) ^ 3) := Finset.sum_le_sum h_inner
      _ = ((S.filter (fun t₁ ↦ ¬ (tupleMultiset t₁).Nodup)).card : ℝ) *
            (81 * ((p : ℝ) * (1 - (p : ℝ))) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ) *
            (81 * ((p : ℝ) * (1 - (p : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub1)) (by positivity)
      _ = 81 * (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ) *
            ((p : ℝ) * (1 - (p : ℝ))) ^ 3 := by ring
  exact add_le_add h4 h3

private lemma integral_sq_add_le (N : ℕ) (p : I) (f g : (Finset.Icc 1 N → Bool) → ℝ) :
    ∫ b, (f b + g b) ^ 2 ∂bernoulliSubsetMeasure N p ≤
      2 * (∫ b, f b ^ 2 ∂bernoulliSubsetMeasure N p) +
        2 * (∫ b, g b ^ 2 ∂bernoulliSubsetMeasure N p) := by
  have hpt : ∀ b : Finset.Icc 1 N → Bool, (f b + g b) ^ 2 ≤ 2 * f b ^ 2 + 2 * g b ^ 2 := fun b ↦
    by nlinarith [sq_nonneg (f b - g b)]
  calc ∫ b, (f b + g b) ^ 2 ∂bernoulliSubsetMeasure N p
      ≤ ∫ b, (2 * f b ^ 2 + 2 * g b ^ 2) ∂bernoulliSubsetMeasure N p :=
        integral_mono (integrable_bernoulliSubsetMeasure N p _)
          (integrable_bernoulliSubsetMeasure N p _) hpt
    _ = 2 * (∫ b, f b ^ 2 ∂bernoulliSubsetMeasure N p) +
          2 * (∫ b, g b ^ 2 ∂bernoulliSubsetMeasure N p) := by
        rw [integral_add (integrable_bernoulliSubsetMeasure N p _)
          (integrable_bernoulliSubsetMeasure N p _), integral_const_mul, integral_const_mul]

/-- Explicit second-moment bound for `crossCorrelationSum N (centeredWeight N p b)` (Eq. (8)). -/
theorem integral_sq_crossCorrelationSum_le (N : ℕ) (p : I) :
    ∫ b, crossCorrelationSum N (centeredWeight N (p : ℝ) b) ^ 2 ∂bernoulliSubsetMeasure N p ≤
      2 * (((crossDiagTuples N).card : ℝ) ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4 +
          4 * (N : ℝ) * ((crossDiagTuples N).card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 3 +
          2 * ((crossDiagTuples N).card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 2) +
        2 * (24 * (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ) *
            ((p : ℝ) * (1 - (p : ℝ))) ^ 4 +
          81 * (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ) *
            ((p : ℝ) * (1 - (p : ℝ))) ^ 3) := by
  have hsplit : ∀ b : Finset.Icc 1 N → Bool,
      crossCorrelationSum N (centeredWeight N (p : ℝ) b) =
        (∑ t ∈ crossDiagTuples N, quadTerm (centeredWeight N (p : ℝ) b) t) +
          (∑ t ∈ crossOffTuples N, quadTerm (centeredWeight N (p : ℝ) b) t) := fun b ↦ by
    rw [crossCorrelationSum_eq_sum_crossTuples, ← crossDiagTuples_union_crossOffTuples N,
      Finset.sum_union (crossDiagTuples_disjoint_crossOffTuples N)]
  simp_rw [hsplit]
  have h1 := integral_sq_add_le N p
    (fun b ↦ ∑ t ∈ crossDiagTuples N, quadTerm (centeredWeight N (p : ℝ) b) t)
    (fun b ↦ ∑ t ∈ crossOffTuples N, quadTerm (centeredWeight N (p : ℝ) b) t)
  have h2 := integral_sq_sum_crossDiagTuples_le N p
  have h3 := integral_sq_sum_subset_crossOffTuples_le N p (Finset.Subset.refl _)
  linarith

/-- Explicit second-moment bound for `sameShellLindSum N (centeredWeight N p b)` (Eq. (9)). -/
theorem integral_sq_sameShellLindSum_le (N : ℕ) (p : I) :
    ∫ b, sameShellLindSum N (centeredWeight N (p : ℝ) b) ^ 2 ∂bernoulliSubsetMeasure N p ≤
      2 * (((crossDiagTuples N).card : ℝ) ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) ^ 4 +
          4 * (N : ℝ) * ((crossDiagTuples N).card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 3 +
          2 * ((crossDiagTuples N).card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 2) +
        2 * (24 * (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ) *
            ((p : ℝ) * (1 - (p : ℝ))) ^ 4 +
          81 * (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ) *
            ((p : ℝ) * (1 - (p : ℝ))) ^ 3) := by
  have hpart : crossDiagTuples N ∪ lindOffTuples N = lindTuples N := by
    ext t
    simp only [Finset.mem_union, mem_crossDiagTuples, mem_lindOffTuples]
    constructor
    · rintro (h | h)
      · exact mem_lindTuples_of_mem_crossDiagTuples (mem_crossDiagTuples.mpr h)
      · exact h.1
    · intro h
      by_cases hd : t.2.1 = t.1.2 ∧ t.2.2 = t.1.1
      · exact Or.inl ⟨(mem_lindTuples.mp h).1, hd⟩
      · exact Or.inr ⟨h, hd⟩
  have hdisj : Disjoint (crossDiagTuples N) (lindOffTuples N) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    rw [mem_crossDiagTuples] at h1
    rw [mem_lindOffTuples] at h2
    exact h2.2 h1.2
  have hsplit : ∀ b : Finset.Icc 1 N → Bool,
      sameShellLindSum N (centeredWeight N (p : ℝ) b) =
        (∑ t ∈ crossDiagTuples N, quadTerm (centeredWeight N (p : ℝ) b) t) +
          (∑ t ∈ lindOffTuples N, quadTerm (centeredWeight N (p : ℝ) b) t) := fun b ↦ by
    rw [sameShellLindSum_eq_sum_lindTuples, ← hpart, Finset.sum_union hdisj]
  simp_rw [hsplit]
  have h1 := integral_sq_add_le N p
    (fun b ↦ ∑ t ∈ crossDiagTuples N, quadTerm (centeredWeight N (p : ℝ) b) t)
    (fun b ↦ ∑ t ∈ lindOffTuples N, quadTerm (centeredWeight N (p : ℝ) b) t)
  have h2 := integral_sq_sum_crossDiagTuples_le N p
  have h3 := integral_sq_sum_subset_crossOffTuples_le N p (lindOffTuples_subset_crossOffTuples N)
  linarith

private lemma tendsto_rpow_neg_three_halves :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop

private def quadUpperBound (N : ℕ) (p : ℝ) : ℝ :=
  2 * (((crossDiagTuples N).card : ℝ) ^ 2 * (p * (1 - p)) ^ 4 +
      4 * (N : ℝ) * ((crossDiagTuples N).card : ℝ) * (p * (1 - p)) ^ 3 +
      2 * ((crossDiagTuples N).card : ℝ) * (p * (1 - p)) ^ 2) +
    2 * (24 * (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ) *
        (p * (1 - p)) ^ 4 +
      81 * (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ) *
        (p * (1 - p)) ^ 3)

private lemma quadUpperBound_nonneg (N : ℕ) (p : I) :
    0 ≤ quadUpperBound N (p : ℝ) := by
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  dsimp only [quadUpperBound]
  positivity

private lemma tendsto_quadUpperBound_div {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop) :
    Tendsto (fun N : ℕ ↦ quadUpperBound N (ρ N : ℝ) / ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) ^ 4)
      atTop (𝓝 0) := by
  obtain ⟨C4, hC4_pos, h4_bd⟩ := card_crossOffTuples_fourDistinct_le (1 / 2) (by norm_num)
  obtain ⟨C3, hC3_pos, h3_bd⟩ := card_crossOffTuples_threeDistinct_le (1 / 2) (by norm_num)
  let D_rat : ℕ → ℝ := fun N ↦ ((crossDiagTuples N).card : ℝ) / (N : ℝ) ^ 2
  let μ_N : ℕ → ℝ := fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N
  let B : ℕ → ℝ := fun N ↦
    2 * (D_rat N ^ 2 + 4 * D_rat N * (μ_N N)⁻¹ + 2 * D_rat N * ((μ_N N) ^ 2)⁻¹) +
      2 * (24 * C4 * (N : ℝ) ^ (-(3 / 2 : ℝ)) + 81 * C3 * (μ_N N)⁻¹ * (N : ℝ) ^ (-(3 / 2 : ℝ)))
  have hD_tend : Tendsto D_rat atTop (𝓝 0) := tendsto_card_crossDiagTuples_div_sq
  have hμ_inv : Tendsto (fun N : ℕ ↦ (μ_N N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hμ
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ D_rat N ^ 2) atTop (𝓝 0) := by simpa using hD_tend.pow 2
    have h2 : Tendsto (fun N : ℕ ↦ 4 * D_rat N * (μ_N N)⁻¹) atTop (𝓝 0) := by
      simpa using (hD_tend.const_mul 4).mul hμ_inv
    have h3 : Tendsto (fun N : ℕ ↦ 2 * D_rat N * ((μ_N N) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (hD_tend.const_mul 2).mul (hμ_inv.pow 2 |>.congr fun N ↦ by rw [inv_pow])
    have h4 : Tendsto (fun N : ℕ ↦ 24 * C4 * (N : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_three_halves.const_mul (24 * C4)
    have h5 : Tendsto (fun N : ℕ ↦ 81 * C3 * (μ_N N)⁻¹ * (N : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_assoc] using (hμ_inv.mul tendsto_rpow_neg_three_halves).const_mul (81 * C3)
    simpa [B] using ((h1.add h2).add h3 |>.const_mul 2).add ((h4.add h5).const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun N ↦
    div_nonneg (quadUpperBound_nonneg N (ρ N)) (by positivity)) ?_ hB_tend
  filter_upwards [eventually_ge_atTop 1, hμ.eventually_gt_atTop 0] with N hN1 hμ_pos
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hp : 0 ≤ (ρ N : ℝ) := (ρ N).2.1
  have h1p : 0 ≤ 1 - (ρ N : ℝ) := sub_nonneg.mpr (ρ N).2.2
  have hp1p_pos : 0 < (ρ N : ℝ) * (1 - (ρ N : ℝ)) := by
    have hp0 : 0 ≤ (ρ N : ℝ) * (1 - (ρ N : ℝ)) := mul_nonneg hp h1p
    by_contra hle
    have heq0 : (ρ N : ℝ) * (1 - (ρ N : ℝ)) = 0 := le_antisymm (le_of_not_gt hle) hp0
    rw [heq0, zero_mul] at hμ_pos
    exact lt_irrefl 0 hμ_pos
  have h_num4 := h4_bd N hN1
  have h_num3 := h3_bd N hN1
  have h_term4 : (N : ℝ) ^ (2 + (1 / 2 : ℝ)) = (N : ℝ) ^ 4 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h4eq : (N : ℝ) ^ (4 : ℕ) = (N : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 4]; norm_num
    rw [h4eq, ← Real.rpow_add hN_pos]
    congr 1; ring
  have h_term3 : (N : ℝ) ^ (1 + (1 / 2 : ℝ)) = (N : ℝ) ^ 3 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h3eq : (N : ℝ) ^ (3 : ℕ) = (N : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 3]; norm_num
    rw [h3eq, ← Real.rpow_add hN_pos]
    congr 1; ring
  have h_alg :
      (2 * (((crossDiagTuples N).card : ℝ) ^ 2 * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 4 +
          4 * (N : ℝ) * ((crossDiagTuples N).card : ℝ) * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 3 +
          2 * ((crossDiagTuples N).card : ℝ) * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 2) +
        2 * (24 * (C4 * (N : ℝ) ^ (2 + (1 / 2 : ℝ))) * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 4 +
          81 * (C3 * (N : ℝ) ^ (1 + (1 / 2 : ℝ))) * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 3)) /
        ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) ^ 4 = B N := by
    dsimp only [B, D_rat, μ_N]
    rw [h_term4, h_term3]
    set v : ℝ := (ρ N : ℝ) * (1 - (ρ N : ℝ))
    set n : ℝ := (N : ℝ)
    have hv_ne : v ≠ 0 := hp1p_pos.ne'
    have hn_ne : n ≠ 0 := hN_pos.ne'
    field_simp [hv_ne, hn_ne]
  calc quadUpperBound N (ρ N : ℝ) / ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) ^ 4
      ≤ (2 * (((crossDiagTuples N).card : ℝ) ^ 2 * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 4 +
          4 * (N : ℝ) * ((crossDiagTuples N).card : ℝ) * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 3 +
          2 * ((crossDiagTuples N).card : ℝ) * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 2) +
        2 * (24 * (C4 * (N : ℝ) ^ (2 + (1 / 2 : ℝ))) * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 4 +
          81 * (C3 * (N : ℝ) ^ (1 + (1 / 2 : ℝ))) * ((ρ N : ℝ) * (1 - (ρ N : ℝ))) ^ 3)) /
        ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) ^ 4 := by
        dsimp only [quadUpperBound]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        gcongr
    _ = B N := h_alg

/-- **Equation (8)**:
$$\frac{\mathbb{E}\bigl[\mathrm{crossCorrelationSum}(N, w_N)^2\bigr]}{(\rho_N(1-\rho_N)N)^4}
  \longrightarrow 0$$
whenever $\rho_N(1-\rho_N)N \to \infty$. -/
theorem tendsto_integral_sq_crossCorrelationSum_div {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop) :
    Tendsto
      (fun N : ℕ ↦
        (∫ b, crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2
          ∂bernoulliSubsetMeasure N (ρ N)) /
          ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) ^ 4)
      atTop (𝓝 0) :=
  squeeze_zero (fun N ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
    (fun N ↦ div_le_div_of_nonneg_right
      (by simpa [quadUpperBound] using integral_sq_crossCorrelationSum_le N (ρ N)) (by positivity))
    (tendsto_quadUpperBound_div hμ)

/-- **Equation (9)**:
$$\frac{\mathbb{E}\bigl[\mathrm{sameShellLindSum}(N, w_N)^2\bigr]}{(\rho_N(1-\rho_N)N)^4}
  \longrightarrow 0$$
whenever $\rho_N(1-\rho_N)N \to \infty$. -/
theorem tendsto_integral_sq_sameShellLindSum_div {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop) :
    Tendsto
      (fun N : ℕ ↦
        (∫ b, sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2
          ∂bernoulliSubsetMeasure N (ρ N)) /
          ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) ^ 4)
      atTop (𝓝 0) :=
  squeeze_zero (fun N ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
    (fun N ↦ div_le_div_of_nonneg_right
      (by simpa [quadUpperBound] using integral_sq_sameShellLindSum_le N (ρ N)) (by positivity))
    (tendsto_quadUpperBound_div hμ)

end Papers.arxiv_2605_21737

end
