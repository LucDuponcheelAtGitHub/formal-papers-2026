module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06706.ConnectorRouting
public import Papers.arxiv_2609_06706.PathConnecterProb

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Reservoir Path Connector Lemma

This module proves the probabilistic concentration bound for the random reservoir connector sample
in Chase Wilson's "Rainbow paths in directed graphs" (`arXiv:2609.06706v2`), together with its
deterministic forbidden-set avoidance corollary under standard Lean axioms.

## Main declarations

- `pathConnecterN0`: explicit vertex-count threshold for reservoir concentration.
- `lemma_path_connecter`: high-probability (`≥ 1 - η`) satisfaction of `IsPathConnecterSample`
  by independent `p`-random vertex and color reservoirs `(randV₀, randC₀)`.
- `exists_path_connecter_avoiding`: deterministic existence of reservoir sets `(V₀, C₀)`
  satisfying `IsPathConnecterSample` and avoiding prescribed forbidden vertex and color sets.

## Source correspondence

- `\label{path_connecter}` (`rainbow_path_final_paper.tex:166` and `:515-573`,
  `arXiv:2609.06706v2`).
- Forbidden-set avoidance application (`rainbow_path_final_paper.tex:630-635`,
  `arXiv:2609.06706v2`).

## Formalization Notes

None in this module (the scaled in-degree hypothesis `(τ + ν) * n ≤ inDegree v` inside
`IsPathConnecterSample` follows `rainbow_path_final_paper.tex:174`; see `ConnectorRouting.lean`
and `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2609_06706

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

public section

section ProbabilisticProof

/-- Explicit vertex-count threshold `n₀(ν, τ, α, p, M, η)` ensuring that the independent
`p`-random subsets `(randV₀ G c ω, randC₀ G c ω)` satisfy `IsPathConnecterSample` with probability
at least `1 - η`. -/
noncomputable def pathConnecterN0 (ν τ α p : ℝ) (M : ℕ) (η : ℝ) : ℕ :=
  let L := Nat.floor (1 / ν)
  let c_rate := min (p ^ 2 * α / 12) (p ^ 3 * ν / 192)
  let A : ℝ := ((L + 6 : ℕ) : ℝ)
  let K_const : ℝ := (3 * (M + 2) + 3 * L + 8 : ℕ)
  max (max (expanderReachN0 ν τ) (Nat.ceil ((8 / ν) ^ 2) + 1))
    (max
      (max (Nat.ceil ((96 / (p ^ 3 * ν)) ^ 2) + 1)
        (Nat.ceil (96 * K_const / (p ^ 3 * ν)) + 1))
      (max (Nat.ceil (6 * ((2 * M + 4 : ℕ) : ℝ) / (p ^ 2 * α)) + 1)
        (max (Nat.ceil ((6 / (p ^ 2 * α)) ^ 2) + 1)
          (Nat.ceil (24 * A / (c_rate ^ 4 * η)) + 1))))

private lemma sqrt_le_mul_self_of_inv_sq_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn1 : 1 ≤ n)
    (h : (1 / c) ^ 2 ≤ (n : ℝ)) : Real.sqrt (n : ℝ) ≤ c * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 : 1 / c ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ 1 / c by positivity)]
    exact Real.sqrt_le_sqrt h
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
  rw [mul_one_div_cancel (ne_of_gt hc)] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hsq_pos)
  rw [one_mul, mul_assoc, Real.mul_self_sqrt (le_of_lt hn_pos)] at h3
  exact h3

private lemma prob_good_ge_of_six_bad_families {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : ℕ} {c_rate η : ℝ}
    (hcrate : 0 < c_rate) (hη : 0 < η) (hn1 : 1 ≤ Fintype.card V)
    (hn_exp : 24 * ((L + 6 : ℕ) : ℝ) / (c_rate ^ 4 * η) ≤ (Fintype.card V : ℝ))
    {Good Bad1 : Set Ω} {Bad2a Bad2b Bad2c : V → Set Ω}
    {Bad3a : V × V → Set Ω} {Bad3b : (V × V) × Fin L → Set Ω}
    (hgood : (Bad1 ∪ (⋃ v : V, Bad2a v) ∪ (⋃ v : V, Bad2b v) ∪ (⋃ v : V, Bad2c v) ∪
      (⋃ q : V × V, Bad3a q) ∪ (⋃ q : (V × V) × Fin L, Bad3b q))ᶜ ⊆ Good)
    (h1 : μ.real Bad1 ≤ Real.exp (-c_rate * (Fintype.card V : ℝ)))
    (h2a : ∀ v, μ.real (Bad2a v) ≤ Real.exp (-c_rate * (Fintype.card V : ℝ)))
    (h2b : ∀ v, μ.real (Bad2b v) ≤ Real.exp (-c_rate * (Fintype.card V : ℝ)))
    (h2c : ∀ v, μ.real (Bad2c v) ≤ Real.exp (-c_rate * (Fintype.card V : ℝ)))
    (h3a : ∀ q, μ.real (Bad3a q) ≤ Real.exp (-c_rate * (Fintype.card V : ℝ)))
    (h3b : ∀ q, μ.real (Bad3b q) ≤ Real.exp (-c_rate * (Fintype.card V : ℝ))) :
    1 - η ≤ μ.real Good := by
  set n : ℝ := (Fintype.card V : ℝ)
  set A : ℝ := ((L + 6 : ℕ) : ℝ)
  set BadAll : Set Ω := Bad1 ∪ (⋃ v : V, Bad2a v) ∪ (⋃ v : V, Bad2b v) ∪ (⋃ v : V, Bad2c v) ∪
    (⋃ q : V × V, Bad3a q) ∪ (⋃ q : (V × V) × Fin L, Bad3b q)
  have hu1 := measureReal_union_le
    (Bad1 ∪ (⋃ v : V, Bad2a v) ∪ (⋃ v : V, Bad2b v) ∪ (⋃ v : V, Bad2c v) ∪
      (⋃ q : V × V, Bad3a q))
    (⋃ q : (V × V) × Fin L, Bad3b q) (μ := μ)
  have hu2 := measureReal_union_le
    (Bad1 ∪ (⋃ v : V, Bad2a v) ∪ (⋃ v : V, Bad2b v) ∪ (⋃ v : V, Bad2c v))
    (⋃ q : V × V, Bad3a q) (μ := μ)
  have hu3 := measureReal_union_le
    (Bad1 ∪ (⋃ v : V, Bad2a v) ∪ (⋃ v : V, Bad2b v))
    (⋃ v : V, Bad2c v) (μ := μ)
  have hu4 := measureReal_union_le (Bad1 ∪ (⋃ v : V, Bad2a v)) (⋃ v : V, Bad2b v) (μ := μ)
  have hu5 := measureReal_union_le Bad1 (⋃ v : V, Bad2a v) (μ := μ)
  have hi2a : μ.real (⋃ v : V, Bad2a v) ≤ n * Real.exp (-c_rate * n) := by
    calc μ.real (⋃ v : V, Bad2a v) ≤ ∑ v : V, μ.real (Bad2a v) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : V, Real.exp (-c_rate * n) := Finset.sum_le_sum fun v _ ↦ h2a v
      _ = n * Real.exp (-c_rate * n) := by simp [n]
  have hi2b : μ.real (⋃ v : V, Bad2b v) ≤ n * Real.exp (-c_rate * n) := by
    calc μ.real (⋃ v : V, Bad2b v) ≤ ∑ v : V, μ.real (Bad2b v) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : V, Real.exp (-c_rate * n) := Finset.sum_le_sum fun v _ ↦ h2b v
      _ = n * Real.exp (-c_rate * n) := by simp [n]
  have hi2c : μ.real (⋃ v : V, Bad2c v) ≤ n * Real.exp (-c_rate * n) := by
    calc μ.real (⋃ v : V, Bad2c v) ≤ ∑ v : V, μ.real (Bad2c v) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : V, Real.exp (-c_rate * n) := Finset.sum_le_sum fun v _ ↦ h2c v
      _ = n * Real.exp (-c_rate * n) := by simp [n]
  have hi3a : μ.real (⋃ q : V × V, Bad3a q) ≤ n ^ 2 * Real.exp (-c_rate * n) := by
    calc μ.real (⋃ q : V × V, Bad3a q)
        ≤ ∑ q : V × V, μ.real (Bad3a q) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _q : V × V, Real.exp (-c_rate * n) := Finset.sum_le_sum fun q _ ↦ h3a q
      _ = n ^ 2 * Real.exp (-c_rate * n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
          Nat.cast_mul]
        dsimp [n]; ring
  have hi3b : μ.real (⋃ q : (V × V) × Fin L, Bad3b q) ≤
      (L : ℝ) * n ^ 2 * Real.exp (-c_rate * n) := by
    calc μ.real (⋃ q : (V × V) × Fin L, Bad3b q)
        ≤ ∑ q : (V × V) × Fin L, μ.real (Bad3b q) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _q : (V × V) × Fin L, Real.exp (-c_rate * n) := Finset.sum_le_sum fun q _ ↦ h3b q
      _ = (L : ℝ) * n ^ 2 * Real.exp (-c_rate * n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        dsimp [n]; ring
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have h1_le_n3 : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ hn_ge1
  have hn_le_n3 : n ≤ n ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn_ge1 (show 1 ≤ 3 by omega)
  have hn2_le_n3 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn_ge1 (show 2 ≤ 3 by omega)
  have hcount : 1 + 3 * n + n ^ 2 + (L : ℝ) * n ^ 2 ≤ A * n ^ 3 := by
    have hL_mul : (L : ℝ) * n ^ 2 ≤ (L : ℝ) * n ^ 3 :=
      mul_le_mul_of_nonneg_left hn2_le_n3 (Nat.cast_nonneg L)
    have hA_eq : A = (L : ℝ) + 6 := by dsimp [A]; push_cast; ring
    rw [hA_eq]; linarith
  have hmul_exp := mul_le_mul_of_nonneg_right hcount (le_of_lt (Real.exp_pos (-c_rate * n)))
  have hBadAll_le : μ.real BadAll ≤ A * n ^ 3 * Real.exp (-c_rate * n) := by linarith
  have hdecay : A * n ^ 3 * Real.exp (-c_rate * n) ≤ η :=
    mul_pow_three_mul_exp_neg_le hcrate (by positivity) hη hn1 hn_exp
  have huniv_sub : (Set.univ : Set Ω) ⊆ Good ∪ BadAll := fun ω _ ↦ by
    by_cases hbad : ω ∈ BadAll
    · exact Or.inr hbad
    · exact Or.inl (hgood hbad)
  have h1_le : 1 ≤ μ.real Good + μ.real BadAll := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (Good ∪ BadAll) := measureReal_mono huniv_sub
      _ ≤ μ.real Good + μ.real BadAll := measureReal_union_le Good BadAll
  linarith

private lemma bound_bad2b {V α : Type*} [Fintype V]
    {G : Digraph V} {c : V → V → α} (hc : IsProperArcColoring G c)
    {ν α_deg : ℝ} {p_ui : unitInterval} {c_rate : ℝ}
    (hp0 : 0 < (p_ui : ℝ)) (hp1 : (p_ui : ℝ) ≤ 1) (hα0 : 0 < α_deg)
    (hn_pos : 0 < (Fintype.card V : ℝ))
    (hc1 : c_rate ≤ (p_ui : ℝ) ^ 2 * α_deg / 12) (v : V)
    (hdeg_v : α_deg * (Fintype.card V : ℝ) ≤ (G.outDegree v : ℝ)) :
    (piBernoulliMeasure (V ⊕ usedColors G c) p_ui).real
        {ω | (3 / 2) * ((p_ui : ℝ) * (G.outDegree v : ℝ)) <
          (#(by classical exact (iterRobustOut G ν v 0).filter fun w ↦ c v w ∈ randC₀ G c ω) : ℝ)} ≤
      Real.exp (-c_rate * (Fintype.card V : ℝ)) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set p : ℝ := (p_ui : ℝ)
  let P_meas := piBernoulliMeasure (V ⊕ usedColors G c) p_ui
  have : IsProbabilityMeasure P_meas := isProbabilityMeasure_piBernoulliMeasure _ p_ui
  change P_meas.real _ ≤ _
  set Nv := iterRobustOut G ν v 0
  let B : Nv → Finset (V ⊕ usedColors G c) := fun w ↦
    {Sum.inr ⟨c v w.1, mem_usedColors_iff.mpr ⟨v, w.1, mem_iterRobustOut_zero_iff.mp w.2, rfl⟩⟩}
  have hdisj : Set.Pairwise ((Finset.univ : Finset Nv) : Set Nv) fun w₁ w₂ ↦
      Disjoint (B w₁) (B w₂) := by
    intro w₁ _ w₂ _ hne
    simp only [B, Finset.disjoint_singleton]
    intro heq
    exact hne (Subtype.ext (hc.out_inj (mem_iterRobustOut_zero_iff.mp w₁.2)
      (mem_iterRobustOut_zero_iff.mp w₂.2) (congrArg Subtype.val (Sum.inr.inj heq))))
  have hch := measureReal_card_block_ge_le p_ui (Finset.univ : Finset Nv) B 1 hdisj
    (fun _ _ ↦ Finset.card_singleton _) (δ := 1 / 2) (by norm_num) (by norm_num)
  change P_meas.real _ ≤ _ at hch
  have hcard_univ : (#(Finset.univ : Finset Nv) : ℝ) = (G.outDegree v : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe, card_iterRobustOut_zero]
  refine le_trans ?_ (le_trans hch (Real.exp_le_exp.mpr ?_))
  · refine measureReal_mono fun ω hω ↦ ?_
    simp only [B, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, pow_one] at hω ⊢
    rw [hcard_univ]
    have hcard_eq : #((Finset.univ : Finset Nv).filter fun w : Nv ↦
        ω (Sum.inr ⟨c v w.1,
          mem_usedColors_iff.mpr ⟨v, w.1, mem_iterRobustOut_zero_iff.mp w.2, rfl⟩⟩) = 1) =
        #(Nv.filter fun w ↦ c v w ∈ randC₀ G c ω) := by
      refine Finset.card_bij (fun (w : Nv) _ ↦ w.1) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨w.2, (mem_randC₀_of_adj_iff (mem_iterRobustOut_zero_iff.mp w.2)).mpr hw⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        simp only [Finset.mem_filter] at hw
        exact ⟨⟨w, hw.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_randC₀_of_adj_iff (mem_iterRobustOut_zero_iff.mp hw.1)).mp hw.2⟩, rfl⟩
    rw [Finset.filter_congr_decidable, hcard_eq]
    change (1 + 1 / 2) * (p * (G.outDegree v : ℝ)) ≤ _
    linarith
  · rw [hcard_univ, pow_one]
    change -(p * (G.outDegree v : ℝ)) * (1 / 2) ^ 2 / 3 ≤ -c_rate * n
    have hp2 : p ^ 2 ≤ p := by nlinarith
    have h1 : p ^ 2 * α_deg * n / 12 ≤ p * (G.outDegree v : ℝ) / 12 := by
      have ha : p ^ 2 * (α_deg * n) ≤ p * (α_deg * n) :=
        mul_le_mul_of_nonneg_right hp2 (by positivity)
      have hb : p * (α_deg * n) ≤ p * (G.outDegree v : ℝ) :=
        mul_le_mul_of_nonneg_left hdeg_v (le_of_lt hp0)
      linarith
    have hcm := mul_le_mul_of_nonneg_right hc1 (le_of_lt hn_pos)
    linarith

private lemma bound_bad2c {V α : Type*} [Fintype V]
    {G : Digraph V} {c : V → V → α} (hc : IsProperArcColoring G c)
    {α_deg : ℝ} {p_ui : unitInterval} {c_rate : ℝ}
    (hn_pos : 0 < (Fintype.card V : ℝ))
    (hc1 : c_rate ≤ (p_ui : ℝ) ^ 2 * α_deg / 12) (v : V)
    (hdeg_v : α_deg * (Fintype.card V : ℝ) ≤ (G.outDegree v : ℝ)) :
    (piBernoulliMeasure (V ⊕ usedColors G c) p_ui).real
        {ω | (outDegreeVC G c v (randV₀ G c ω : Set V) (randC₀ G c ω : Set α) : ℝ) <
          (p_ui : ℝ) ^ 2 * (G.outDegree v : ℝ) / 3} ≤
      Real.exp (-c_rate * (Fintype.card V : ℝ)) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set p : ℝ := (p_ui : ℝ)
  let P_meas := piBernoulliMeasure (V ⊕ usedColors G c) p_ui
  have : IsProbabilityMeasure P_meas := isProbabilityMeasure_piBernoulliMeasure _ p_ui
  change P_meas.real _ ≤ _
  set Nv := iterRobustOut G 0 v 0
  let B : Nv → Finset (V ⊕ usedColors G c) := fun w ↦
    {Sum.inl w.1,
      Sum.inr ⟨c v w.1, mem_usedColors_iff.mpr ⟨v, w.1, mem_iterRobustOut_zero_iff.mp w.2, rfl⟩⟩}
  have hdisj : Set.Pairwise ((Finset.univ : Finset Nv) : Set Nv) fun w₁ w₂ ↦
      Disjoint (B w₁) (B w₂) := by
    intro w₁ _ w₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hne (Subtype.ext (Sum.inl.inj h))
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · have heq : c v w₁.1 = c v w₂.1 := congrArg Subtype.val (Sum.inr.inj h)
      exact hne (Subtype.ext (hc.out_inj (mem_iterRobustOut_zero_iff.mp w₁.2)
        (mem_iterRobustOut_zero_iff.mp w₂.2) heq))
  have hcardB : ∀ w ∈ (Finset.univ : Finset Nv), (B w).card = 2 := fun _ _ ↦
    Finset.card_pair Sum.inl_ne_inr
  have hch := measureReal_card_block_le_le p_ui (Finset.univ : Finset Nv) B 2 hdisj hcardB
    (δ := 2 / 3) (by norm_num)
  change P_meas.real _ ≤ _ at hch
  have hcard_univ : (#(Finset.univ : Finset Nv) : ℝ) = (G.outDegree v : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe, card_iterRobustOut_zero]
  refine le_trans ?_ (le_trans hch (Real.exp_le_exp.mpr ?_))
  · refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hcard_univ]
    have hcard_eq : #((Finset.univ : Finset Nv).filter fun w ↦ ∀ i ∈ B w, ω i = 1) =
        outDegreeVC G c v (randV₀ G c ω : Set V) (randC₀ G c ω : Set α) := by
      rw [outDegreeVC_eq_ncard, ← Set.ncard_coe_finset]
      have heq_set : (Finset.univ.filter fun w : V ↦
          G.Adj v w ∧ w ∈ (randV₀ G c ω : Set V) ∧ c v w ∈ (randC₀ G c ω : Set α)).card =
          ({w : V | G.Adj v w ∧ w ∈ (randV₀ G c ω : Set V) ∧
            c v w ∈ (randC₀ G c ω : Set α)}).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
      rw [Set.ncard_coe_finset, ← heq_set]
      refine Finset.card_bij (fun (w : Nv) _ ↦ w.1) ?_ ?_ ?_
      · intro w hw
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hw ⊢
        exact ⟨mem_iterRobustOut_zero_iff.mp w.2, mem_randV₀_iff.mpr hw.1,
          (mem_randC₀_of_adj_iff (mem_iterRobustOut_zero_iff.mp w.2)).mpr hw.2⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hw
        have hwNv : w ∈ Nv := mem_iterRobustOut_zero_iff.mpr hw.1
        refine ⟨⟨w, hwNv⟩, ?_, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨mem_randV₀_iff.mp hw.2.1, (mem_randC₀_of_adj_iff hw.1).mp hw.2.2⟩
    rw [Finset.filter_congr_decidable, hcard_eq]
    change _ ≤ (1 - 2 / 3) * (p ^ 2 * (G.outDegree v : ℝ))
    linarith
  · rw [hcard_univ]
    change -(p ^ 2 * (G.outDegree v : ℝ)) * (2 / 3) ^ 2 / 2 ≤ -c_rate * n
    rw [show -(p ^ 2 * (G.outDegree v : ℝ)) * (2 / 3) ^ 2 / 2 =
        -(2 / 9) * (p ^ 2 * (G.outDegree v : ℝ)) by ring]
    have h1 : p ^ 2 * (α_deg * n) ≤ p ^ 2 * (G.outDegree v : ℝ) :=
      mul_le_mul_of_nonneg_left hdeg_v (sq_nonneg p)
    have hcm := mul_le_mul_of_nonneg_right hc1 (le_of_lt hn_pos)
    have hcm' : c_rate * n ≤ (1 / 12) * (p ^ 2 * (α_deg * n)) := by
      have heq : p ^ 2 * α_deg / 12 * n = (1 / 12) * (p ^ 2 * (α_deg * n)) := by ring
      linarith
    have hnn : 0 ≤ p ^ 2 * (G.outDegree v : ℝ) := by positivity
    linarith

private lemma bound_bad3a {V α : Type*} [Fintype V]
    {G : Digraph V} {c : V → V → α} (hc : IsProperArcColoring G c)
    {ν : ℝ} {p_ui : unitInterval} {M L : ℕ} {c_rate : ℝ}
    (hp0 : 0 < (p_ui : ℝ)) (hn_pos : 0 < (Fintype.card V : ℝ))
    (hsqrt_8ν : Real.sqrt (Fintype.card V : ℝ) ≤ (ν / 8) * (Fintype.card V : ℝ))
    (hreq_le : (reqCandCount (Fintype.card V) (M + 1) L : ℝ) <
      ((p_ui : ℝ) ^ 3 * ν / 48) * (Fintype.card V : ℝ))
    (hc2 : c_rate ≤ (p_ui : ℝ) ^ 3 * ν / 192)
    (u v' : V) (hv'H : v' ∉ heavyConflictOut G c u)
    (hv'0 : v' ∈ G.robustOutNeighborhood (ν / 4) (iterRobustOut G ν u 0)) :
    (piBernoulliMeasure (V ⊕ usedColors G c) p_ui).real
        {ω | #(candTwoStep G c (randV₀ G c ω) (randC₀ G c ω) u v') <
          reqCandCount (Fintype.card V) (M + 1) L} ≤
      Real.exp (-c_rate * (Fintype.card V : ℝ)) := by
  classical
  set n_nat := Fintype.card V
  set n : ℝ := (n_nat : ℝ)
  set p : ℝ := (p_ui : ℝ)
  let P_meas := piBernoulliMeasure (V ⊕ usedColors G c) p_ui
  have : IsProbabilityMeasure P_meas := isProbabilityMeasure_piBernoulliMeasure _ p_ui
  change P_meas.real _ ≤ _
  set S_raw : Finset V := Finset.univ.filter fun w ↦
    G.Adj u w ∧ G.Adj w v' ∧ c u w ≠ c w v'
  have hSraw_card : (ν / 8) * n ≤ (#S_raw : ℝ) := by
    have hv'0_in : (ν / 4) * n ≤
        ((G.inNeighborSet v' ∩ (iterRobustOut G ν u 0 : Set V)).ncard : ℝ) :=
      Digraph.mem_robustOutNeighborhood_iff.mp hv'0
    have hv'H_lt : (#(colorConflictSet G c u v') : ℝ) < Real.sqrt n :=
      not_le.mp (hv'H ∘ mem_heavyConflictOut_iff.mpr)
    have hsub : G.inNeighborSet v' ∩ (iterRobustOut G ν u 0 : Set V) ⊆
        (S_raw : Set V) ∪ (colorConflictSet G c u v' : Set V) := by
      intro w ⟨hwin, hw0⟩
      have huw : G.Adj u w := mem_iterRobustOut_zero_iff.mp hw0
      by_cases heq : c u w = c w v'
      · exact Or.inr (Finset.mem_coe.mpr (mem_colorConflictSet_iff.mpr ⟨huw, hwin, heq⟩))
      · exact Or.inl (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw, hwin, heq⟩))
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_union_le (S_raw : Set V) (colorConflictSet G c u v' : Set V)
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at h2
    have hleR : ((G.inNeighborSet v' ∩ (iterRobustOut G ν u 0 : Set V)).ncard : ℝ) ≤
        (#S_raw : ℝ) + (#(colorConflictSet G c u v') : ℝ) := by
      exact_mod_cast le_trans h1 h2
    linarith
  have hf1 : Set.InjOn (fun w ↦ c u w) (S_raw : Set V) := fun w₁ hw₁ w₂ hw₂ heq ↦
    hc.out_inj (Finset.mem_filter.mp hw₁).2.1 (Finset.mem_filter.mp hw₂).2.1 heq
  have hf2 : Set.InjOn (fun w ↦ c w v') (S_raw : Set V) := fun w₁ hw₁ w₂ hw₂ heq ↦
    hc.in_inj (Finset.mem_filter.mp hw₁).2.2.1 (Finset.mem_filter.mp hw₂).2.2.1 heq
  obtain ⟨S', hS'_sub, hS'_card, hS'_pw⟩ :=
    exists_conflict_free_subset S_raw (fun w ↦ c u w) (fun w ↦ c w v') hf1 hf2
  have hS'_ge : (ν / 24) * n ≤ (#S' : ℝ) := by
    have hcast : (#S_raw : ℝ) ≤ 3 * (#S' : ℝ) := by exact_mod_cast hS'_card
    linarith
  let B : S' → Finset (V ⊕ usedColors G c) := fun w ↦
    have hw := (Finset.mem_filter.mp (hS'_sub w.2)).2
    {Sum.inl w.1,
      Sum.inr ⟨c u w.1, mem_usedColors_iff.mpr ⟨u, w.1, hw.1, rfl⟩⟩,
      Sum.inr ⟨c w.1 v', mem_usedColors_iff.mpr ⟨w.1, v', hw.2.1, rfl⟩⟩}
  have hdisj : Set.Pairwise ((Finset.univ : Finset S') : Set S') fun w₁ w₂ ↦
      Disjoint (B w₁) (B w₂) := by
    intro w₁ _ w₂ _ hne
    have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
    have hpw := hS'_pw w₁.2 w₂.2 hw12
    have h11 : c u w₁.1 ≠ c u w₂.1 := fun h ↦ hw12 (hf1 (hS'_sub w₁.2) (hS'_sub w₂.2) h)
    have h22 : c w₁.1 v' ≠ c w₂.1 v' := fun h ↦ hw12 (hf2 (hS'_sub w₁.2) (hS'_sub w₂.2) h)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h
    · exact hw12 (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact h11 (congrArg Subtype.val (Sum.inr.inj h))
    · exact hpw.1 (congrArg Subtype.val (Sum.inr.inj h))
    · exact Sum.inr_ne_inl h
    · exact hpw.2 (congrArg Subtype.val (Sum.inr.inj h))
    · exact h22 (congrArg Subtype.val (Sum.inr.inj h))
  have hcardB : ∀ w ∈ (Finset.univ : Finset S'), (B w).card = 3 := by
    intro w _
    have hw := (Finset.mem_filter.mp (hS'_sub w.2)).2
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      exact hw.2.2 (congrArg Subtype.val (Sum.inr.inj h))
    · simp
  have hch := measureReal_card_block_le_le p_ui (Finset.univ : Finset S') B 3 hdisj hcardB
    (δ := 1 / 2) (by norm_num)
  change P_meas.real _ ≤ _ at hch
  have hcard_univ : (#(Finset.univ : Finset S') : ℝ) = (#S' : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe]
  refine le_trans ?_ (le_trans hch (Real.exp_le_exp.mpr ?_))
  · refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hcard_univ, Finset.filter_congr_decidable]
    have hle_cand : #((Finset.univ : Finset S').filter fun w ↦ ∀ i ∈ B w, ω i = 1) ≤
        #(candTwoStep G c (randV₀ G c ω) (randC₀ G c ω) u v') := by
      have himg : #(((Finset.univ : Finset S').filter fun w ↦ ∀ i ∈ B w, ω i = 1).image
          Subtype.val) =
          #((Finset.univ : Finset S').filter fun w ↦ ∀ i ∈ B w, ω i = 1) :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [← himg]
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      have hwS := (Finset.mem_filter.mp (hS'_sub w.2)).2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hw
      rw [mem_candTwoStep_iff]
      exact ⟨hwS.1, hwS.2.1, hwS.2.2, mem_randV₀_iff.mpr hw.1,
        (mem_randC₀_of_adj_iff hwS.1).mpr hw.2.1, (mem_randC₀_of_adj_iff hwS.2.1).mpr hw.2.2⟩
    have hlt_R : (#((Finset.univ : Finset S').filter fun w ↦ ∀ i ∈ B w, ω i = 1) : ℝ) <
        (reqCandCount n_nat (M + 1) L : ℝ) :=
      Nat.cast_lt.mpr (lt_of_le_of_lt hle_cand hω)
    have hmu : (p ^ 3 * ν / 48) * n ≤ (1 - (1 / 2 : ℝ)) * (p ^ 3 * (#S' : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hS'_ge (show 0 ≤ p ^ 3 / 2 by positivity)
      linarith
    change _ ≤ (1 - (1 / 2 : ℝ)) * (p ^ 3 * (#S' : ℝ))
    linarith
  · rw [hcard_univ]
    change -(p ^ 3 * (#S' : ℝ)) * (1 / 2) ^ 2 / 2 ≤ -c_rate * n
    rw [show -(p ^ 3 * (#S' : ℝ)) * (1 / 2) ^ 2 / 2 = -(p ^ 3 / 8 * (#S' : ℝ)) by ring]
    have h1 := mul_le_mul_of_nonneg_left hS'_ge (show 0 ≤ p ^ 3 / 8 by positivity)
    have hcm := mul_le_mul_of_nonneg_right hc2 (le_of_lt hn_pos)
    linarith

private lemma bound_bad3b {V α : Type*} [Fintype V]
    {G : Digraph V} {c : V → V → α} (hc : IsProperArcColoring G c)
    {ν : ℝ} {p_ui : unitInterval} {M L m : ℕ} {c_rate : ℝ}
    (hp0 : 0 < (p_ui : ℝ)) (hp1 : (p_ui : ℝ) ≤ 1) (hν0 : 0 < ν)
    (hn_pos : 0 < (Fintype.card V : ℝ))
    (hreq_le : (reqCandCount (Fintype.card V) (M + 1) L : ℝ) <
      ((p_ui : ℝ) ^ 3 * ν / 48) * (Fintype.card V : ℝ))
    (hc2 : c_rate ≤ (p_ui : ℝ) ^ 3 * ν / 192)
    (u v' : V)
    (hv'm : v' ∈ G.robustOutNeighborhood (ν / 4)
      (by classical exact iterRobustOut G ν u m \ iterRobustOut G ν u 0)) :
    (piBernoulliMeasure (V ⊕ usedColors G c) p_ui).real
        {ω | #(candBackStep G c ν (randV₀ G c ω) (randC₀ G c ω) u v' m) <
          reqCandCount (Fintype.card V) (M + 1) L} ≤
      Real.exp (-c_rate * (Fintype.card V : ℝ)) := by
  classical
  set n_nat := Fintype.card V
  set n : ℝ := (n_nat : ℝ)
  set p : ℝ := (p_ui : ℝ)
  let P_meas := piBernoulliMeasure (V ⊕ usedColors G c) p_ui
  have : IsProbabilityMeasure P_meas := isProbabilityMeasure_piBernoulliMeasure _ p_ui
  change P_meas.real _ ≤ _
  set S : Finset V := (iterRobustOut G ν u m \ iterRobustOut G ν u 0).filter fun w ↦ G.Adj w v'
  have hS_ge : (ν / 4) * n ≤ (#S : ℝ) := by
    have hv'_in := Digraph.mem_robustOutNeighborhood_iff.mp hv'm
    have heq : (S : Set V) = G.inNeighborSet v' ∩
        ((iterRobustOut G ν u m \ iterRobustOut G ν u 0 : Finset V) : Set V) := by
      ext w
      simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Digraph.mem_inNeighborSet_iff, Finset.mem_coe, and_comm]
    rw [← Set.ncard_coe_finset, heq]
    exact hv'_in
  let B : S → Finset (V ⊕ usedColors G c) := fun w ↦
    have hadj := (Finset.mem_filter.mp w.2).2
    {Sum.inl w.1, Sum.inr ⟨c w.1 v', mem_usedColors_iff.mpr ⟨w.1, v', hadj, rfl⟩⟩}
  have hdisj : Set.Pairwise ((Finset.univ : Finset S) : Set S) fun w₁ w₂ ↦
      Disjoint (B w₁) (B w₂) := by
    intro w₁ _ w₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hne (Subtype.ext (Sum.inl.inj h))
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · have heq : c w₁.1 v' = c w₂.1 v' := congrArg Subtype.val (Sum.inr.inj h)
      exact hne (Subtype.ext (hc.in_inj (Finset.mem_filter.mp w₁.2).2
        (Finset.mem_filter.mp w₂.2).2 heq))
  have hcardB : ∀ w ∈ (Finset.univ : Finset S), (B w).card = 2 := fun _ _ ↦
    Finset.card_pair Sum.inl_ne_inr
  have hch := measureReal_card_block_le_le p_ui (Finset.univ : Finset S) B 2 hdisj hcardB
    (δ := 1 / 2) (by norm_num)
  change P_meas.real _ ≤ _ at hch
  have hcard_univ : (#(Finset.univ : Finset S) : ℝ) = (#S : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe]
  have hp3_le_p2 : p ^ 3 ≤ p ^ 2 := by
    rw [pow_succ, mul_comm]
    exact mul_le_of_le_one_left (sq_nonneg p) hp1
  refine le_trans ?_ (le_trans hch (Real.exp_le_exp.mpr ?_))
  · refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hcard_univ]
    have hcard_eq : #((Finset.univ : Finset S).filter fun w ↦ ∀ i ∈ B w, ω i = 1) =
        #(candBackStep G c ν (randV₀ G c ω) (randC₀ G c ω) u v' m) := by
      refine Finset.card_bij (fun (w : S) _ ↦ w.1) ?_ ?_ ?_
      · intro w hw
        have hwS := Finset.mem_filter.mp w.2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hw
        rw [mem_candBackStep_iff]
        exact ⟨Finset.mem_sdiff.mp hwS.1, hwS.2, mem_randV₀_iff.mpr hw.1,
          (mem_randC₀_of_adj_iff hwS.2).mpr hw.2⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        rw [mem_candBackStep_iff] at hw
        have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr hw.1, hw.2.1⟩
        refine ⟨⟨w, hwS⟩, ?_, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨mem_randV₀_iff.mp hw.2.2.1, (mem_randC₀_of_adj_iff hw.2.1).mp hw.2.2.2⟩
    rw [Finset.filter_congr_decidable, hcard_eq]
    have hlt_R : (#(candBackStep G c ν (randV₀ G c ω) (randC₀ G c ω) u v' m) : ℝ) <
        (reqCandCount n_nat (M + 1) L : ℝ) := Nat.cast_lt.mpr hω
    have hmu1 : (p ^ 3 * ν / 48) * n ≤ (p ^ 2 * ν / 8) * n := by
      have ha : p ^ 3 * (ν * n) ≤ p ^ 2 * (ν * n) :=
        mul_le_mul_of_nonneg_right hp3_le_p2 (by positivity)
      linarith
    have hmu2 : (p ^ 2 * ν / 8) * n ≤ (1 - (1 / 2 : ℝ)) * (p ^ 2 * (#S : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hS_ge (show 0 ≤ p ^ 2 / 2 by positivity)
      linarith
    change _ ≤ (1 - (1 / 2 : ℝ)) * (p ^ 2 * (#S : ℝ))
    linarith
  · rw [hcard_univ]
    change -(p ^ 2 * (#S : ℝ)) * (1 / 2) ^ 2 / 2 ≤ -c_rate * n
    rw [show -(p ^ 2 * (#S : ℝ)) * (1 / 2) ^ 2 / 2 = -(p ^ 2 / 8 * (#S : ℝ)) by ring]
    have ha : p ^ 3 * (ν * n) ≤ p ^ 2 * (ν * n) :=
      mul_le_mul_of_nonneg_right hp3_le_p2 (by positivity)
    have hb := mul_le_mul_of_nonneg_left hS_ge (show 0 ≤ p ^ 2 / 8 by positivity)
    have hcm := mul_le_mul_of_nonneg_right hc2 (le_of_lt hn_pos)
    linarith

/-- For positive constants `ν, τ, α_deg, p` with `α_deg ≤ 1`, `p ≤ 1`, and `ν + τ ≤ α_deg`, any
`M : ℕ`, and any error tolerance `η > 0`, for every finite loopless properly arc-colored robust
`(ν, τ)`-out-expander `G` on `n ≥ pathConnecterN0 ν τ α_deg p M η` vertices with minimum out-degree
`≥ α_deg * n`, the independent `p`-random subsets `randV₀ G c ω` and `randC₀ G c ω` satisfy
`IsPathConnecterSample` with probability at least `1 - η`. -/
theorem lemma_path_connecter {V α : Type*} [Fintype V]
    {ν τ α_deg p : ℝ} {M : ℕ} {η : ℝ}
    (hν0 : 0 < ν) (hτ0 : 0 < τ)
    (hα0 : 0 < α_deg) (hα1 : α_deg ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsum : ν + τ ≤ α_deg) (hη : 0 < η)
    {G : Digraph V} {c : V → V → α}
    (hloop : G.IsLoopless) (hc : IsProperArcColoring G c)
    (hrob : IsRobustExtOutExpander G ν τ)
    (hdeg : α_deg * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (hn : pathConnecterN0 ν τ α_deg p M η ≤ Fintype.card V) :
    1 - η ≤
      (piBernoulliMeasure (V ⊕ usedColors G c) ⟨p, ⟨le_of_lt hp0, hp1⟩⟩).real
        {ω | IsPathConnecterSample G c ν τ p M (randV₀ G c ω) (randC₀ G c ω)} := by
  classical
  set n_nat := Fintype.card V
  set n : ℝ := (n_nat : ℝ)
  have hn_reach : expanderReachN0 ν τ ≤ n_nat :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_8ν : Nat.ceil ((8 / ν) ^ 2) + 1 ≤ n_nat :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_96sq : Nat.ceil ((96 / (p ^ 3 * ν)) ^ 2) + 1 ≤ n_nat :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  set L := Nat.floor (1 / ν)
  set K_const : ℝ := ((3 * (M + 2) + 3 * L + 8 : ℕ) : ℝ)
  have hn_96K : Nat.ceil (96 * K_const / (p ^ 3 * ν)) + 1 ≤ n_nat :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn_b2K : Nat.ceil (6 * ((2 * M + 4 : ℕ) : ℝ) / (p ^ 2 * α_deg)) + 1 ≤ n_nat :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_b2sq : Nat.ceil ((6 / (p ^ 2 * α_deg)) ^ 2) + 1 ≤ n_nat :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  set c_rate := min (p ^ 2 * α_deg / 12) (p ^ 3 * ν / 192)
  set A : ℝ := ((L + 6 : ℕ) : ℝ)
  have hn_exp : Nat.ceil (24 * A / (c_rate ^ 4 * η)) + 1 ≤ n_nat :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn1 : 1 ≤ n_nat := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hn_8ν
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn1
  let p_ui : unitInterval := ⟨p, ⟨le_of_lt hp0, hp1⟩⟩
  let P_meas := piBernoulliMeasure (V ⊕ usedColors G c) p_ui
  have : IsProbabilityMeasure P_meas := isProbabilityMeasure_piBernoulliMeasure _ p_ui
  have hcrate_pos : 0 < c_rate := lt_min (by positivity) (by positivity)
  have hsqrt_8ν : Real.sqrt n ≤ (ν / 8) * n := by
    apply sqrt_le_mul_self_of_inv_sq_le (by positivity) hn1
    have h1 : (1 / (ν / 8)) ^ 2 = (8 / ν) ^ 2 := by field_simp
    rw [h1]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_8ν))
  have hsqrt_96 : Real.sqrt n ≤ (p ^ 3 * ν / 96) * n := by
    apply sqrt_le_mul_self_of_inv_sq_le (by positivity) hn1
    have h1 : (1 / (p ^ 3 * ν / 96)) ^ 2 = (96 / (p ^ 3 * ν)) ^ 2 := by field_simp
    rw [h1]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_96sq))
  have hK_96 : K_const ≤ (p ^ 3 * ν / 96) * n := by
    have h1 : 96 * K_const / (p ^ 3 * ν) ≤ n :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_96K))
    have h2 := (div_le_iff₀ (show 0 < p ^ 3 * ν by positivity)).mp h1
    linarith
  have hreq_le : (reqCandCount n_nat (M + 1) L : ℝ) < (p ^ 3 * ν / 48) * n := by
    have hfl : (Nat.floor (Real.sqrt n) : ℝ) ≤ Real.sqrt n := Nat.floor_le (Real.sqrt_nonneg n)
    have hreq_eq : (reqCandCount n_nat (M + 1) L : ℝ) + 2 =
        K_const + (Nat.floor (Real.sqrt n) : ℝ) := by
      rw [reqCandCount_def]
      dsimp [K_const]; push_cast; ring
    linarith
  have hn_b2_ineq : 2 * (M : ℝ) + Real.sqrt n + 2 ≤ (p ^ 2 * α_deg / 3) * n := by
    have hsq : Real.sqrt n ≤ (p ^ 2 * α_deg / 6) * n := by
      apply sqrt_le_mul_self_of_inv_sq_le (by positivity) hn1
      have h1 : (1 / (p ^ 2 * α_deg / 6)) ^ 2 = (6 / (p ^ 2 * α_deg)) ^ 2 := by field_simp
      rw [h1]
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_b2sq))
    have hlin : ((2 * M + 4 : ℕ) : ℝ) ≤ (p ^ 2 * α_deg / 6) * n := by
      have h1 : 6 * ((2 * M + 4 : ℕ) : ℝ) / (p ^ 2 * α_deg) ≤ n :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_b2K))
      have h2 := (div_le_iff₀ (show 0 < p ^ 2 * α_deg by positivity)).mp h1
      linarith
    have hcastM : 2 * (M : ℝ) + 2 ≤ ((2 * M + 4 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  let Bad1 : Set ((V ⊕ usedColors G c) → ℕ) :=
    {ω | 2 * p * n < (#(randV₀ G c ω) : ℝ)}
  let Bad2a : V → Set ((V ⊕ usedColors G c) → ℕ) := fun v ↦
    {ω | (3 / 2) * (p * (G.outDegree v : ℝ)) <
      (#((iterRobustOut G ν v 0).filter fun w ↦ ω (Sum.inl w) = 1) : ℝ)}
  let Bad2b : V → Set ((V ⊕ usedColors G c) → ℕ) := fun v ↦
    {ω | (3 / 2) * (p * (G.outDegree v : ℝ)) <
      (#((iterRobustOut G ν v 0).filter fun w ↦ c v w ∈ randC₀ G c ω) : ℝ)}
  let Bad2c : V → Set ((V ⊕ usedColors G c) → ℕ) := fun v ↦
    {ω | (outDegreeVC G c v (randV₀ G c ω : Set V) (randC₀ G c ω : Set α) : ℝ) <
      p ^ 2 * (G.outDegree v : ℝ) / 3}
  let Bad3a : V × V → Set ((V ⊕ usedColors G c) → ℕ) := fun q ↦
    if q.2 ∉ heavyConflictOut G c q.1 ∧
        q.2 ∈ G.robustOutNeighborhood (ν / 4) (iterRobustOut G ν q.1 0) then
      {ω | #(candTwoStep G c (randV₀ G c ω) (randC₀ G c ω) q.1 q.2) <
        reqCandCount n_nat (M + 1) L}
    else ∅
  let Bad3b : (V × V) × Fin L → Set ((V ⊕ usedColors G c) → ℕ) := fun q ↦
    if 1 ≤ q.2.1 ∧ q.2.1 ≤ L - 2 ∧
        q.1.2 ∈ G.robustOutNeighborhood (ν / 4)
          (iterRobustOut G ν q.1.1 q.2.1 \ iterRobustOut G ν q.1.1 0) then
      {ω | #(candBackStep G c ν (randV₀ G c ω) (randC₀ G c ω) q.1.1 q.1.2 q.2.1) <
        reqCandCount n_nat (M + 1) L}
    else ∅
  let BadAll : Set ((V ⊕ usedColors G c) → ℕ) :=
    Bad1 ∪ (⋃ v : V, Bad2a v) ∪ (⋃ v : V, Bad2b v) ∪ (⋃ v : V, Bad2c v) ∪
      (⋃ q : V × V, Bad3a q) ∪ (⋃ q : (V × V) × Fin L, Bad3b q)
  have hgood_of_not_bad : BadAllᶜ ⊆
      {ω | IsPathConnecterSample G c ν τ p M (randV₀ G c ω) (randC₀ G c ω)} := by
    intro ω hω
    simp only [BadAll, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
    have hnot1 := hω.1.1.1.1.1
    have hnot2a := hω.1.1.1.1.2
    have hnot2b := hω.1.1.1.2
    have hnot2c := hω.1.1.2
    have hnot3a := hω.1.2
    have hnot3b := hω.2
    rw [Set.mem_ofPred_eq, isPathConnecterSample_iff]
    have hb1 : (#(randV₀ G c ω) : ℝ) ≤ 2 * p * n := by
      dsimp only [Bad1, Set.mem_ofPred_eq] at hnot1
      exact not_lt.mp hnot1
    have hb2 : ∀ v : V,
        (1 - 3 * p) * (G.outDegree v : ℝ) ≤
          (outDegreeVC G c v (randV₀ G c ω : Set V)ᶜ (randC₀ G c ω : Set α)ᶜ : ℝ) ∧
        p ^ 2 * (G.outDegree v : ℝ) / 3 ≤
          (outDegreeVC G c v (randV₀ G c ω : Set V) (randC₀ G c ω : Set α) : ℝ) := by
      intro v
      have h2c := hnot2c v
      dsimp only [Bad2c, Set.mem_ofPred_eq] at h2c
      refine ⟨?_, not_lt.mp h2c⟩
      have h2a := hnot2a v
      have h2b := hnot2b v
      dsimp only [Bad2a, Set.mem_ofPred_eq] at h2a
      dsimp only [Bad2b, Set.mem_ofPred_eq] at h2b
      replace h2a := not_lt.mp h2a
      replace h2b := not_lt.mp h2b
      set Nv := iterRobustOut G ν v 0
      set S_good := Finset.univ.filter fun w : V ↦
        G.Adj v w ∧ w ∉ randV₀ G c ω ∧ c v w ∉ randC₀ G c ω
      set S_a := Nv.filter fun w ↦ ω (Sum.inl w) = 1
      set S_b := Nv.filter fun w ↦ c v w ∈ randC₀ G c ω
      have hNv_sub : Nv ⊆ S_good ∪ (S_a ∪ S_b) := by
        intro w hw
        have hadj : G.Adj v w := mem_iterRobustOut_zero_iff.mp hw
        by_cases hwV : w ∈ randV₀ G c ω
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, mem_randV₀_iff.mp hwV⟩))
        · by_cases hwC : c v w ∈ randC₀ G c ω
          · exact Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hwC⟩))
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj, hwV, hwC⟩)
      have hcard_le : #Nv ≤ #S_good + #S_a + #S_b := by
        have h1 := Finset.card_le_card hNv_sub
        have h2 := Finset.card_union_le S_good (S_a ∪ S_b)
        have h3 := Finset.card_union_le S_a S_b
        omega
      have hNv_eq : #Nv = G.outDegree v := card_iterRobustOut_zero G ν v
      have hSg_eq : #S_good =
          outDegreeVC G c v (randV₀ G c ω : Set V)ᶜ (randC₀ G c ω : Set α)ᶜ := by
        rw [outDegreeVC_eq_ncard, ← Set.ncard_coe_finset]
        congr 1; ext w; simp [S_good]
      rw [hNv_eq, hSg_eq] at hcard_le
      have hcardR : (G.outDegree v : ℝ) ≤
          (outDegreeVC G c v (randV₀ G c ω : Set V)ᶜ (randC₀ G c ω : Set α)ᶜ : ℝ) +
          (#S_a : ℝ) + (#S_b : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hY0_good : ∀ u v' : V, v' ∉ heavyConflictOut G c u →
        v' ∈ G.robustOutNeighborhood (ν / 4) (iterRobustOut G ν u 0) →
        reqCandCount n_nat (M + 1) L ≤
          #(candTwoStep G c (randV₀ G c ω) (randC₀ G c ω) u v') := by
      intro u v' hv'H hv'0
      have h := hnot3a (u, v')
      dsimp only [Bad3a] at h
      split_ifs at h with hc_cond
      · dsimp only [Set.mem_ofPred_eq] at h
        exact not_lt.mp h
      · exact (hc_cond ⟨hv'H, hv'0⟩).elim
    have hYm_good : ∀ u v' : V, ∀ m : ℕ, 1 ≤ m → m ≤ L - 2 →
        v' ∉ heavyConflictOut G c u →
        v' ∈ G.robustOutNeighborhood (ν / 4)
          (iterRobustOut G ν u m \ iterRobustOut G ν u 0) →
        reqCandCount n_nat (M + 1) L ≤
          #(candBackStep G c ν (randV₀ G c ω) (randC₀ G c ω) u v' m) := by
      intro u v' m hm1 hmL _ hv'm
      have hm_lt : m < L := by omega
      have h := hnot3b ((u, v'), ⟨m, hm_lt⟩)
      dsimp only [Bad3b] at h
      split_ifs at h with hc_cond
      · dsimp only [Set.mem_ofPred_eq] at h
        exact not_lt.mp h
      · exact (hc_cond ⟨hm1, hmL, hv'm⟩).elim
    exact ⟨hb1, hb2, b3_of_claim hloop hc hν0 hτ0 hsum hrob hdeg hn_reach hn_b2_ineq
      (fun w ↦ (hb2 w).2) hY0_good hYm_good⟩
  have hexp_le : ∀ {s : ℝ}, s ≤ -c_rate * n → Real.exp s ≤ Real.exp (-c_rate * n) :=
    fun hs ↦ Real.exp_le_exp.mpr hs
  have hdeg_all : ∀ v : V, α_deg * n ≤ (G.outDegree v : ℝ) :=
    Digraph.real_le_minOutDegree_iff.mp hdeg
  have hBad1_le : P_meas.real Bad1 ≤ Real.exp (-c_rate * n) := by
    let B1 : V → Finset (V ⊕ usedColors G c) := fun v ↦ {Sum.inl v}
    have hdisj : Set.Pairwise ((Finset.univ : Finset V) : Set V) fun v₁ v₂ ↦
        Disjoint (B1 v₁) (B1 v₂) := fun v₁ _ v₂ _ hne ↦ by simp [B1, hne]
    have hch := measureReal_card_block_ge_le p_ui (Finset.univ : Finset V) B1 1 hdisj
      (fun _ _ ↦ Finset.card_singleton _) (δ := 1) (by norm_num) le_rfl
    change P_meas.real _ ≤ _ at hch
    refine le_trans ?_ (le_trans hch (hexp_le ?_))
    · refine measureReal_mono fun ω hω ↦ ?_
      simp only [Bad1, B1, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, pow_one,
        Finset.card_univ] at hω ⊢
      change 2 * p * n < (#(randV₀ G c ω) : ℝ) at hω
      have heq : #(Finset.filter (fun v : V ↦ ω (Sum.inl v) = 1) Finset.univ) =
          #(randV₀ G c ω) := by
        congr 1; ext v; simp
      rw [Finset.filter_congr_decidable (s := Finset.univ) (p := fun v : V ↦ ω (Sum.inl v) = 1),
        heq]
      change (1 + 1) * (p * n) ≤ (#(randV₀ G c ω) : ℝ)
      linarith
    · simp only [Finset.card_univ, pow_one, one_pow]
      change -(p * n) * 1 / 3 ≤ -c_rate * n
      have hc1 : c_rate ≤ p ^ 2 * α_deg / 12 := min_le_left _ _
      have hp_ge : p ^ 2 * α_deg ≤ p := by
        have : p ^ 2 * α_deg ≤ p * 1 * 1 := by nlinarith
        linarith
      have hrate : c_rate ≤ p / 3 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hrate (le_of_lt hn_pos)
      linarith
  have hBad2a_le : ∀ v : V, P_meas.real (Bad2a v) ≤ Real.exp (-c_rate * n) := by
    intro v
    set Nv := iterRobustOut G ν v 0
    let B : V → Finset (V ⊕ usedColors G c) := fun w ↦ {Sum.inl w}
    have hdisj : Set.Pairwise (Nv : Set V) fun w₁ w₂ ↦ Disjoint (B w₁) (B w₂) :=
      fun w₁ _ w₂ _ hne ↦ by simp [B, hne]
    have hch := measureReal_card_block_ge_le p_ui Nv B 1 hdisj
      (fun _ _ ↦ Finset.card_singleton _) (δ := 1 / 2) (by norm_num) (by norm_num)
    change P_meas.real _ ≤ _ at hch
    have hNv_card : (#Nv : ℝ) = (G.outDegree v : ℝ) := by rw [card_iterRobustOut_zero]
    refine le_trans ?_ (le_trans hch (hexp_le ?_))
    · refine measureReal_mono fun ω hω ↦ ?_
      simp only [Bad2a, B, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, pow_one] at hω ⊢
      rw [hNv_card, Finset.filter_congr_decidable]
      change (1 + 1 / 2) * (p * (G.outDegree v : ℝ)) ≤ _
      linarith
    · rw [hNv_card, pow_one]
      change -(p * (G.outDegree v : ℝ)) * (1 / 2) ^ 2 / 3 ≤ -c_rate * n
      have hc1 : c_rate ≤ p ^ 2 * α_deg / 12 := min_le_left _ _
      have hp2 : p ^ 2 ≤ p := by nlinarith
      have h1 : p ^ 2 * α_deg * n / 12 ≤ p * (G.outDegree v : ℝ) / 12 := by
        have ha : p ^ 2 * (α_deg * n) ≤ p * (α_deg * n) :=
          mul_le_mul_of_nonneg_right hp2 (by positivity)
        have hb : p * (α_deg * n) ≤ p * (G.outDegree v : ℝ) :=
          mul_le_mul_of_nonneg_left (hdeg_all v) (le_of_lt hp0)
        linarith
      have hcm := mul_le_mul_of_nonneg_right hc1 (le_of_lt hn_pos)
      linarith
  have hBad2b_le : ∀ v : V, P_meas.real (Bad2b v) ≤ Real.exp (-c_rate * n) := fun v ↦
    bound_bad2b hc hp0 hp1 hα0 hn_pos (min_le_left _ _) v (hdeg_all v)
  have hBad2c_le : ∀ v : V, P_meas.real (Bad2c v) ≤ Real.exp (-c_rate * n) := fun v ↦
    bound_bad2c hc hn_pos (min_le_left _ _) v (hdeg_all v)
  have hBad3a_le : ∀ q : V × V, P_meas.real (Bad3a q) ≤ Real.exp (-c_rate * n) := by
    rintro ⟨u, v'⟩
    dsimp only [Bad3a]
    split_ifs with hcond
    · exact bound_bad3a hc hp0 hn_pos hsqrt_8ν hreq_le (min_le_right _ _) u v' hcond.1 hcond.2
    · rw [@measureReal_empty _ _ P_meas]
      exact le_of_lt (Real.exp_pos _)
  have hBad3b_le : ∀ q : (V × V) × Fin L, P_meas.real (Bad3b q) ≤ Real.exp (-c_rate * n) := by
    rintro ⟨⟨u, v'⟩, ⟨m, _⟩⟩
    dsimp only [Bad3b]
    split_ifs with hcond
    · exact bound_bad3b hc hp0 hp1 hν0 hn_pos hreq_le (min_le_right _ _) u v' hcond.2.2
    · rw [@measureReal_empty _ _ P_meas]
      exact le_of_lt (Real.exp_pos _)
  exact prob_good_ge_of_six_bad_families P_meas hcrate_pos hη hn1
    (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_exp)))
    hgood_of_not_bad hBad1_le hBad2a_le hBad2b_le hBad2c_le hBad3a_le hBad3b_le

/-- Deterministic avoidance corollary of `lemma_path_connecter`: for `0 < p < 1` and forbidden sets
`V_forb`, `C_forb` each of size at most `K_forb`, whenever
`n ≥ pathConnecterN0 ν τ α_deg p M ((1 - p) ^ (2 * K_forb) / 2)`, there exist subsets `V₀` and `C₀`
satisfying `IsPathConnecterSample` that are disjoint from `V_forb` and `C_forb`. -/
theorem exists_path_connecter_avoiding {V α : Type*} [Fintype V]
    {ν τ α_deg p : ℝ} {M K_forb : ℕ}
    (hν0 : 0 < ν) (hτ0 : 0 < τ)
    (hα0 : 0 < α_deg) (hα1 : α_deg ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hsum : ν + τ ≤ α_deg)
    {G : Digraph V} {c : V → V → α}
    (hloop : G.IsLoopless) (hc : IsProperArcColoring G c)
    (hrob : IsRobustExtOutExpander G ν τ)
    (hdeg : α_deg * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (V_forb : Finset V) (C_forb : Finset α)
    (hVf : #V_forb ≤ K_forb) (hCf : #C_forb ≤ K_forb)
    (hn : pathConnecterN0 ν τ α_deg p M ((1 - p) ^ (2 * K_forb) / 2) ≤ Fintype.card V) :
    ∃ (V₀ : Finset V) (C₀ : Finset α),
      IsPathConnecterSample G c ν τ p M V₀ C₀ ∧
      Disjoint V₀ V_forb ∧
      Disjoint C₀ C_forb := by
  set η : ℝ := (1 - p) ^ (2 * K_forb) / 2
  have h1p : 0 < 1 - p := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  let p_ui : unitInterval := ⟨p, ⟨le_of_lt hp0, le_of_lt hp1⟩⟩
  let P_meas := piBernoulliMeasure (V ⊕ usedColors G c) p_ui
  have : IsProbabilityMeasure P_meas := isProbabilityMeasure_piBernoulliMeasure _ p_ui
  have hgood := lemma_path_connecter hν0 hτ0 hα0 hα1 hp0 (le_of_lt hp1) hsum hη
    hloop hc hrob hdeg hn
  have hdisj := measureReal_disjoint_randV₀_randC₀_ge G c p_ui V_forb C_forb hVf hCf
  change (1 - p) ^ (2 * K_forb) ≤ _ at hdisj
  set E₁ := {ω | IsPathConnecterSample G c ν τ p M (randV₀ G c ω) (randC₀ G c ω)}
  set E₂ := {ω | Disjoint (randV₀ G c ω) V_forb ∧ Disjoint (randC₀ G c ω) C_forb}
  by_contra hnone
  have hinter_empty : E₁ ∩ E₂ = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact hnone ⟨randV₀ G c ω, randC₀ G c ω, h1, h2.1, h2.2⟩
  have hsub_compl : E₂ ⊆ E₁ᶜ := fun ω h2 h1 ↦ by
    have : ω ∈ E₁ ∩ E₂ := ⟨h1, h2⟩
    rw [hinter_empty] at this
    exact this
  have hE₂_meas : MeasurableSet E₂ := by
    classical
    let T₁ : Finset (V ⊕ usedColors G c) := V_forb.image Sum.inl
    let C_sub : Finset (usedColors G c) := (usedColors G c).attach.filter fun a ↦ a.1 ∈ C_forb
    let T₂ : Finset (V ⊕ usedColors G c) := C_sub.image Sum.inr
    have hE₂_eq : E₂ = ⋂ i ∈ T₁ ∪ T₂, (fun ω : (V ⊕ usedColors G c) → ℕ ↦ ω i) ⁻¹' {1}ᶜ := by
      ext ω
      simp only [E₂, T₁, T₂, Set.mem_ofPred_eq, Finset.disjoint_left, Set.mem_iInter,
        Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨hdV, hdC⟩ x (⟨v, hv, rfl⟩ | ⟨a, ha, rfl⟩) h1
        · exact hdV (mem_randV₀_iff.mpr h1) hv
        · exact hdC (mem_randC₀_iff.mpr ⟨a.2, h1⟩) (Finset.mem_filter.mp ha).2
      · intro hall
        refine ⟨fun v hv1 hv2 ↦ hall (Sum.inl v) (Or.inl ⟨v, hv2, rfl⟩) (mem_randV₀_iff.mp hv1),
          fun a ha1 ha2 ↦ ?_⟩
        obtain ⟨hused, h1⟩ := mem_randC₀_iff.mp ha1
        exact hall (Sum.inr ⟨a, hused⟩)
          (Or.inr ⟨⟨a, hused⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha2⟩, rfl⟩) h1
    rw [hE₂_eq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦
      (measurable_pi_apply i) (measurableSet_singleton 1).compl
  have hE₁_sub : E₁ ⊆ E₂ᶜ := fun ω h1 h2 ↦ hsub_compl h2 h1
  have hE₁_le : P_meas.real E₁ ≤ P_meas.real E₂ᶜ := measureReal_mono hE₁_sub
  have hadd : P_meas.real E₂ᶜ + P_meas.real E₂ = 1 := by
    calc P_meas.real E₂ᶜ + P_meas.real E₂
        = (P_meas E₂ᶜ + P_meas E₂).toReal := by
          simp [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      _ = (P_meas (E₂ᶜ ∪ E₂)).toReal := by rw [measure_union disjoint_compl_left hE₂_meas]
      _ = P_meas.real Set.univ := by rw [Set.compl_union_self]; rfl
      _ = 1 := probReal_univ
  have h2η : 2 * η ≤ P_meas.real E₂ := by dsimp [η] at *; linarith
  linarith

end ProbabilisticProof

end

end Papers.arxiv_2609_06706
