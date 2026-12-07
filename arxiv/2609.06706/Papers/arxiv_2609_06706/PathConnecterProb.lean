module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2609_06706.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Infrastructure for the Path Connector Lemma

This module provides the product-Bernoulli probability space, block-indicator independence and
multiplicative Chernoff tail bounds, avoidance probability lower bounds, and conflict-free
subset extraction used to prove Lemma `path_connecter` in `PathConnecter.lean`.
-/

namespace Papers.arxiv_2609_06706

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

public section

section ProductBernoulli

/-- Product Bernoulli measure on `ι → ℕ` where each coordinate independently has law
`Ber((1 : ℕ), 0, p)`. -/
noncomputable def piBernoulliMeasure (ι : Type*) [Fintype ι] (p : unitInterval) :
    Measure (ι → ℕ) :=
  Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)

/-- Definitional unfolding of `piBernoulliMeasure`. -/
lemma piBernoulliMeasure_def (ι : Type*) [Fintype ι] (p : unitInterval) :
    piBernoulliMeasure ι p = Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p) := by rfl

/-- `piBernoulliMeasure ι p` is a probability measure. -/
theorem isProbabilityMeasure_piBernoulliMeasure (ι : Type*) [Fintype ι] (p : unitInterval) :
    IsProbabilityMeasure (piBernoulliMeasure ι p) := by
  rw [piBernoulliMeasure_def]
  infer_instance

/-- Random vertex subset `V₀(ω) = {v : V | ω (Sum.inl v) = 1}`. -/
noncomputable def randV₀ {V α : Type*} [Fintype V] (G : Digraph V) (c : V → V → α)
    (ω : (V ⊕ usedColors G c) → ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ ω (Sum.inl v) = 1

/-- Membership characterization of `randV₀`. -/
@[simp] theorem mem_randV₀_iff {V α : Type*} [Fintype V] {G : Digraph V} {c : V → V → α}
    {ω : (V ⊕ usedColors G c) → ℕ} {v : V} :
    v ∈ randV₀ G c ω ↔ ω (Sum.inl v) = 1 := by
  classical
  simp [randV₀]

/-- Random color subset `C₀(ω) = {a ∈ usedColors G c | ω (Sum.inr a) = 1}`. -/
noncomputable def randC₀ {V α : Type*} [Fintype V] (G : Digraph V) (c : V → V → α)
    (ω : (V ⊕ usedColors G c) → ℕ) : Finset α := by
  classical
  exact (usedColors G c).filter fun a : α ↦
    ∃ h : a ∈ usedColors G c, ω (Sum.inr ⟨a, h⟩) = 1

/-- Membership characterization of `randC₀`. -/
@[simp] theorem mem_randC₀_iff {V α : Type*} [Fintype V] {G : Digraph V} {c : V → V → α}
    {ω : (V ⊕ usedColors G c) → ℕ} {a : α} :
    a ∈ randC₀ G c ω ↔ ∃ h : a ∈ usedColors G c, ω (Sum.inr ⟨a, h⟩) = 1 := by
  classical
  simp only [randC₀, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨h1, h1, h2⟩⟩

/-- For any arc `(u, v)` of `G`, `c u v ∈ randC₀ G c ω` iff the corresponding coordinate is `1`. -/
theorem mem_randC₀_of_adj_iff {V α : Type*} [Fintype V] {G : Digraph V} {c : V → V → α}
    {ω : (V ⊕ usedColors G c) → ℕ} {u v : V} (hadj : G.Adj u v) :
    c u v ∈ randC₀ G c ω ↔
      ω (Sum.inr ⟨c u v, mem_usedColors_iff.mpr ⟨u, v, hadj, rfl⟩⟩) = 1 := by
  rw [mem_randC₀_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_usedColors_iff.mpr ⟨u, v, hadj, rfl⟩, h⟩⟩

/-- Indicator random variable `1_{∀ i ∈ T, ω i = 1}` on `ι → ℕ`. -/
noncomputable def blockInd {ι : Type*} (T : Finset ι) (ω : ι → ℕ) : ℝ := by
  classical
  exact if ∀ i ∈ T, ω i = 1 then 1 else 0

/-- Evaluation of `blockInd`. -/
theorem blockInd_eq_ite {ι : Type*} (T : Finset ι) (ω : ι → ℕ) :
    blockInd T ω = by classical exact if ∀ i ∈ T, ω i = 1 then 1 else 0 := by
  rfl

/-- `blockInd T` takes values in `[0, 1]`. -/
theorem blockInd_mem_Icc {ι : Type*} (T : Finset ι) (ω : ι → ℕ) :
    blockInd T ω ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  simp only [blockInd]
  split_ifs <;> simp

/-- `blockInd T` is measurable on `ι → ℕ`. -/
theorem measurable_blockInd {ι : Type*} (T : Finset ι) :
    Measurable (blockInd T) := by
  classical
  have hset : MeasurableSet {ω : ι → ℕ | ∀ i ∈ T, ω i = 1} := by
    have heq : {ω : ι → ℕ | ∀ i ∈ T, ω i = 1} =
        ⋂ i ∈ T, (fun ω : ι → ℕ ↦ ω i) ⁻¹' {1} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.biInter T.countable_toSet fun i _ ↦
      (measurable_pi_apply i) (measurableSet_singleton 1)
  have hfun : blockInd T = Set.indicator {ω : ι → ℕ | ∀ i ∈ T, ω i = 1} (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [blockInd, Set.indicator]
  rw [hfun]
  exact measurable_const.indicator hset

/-- Probability that all coordinates in `T` equal `1`. -/
theorem measureReal_forall_eq_one (ι : Type*) [Fintype ι] (p : unitInterval) (T : Finset ι) :
    (piBernoulliMeasure ι p).real {ω : ι → ℕ | ∀ i ∈ T, ω i = 1} = (p : ℝ) ^ T.card := by
  have : IsProbabilityMeasure (piBernoulliMeasure ι p) :=
    isProbabilityMeasure_piBernoulliMeasure ι p
  rw [piBernoulliMeasure_def]
  have hset : {ω : ι → ℕ | ∀ i ∈ T, ω i = 1} =
      ⋂ i ∈ T, (fun ω : ι → ℕ ↦ ω i) ⁻¹' {1} := by
    ext ω; simp
  rw [hset]
  have hind := (iIndepFun_eval_pi_bernoulliMeasure ι p).measure_inter_preimage_eq_mul T
    (sets := fun _ ↦ {1}) (fun _ _ ↦ measurableSet_singleton 1)
  rw [measureReal_def, hind, ENNReal.toReal_prod]
  have hterm : ∀ i ∈ T,
      ((Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) ((fun ω : ι → ℕ ↦ ω i) ⁻¹' {1})).toReal =
        (p : ℝ) := fun i _ ↦ by
    have hpre : (fun ω : ι → ℕ ↦ ω i) ⁻¹' {1} = {ω : ι → ℕ | ω i = 1} := by ext ω; simp
    rw [hpre]
    simpa [measureReal_def] using
      measureReal_eq_one_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure p i)
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

/-- Probability that all coordinates in `T` equal `0`. -/
theorem measureReal_forall_eq_zero (ι : Type*) [Fintype ι] (p : unitInterval) (T : Finset ι) :
    (piBernoulliMeasure ι p).real {ω : ι → ℕ | ∀ i ∈ T, ω i = 0} = (1 - (p : ℝ)) ^ T.card := by
  have : IsProbabilityMeasure (piBernoulliMeasure ι p) :=
    isProbabilityMeasure_piBernoulliMeasure ι p
  rw [piBernoulliMeasure_def]
  have hset : {ω : ι → ℕ | ∀ i ∈ T, ω i = 0} =
      ⋂ i ∈ T, (fun ω : ι → ℕ ↦ ω i) ⁻¹' {0} := by
    ext ω; simp
  rw [hset]
  have hind := (iIndepFun_eval_pi_bernoulliMeasure ι p).measure_inter_preimage_eq_mul T
    (sets := fun _ ↦ {0}) (fun _ _ ↦ measurableSet_singleton 0)
  rw [measureReal_def, hind, ENNReal.toReal_prod]
  have hterm : ∀ i ∈ T,
      ((Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) ((fun ω : ι → ℕ ↦ ω i) ⁻¹' {0})).toReal =
        1 - (p : ℝ) := fun i _ ↦ by
    have hpre : (fun ω : ι → ℕ ↦ ω i) ⁻¹' {0} = {ω : ι → ℕ | ω i = 0} := by ext ω; simp
    rw [hpre]
    simpa [measureReal_def] using
      measureReal_eq_zero_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure p i)
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

/-- Expectation of `blockInd T` under `piBernoulliMeasure ι p` is `p ^ #T`. -/
theorem integral_blockInd (ι : Type*) [Fintype ι] (p : unitInterval) (T : Finset ι) :
    ∫ ω, blockInd T ω ∂(piBernoulliMeasure ι p) = (p : ℝ) ^ T.card := by
  have hset : MeasurableSet {ω : ι → ℕ | ∀ i ∈ T, ω i = 1} := by
    have heq : {ω : ι → ℕ | ∀ i ∈ T, ω i = 1} =
        ⋂ i ∈ T, (fun ω : ι → ℕ ↦ ω i) ⁻¹' {1} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.biInter T.countable_toSet fun i _ ↦
      (measurable_pi_apply i) (measurableSet_singleton 1)
  have hfun : blockInd T = Set.indicator {ω : ι → ℕ | ∀ i ∈ T, ω i = 1} (fun _ ↦ (1 : ℝ)) := by
    classical
    ext ω
    simp [blockInd, Set.indicator]
  rw [hfun, integral_indicator_const _ hset, smul_eq_mul, mul_one]
  exact measureReal_forall_eq_one ι p T

/-- Block indicators on pairwise disjoint coordinate blocks are mutually independent. -/
theorem iIndepFun_blockInd {κ ι : Type*} [Fintype ι] (p : unitInterval)
    (B : κ → Finset ι) (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) :
    iIndepFun (fun k ↦ blockInd (B k)) (piBernoulliMeasure ι p) := by
  classical
  have : IsProbabilityMeasure (piBernoulliMeasure ι p) :=
    isProbabilityMeasure_piBernoulliMeasure ι p
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S t ht
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k₀ S hk₀ ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hk₀]
    set U : Finset ι := S.biUnion B
    have hBU : Disjoint (B k₀) U := by
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      exact hdisj (fun h ↦ hk₀ (h ▸ hk))
    have hind_eval : iIndepFun (fun (i : ι) (ω : ι → ℕ) ↦ ω i) (piBernoulliMeasure ι p) := by
      rw [piBernoulliMeasure_def]
      exact iIndepFun_eval_pi_bernoulliMeasure ι p
    have hind_blk : IndepFun (fun (ω : ι → ℕ) (i : B k₀) ↦ ω i.1)
        (fun (ω : ι → ℕ) (i : U) ↦ ω i.1) (piBernoulliMeasure ι p) :=
      hind_eval.indepFun_finset (B k₀) U hBU (fun i ↦ measurable_pi_apply i)
    let g₀ : (B k₀ → ℕ) → ℝ := fun x ↦ if ∀ i : B k₀, x i = 1 then 1 else 0
    have hg₀_meas : Measurable g₀ := by
      have hset0 : MeasurableSet {x : B k₀ → ℕ | ∀ i : B k₀, x i = 1} := by
        have heq : {x : B k₀ → ℕ | ∀ i : B k₀, x i = 1} =
            ⋂ i : B k₀, (fun x : B k₀ → ℕ ↦ x i) ⁻¹' {1} := by ext x; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton 1)
      have hfun : g₀ = Set.indicator {x : B k₀ → ℕ | ∀ i : B k₀, x i = 1} (fun _ ↦ (1 : ℝ)) := by
        ext x; simp [g₀, Set.indicator]
      rw [hfun]
      exact measurable_const.indicator hset0
    have hcomp₀ : (blockInd (B k₀)) ⁻¹' (t k₀) =
        (fun (ω : ι → ℕ) (i : B k₀) ↦ ω i.1) ⁻¹' (g₀ ⁻¹' (t k₀)) := by
      ext ω
      simp only [Set.mem_preimage, blockInd, g₀]
      have hiff : (∀ i ∈ B k₀, ω i = 1) ↔ (∀ i : B k₀, ω i.1 = 1) :=
        ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
      simp only [hiff]
    let E_S : Set (U → ℕ) :=
      ⋂ k : S, {x : U → ℕ | (if ∀ i : ι, (hi : i ∈ B k.1) →
        x ⟨i, Finset.mem_biUnion.mpr ⟨k.1, k.2, hi⟩⟩ = 1 then (1 : ℝ) else 0) ∈ t k.1}
    have hE_S_meas : MeasurableSet E_S := by
      refine MeasurableSet.iInter fun k ↦ ?_
      let gk : (U → ℕ) → ℝ := fun x ↦
        if ∀ i : ι, (hi : i ∈ B k.1) →
          x ⟨i, Finset.mem_biUnion.mpr ⟨k.1, k.2, hi⟩⟩ = 1 then 1 else 0
      have hgk_meas : Measurable gk := by
        have hsetk : MeasurableSet
            {x : U → ℕ | ∀ i : ι, (hi : i ∈ B k.1) →
              x ⟨i, Finset.mem_biUnion.mpr ⟨k.1, k.2, hi⟩⟩ = 1} := by
          have heq : {x : U → ℕ | ∀ i : ι, (hi : i ∈ B k.1) →
              x ⟨i, Finset.mem_biUnion.mpr ⟨k.1, k.2, hi⟩⟩ = 1} =
              ⋂ i : B k.1, (fun x : U → ℕ ↦
                x ⟨i.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, i.2⟩⟩) ⁻¹' {1} := by
            ext x; simp
          rw [heq]
          exact MeasurableSet.iInter fun i ↦
            (measurable_pi_apply (⟨i.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, i.2⟩⟩ : U))
              (measurableSet_singleton 1)
        have hfun : gk = Set.indicator
            {x : U → ℕ | ∀ i : ι, (hi : i ∈ B k.1) →
              x ⟨i, Finset.mem_biUnion.mpr ⟨k.1, k.2, hi⟩⟩ = 1} (fun _ ↦ (1 : ℝ)) := by
          ext x; simp [gk, Set.indicator]
        rw [hfun]
        exact measurable_const.indicator hsetk
      exact hgk_meas (ht k.1 (Finset.mem_insert_of_mem k.2))
    have hcompS : (⋂ k ∈ S, (blockInd (B k)) ⁻¹' (t k)) =
        (fun (ω : ι → ℕ) (i : U) ↦ ω i.1) ⁻¹' E_S := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, E_S, Set.mem_ofPred_eq, blockInd, Subtype.forall]
      refine forall₂_congr fun k _ ↦ ?_
      convert Iff.rfl
    rw [hcomp₀, hcompS]
    rw [hind_blk.measure_inter_preimage_eq_mul _ _ (hg₀_meas (ht k₀ (Finset.mem_insert_self _ _)))
      hE_S_meas]
    rw [← hcomp₀, ← hcompS, ih (fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))]

/-- Upper multiplicative Chernoff tail for a sum of disjoint equal-size block indicators. -/
theorem measureReal_card_block_ge_le {κ ι : Type*} [Fintype ι] (p : unitInterval)
    (s : Finset κ) (B : κ → Finset ι) (m : ℕ)
    (hdisj : Set.Pairwise (s : Set κ) fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂))
    (hcard : ∀ k ∈ s, (B k).card = m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (piBernoulliMeasure ι p).real
        {ω : ι → ℕ | (1 + δ) * ((p : ℝ) ^ m * (#s : ℝ)) ≤
          (#(s.filter fun k ↦ ∀ i ∈ B k, ω i = 1) : ℝ)} ≤
      Real.exp (-((p : ℝ) ^ m * (#s : ℝ)) * δ ^ 2 / 3) := by
  have : IsProbabilityMeasure (piBernoulliMeasure ι p) :=
    isProbabilityMeasure_piBernoulliMeasure ι p
  let B' : s → Finset ι := fun k ↦ B k.1
  have hdisj' : Pairwise fun k₁ k₂ : s ↦ Disjoint (B' k₁) (B' k₂) := fun k₁ k₂ hne ↦
    hdisj k₁.2 k₂.2 (fun h ↦ hne (Subtype.ext h))
  have hind := iIndepFun_blockInd p B' hdisj'
  have hmean : ∑ k ∈ (Finset.univ : Finset s),
      ∫ ω, blockInd (B' k) ω ∂(piBernoulliMeasure ι p) = (p : ℝ) ^ m * (#s : ℝ) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset s),
        ∫ ω, blockInd (B' k) ω ∂(piBernoulliMeasure ι p) = (p : ℝ) ^ m := fun k _ ↦ by
      rw [integral_blockInd, hcard k.1 k.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_comm]
  have hsum : ∀ ω : ι → ℕ,
      ∑ k ∈ (Finset.univ : Finset s), blockInd (B' k) ω =
        (#(s.filter fun k ↦ ∀ i ∈ B k, ω i = 1) : ℝ) := fun ω ↦ by
    rw [Finset.sum_coe_sort s (fun k ↦ blockInd (B k) ω)]
    have hrew : ∀ k ∈ s,
        blockInd (B k) ω = if ∀ i ∈ B k, ω i = 1 then (1 : ℝ) else 0 := fun k _ ↦ by
      by_cases h : ∀ i ∈ B k, ω i = 1 <;> simp [blockInd, h]
    rw [Finset.sum_congr rfl hrew, Finset.sum_boole]
  have hchern := hind.measureReal_sum_ge_one_add_mul_le_exp_div_three
    (s := (Finset.univ : Finset s))
    (fun k _ ↦ (measurable_blockInd (B' k)).aemeasurable)
    (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ blockInd_mem_Icc (B' k) ω)
    hδ0 hδ1
  have hset :
      {ω : ι → ℕ | (1 + δ) * ((p : ℝ) ^ m * (#s : ℝ)) ≤
        (#(s.filter fun k ↦ ∀ i ∈ B k, ω i = 1) : ℝ)} =
      {ω : ι → ℕ | (1 + δ) * (∑ k ∈ (Finset.univ : Finset s),
          ∫ ω', blockInd (B' k) ω' ∂(piBernoulliMeasure ι p)) ≤
        ∑ k ∈ (Finset.univ : Finset s), blockInd (B' k) ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, hmean, hsum]
  rw [hset]
  simpa only [hmean] using hchern

/-- Lower multiplicative Chernoff tail for a sum of disjoint equal-size block indicators. -/
theorem measureReal_card_block_le_le {κ ι : Type*} [Fintype ι] (p : unitInterval)
    (s : Finset κ) (B : κ → Finset ι) (m : ℕ)
    (hdisj : Set.Pairwise (s : Set κ) fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂))
    (hcard : ∀ k ∈ s, (B k).card = m) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (piBernoulliMeasure ι p).real
        {ω : ι → ℕ | (#(s.filter fun k ↦ ∀ i ∈ B k, ω i = 1) : ℝ) ≤
          (1 - δ) * ((p : ℝ) ^ m * (#s : ℝ))} ≤
      Real.exp (-((p : ℝ) ^ m * (#s : ℝ)) * δ ^ 2 / 2) := by
  have : IsProbabilityMeasure (piBernoulliMeasure ι p) :=
    isProbabilityMeasure_piBernoulliMeasure ι p
  let B' : s → Finset ι := fun k ↦ B k.1
  have hdisj' : Pairwise fun k₁ k₂ : s ↦ Disjoint (B' k₁) (B' k₂) := fun k₁ k₂ hne ↦
    hdisj k₁.2 k₂.2 (fun h ↦ hne (Subtype.ext h))
  have hind := iIndepFun_blockInd p B' hdisj'
  have hmean : ∑ k ∈ (Finset.univ : Finset s),
      ∫ ω, blockInd (B' k) ω ∂(piBernoulliMeasure ι p) = (p : ℝ) ^ m * (#s : ℝ) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset s),
        ∫ ω, blockInd (B' k) ω ∂(piBernoulliMeasure ι p) = (p : ℝ) ^ m := fun k _ ↦ by
      rw [integral_blockInd, hcard k.1 k.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_comm]
  have hsum : ∀ ω : ι → ℕ,
      ∑ k ∈ (Finset.univ : Finset s), blockInd (B' k) ω =
        (#(s.filter fun k ↦ ∀ i ∈ B k, ω i = 1) : ℝ) := fun ω ↦ by
    rw [Finset.sum_coe_sort s (fun k ↦ blockInd (B k) ω)]
    have hrew : ∀ k ∈ s,
        blockInd (B k) ω = if ∀ i ∈ B k, ω i = 1 then (1 : ℝ) else 0 := fun k _ ↦ by
      by_cases h : ∀ i ∈ B k, ω i = 1 <;> simp [blockInd, h]
    rw [Finset.sum_congr rfl hrew, Finset.sum_boole]
  have hchern := hind.measureReal_sum_le_one_sub_mul_le_exp
    (s := (Finset.univ : Finset s))
    (fun k _ ↦ (measurable_blockInd (B' k)).aemeasurable)
    (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ blockInd_mem_Icc (B' k) ω)
    hδ0
  have hset :
      {ω : ι → ℕ | (#(s.filter fun k ↦ ∀ i ∈ B k, ω i = 1) : ℝ) ≤
        (1 - δ) * ((p : ℝ) ^ m * (#s : ℝ))} =
      {ω : ι → ℕ | ∑ k ∈ (Finset.univ : Finset s), blockInd (B' k) ω ≤
        (1 - δ) * (∑ k ∈ (Finset.univ : Finset s),
          ∫ ω', blockInd (B' k) ω' ∂(piBernoulliMeasure ι p))} := by
    ext ω; simp only [Set.mem_ofPred_eq, hmean, hsum]
  rw [hset]
  simpa only [hmean] using hchern

/-- Lower bound on the probability that `randV₀` and `randC₀` avoid prescribed forbidden sets
`V_forb` and `C_forb` of size at most `K`. -/
theorem measureReal_disjoint_randV₀_randC₀_ge {V α : Type*} [Fintype V]
    (G : Digraph V) (c : V → V → α) (p : unitInterval) {K : ℕ}
    (V_forb : Finset V) (C_forb : Finset α) (hV : #V_forb ≤ K) (hC : #C_forb ≤ K) :
    (1 - (p : ℝ)) ^ (2 * K) ≤
      (piBernoulliMeasure (V ⊕ usedColors G c) p).real
        {ω | Disjoint (randV₀ G c ω) V_forb ∧ Disjoint (randC₀ G c ω) C_forb} := by
  classical
  have : IsProbabilityMeasure (piBernoulliMeasure (V ⊕ usedColors G c) p) :=
    isProbabilityMeasure_piBernoulliMeasure _ p
  let T₁ : Finset (V ⊕ usedColors G c) := V_forb.image Sum.inl
  let C_sub : Finset (usedColors G c) := (usedColors G c).attach.filter fun a ↦ a.1 ∈ C_forb
  let T₂ : Finset (V ⊕ usedColors G c) := C_sub.image Sum.inr
  let T : Finset (V ⊕ usedColors G c) := T₁ ∪ T₂
  have hT_card : #T ≤ 2 * K := by
    have h1 : #T₁ ≤ K := le_trans Finset.card_image_le hV
    have hCsub : #C_sub ≤ #C_forb := by
      have himg : (C_sub.image Subtype.val).card = #C_sub :=
        Finset.card_image_of_injective C_sub Subtype.val_injective
      rw [← himg]
      apply Finset.card_le_card
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    have h2 : #T₂ ≤ K := le_trans Finset.card_image_le (le_trans hCsub hC)
    have hu : #T ≤ #T₁ + #T₂ := Finset.card_union_le T₁ T₂
    omega
  have hsub : {ω : (V ⊕ usedColors G c) → ℕ | ∀ i ∈ T, ω i = 0} ⊆
      {ω | Disjoint (randV₀ G c ω) V_forb ∧ Disjoint (randC₀ G c ω) C_forb} := by
    intro ω hω
    constructor
    · rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hv0 : ω (Sum.inl v) = 0 := hω (Sum.inl v)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv₂))
      have hv1 : ω (Sum.inl v) = 1 := mem_randV₀_iff.mp hv₁
      omega
    · rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      obtain ⟨hused, ha1⟩ := mem_randC₀_iff.mp ha₁
      have ha0 : ω (Sum.inr ⟨a, hused⟩) = 0 := hω (Sum.inr ⟨a, hused⟩)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha₂⟩)))
      omega
  have hp0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hp1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
  calc
    (1 - (p : ℝ)) ^ (2 * K) ≤ (1 - (p : ℝ)) ^ #T :=
      pow_le_pow_of_le_one hp0 hp1 hT_card
    _ = (piBernoulliMeasure (V ⊕ usedColors G c) p).real {ω | ∀ i ∈ T, ω i = 0} :=
      (measureReal_forall_eq_zero _ p T).symm
    _ ≤ (piBernoulliMeasure (V ⊕ usedColors G c) p).real
          {ω | Disjoint (randV₀ G c ω) V_forb ∧ Disjoint (randC₀ G c ω) C_forb} :=
      measureReal_mono hsub

end ProductBernoulli

section CombinatorialAndTailHelpers

/-- Greedy extraction of a conflict-free subset of size at least `#S / 3`: given injective maps
`f₁, f₂ : V → α` on `S`, there exists `S' ⊆ S` with `#S ≤ 3 * #S'` such that distinct elements of
`S'` have disjoint `{f₁ w, f₂ w}` pairs. -/
theorem exists_conflict_free_subset {V α : Type*} (S : Finset V) (f₁ f₂ : V → α)
    (hf₁ : Set.InjOn f₁ (S : Set V)) (hf₂ : Set.InjOn f₂ (S : Set V)) :
    ∃ S' ⊆ S, #S ≤ 3 * #S' ∧
      Set.Pairwise (S' : Set V) fun w₁ w₂ ↦ f₁ w₁ ≠ f₂ w₂ ∧ f₂ w₁ ≠ f₁ w₂ := by
  classical
  induction hN : #S using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp [← hN], by simp⟩
    · let bad : Finset V :=
        S.filter fun w ↦ w = w₀ ∨ f₁ w = f₂ w₀ ∨ f₂ w = f₁ w₀
      let S_rem : Finset V := S \ bad
      have hbad_le : #bad ≤ 3 := by
        let b₀ : Finset V := {w₀}
        let b₁ : Finset V := S.filter fun w ↦ f₁ w = f₂ w₀
        let b₂ : Finset V := S.filter fun w ↦ f₂ w = f₁ w₀
        have hb₁ : #b₁ ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          rw [Finset.mem_filter] at hx hy
          exact hf₁ hx.1 hy.1 (hx.2.trans hy.2.symm)
        have hb₂ : #b₂ ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          rw [Finset.mem_filter] at hx hy
          exact hf₂ hx.1 hy.1 (hx.2.trans hy.2.symm)
        have hsub : bad ⊆ b₀ ∪ (b₁ ∪ b₂) := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, rfl | h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, h1⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, h2⟩))
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le b₀ (b₁ ∪ b₂)
        have hu2 := Finset.card_union_le b₁ b₂
        have hb₀ : #b₀ = 1 := Finset.card_singleton w₀
        omega
      have hw₀_bad : w₀ ∈ bad := Finset.mem_filter.mpr ⟨hw₀, Or.inl rfl⟩
      have hbad_sub : bad ⊆ S := Finset.filter_subset _ S
      have hrem_lt : #S_rem < N := by
        rw [← hN]
        have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hbad_sub
        have hbad_pos : 0 < #bad := Finset.card_pos.mpr ⟨w₀, hw₀_bad⟩
        change #S_rem + #bad = #S at hcard_sdiff
        omega
      have hrem_sub : S_rem ⊆ S := Finset.sdiff_subset
      obtain ⟨S'', hS''_sub, hS''_card, hS''_pw⟩ := ih #S_rem hrem_lt S_rem
        (hf₁.mono (Finset.coe_subset.mpr hrem_sub))
        (hf₂.mono (Finset.coe_subset.mpr hrem_sub)) rfl
      have hw₀_not : w₀ ∉ S'' := fun h ↦
        (Finset.mem_sdiff.mp (hS''_sub h)).2 hw₀_bad
      refine ⟨insert w₀ S'', Finset.insert_subset hw₀ (hS''_sub.trans hrem_sub), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hw₀_not]
        have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hbad_sub
        change #S_rem + #bad = #S at hcard_sdiff
        omega
      · intro x hx y hy hne
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · exact absurd rfl hne
        · have hy_rem := Finset.mem_sdiff.mp (hS''_sub hy')
          have hy_not_bad : ¬(y = x ∨ f₁ y = f₂ x ∨ f₂ y = f₁ x) := fun h ↦
            hy_rem.2 (Finset.mem_filter.mpr ⟨hy_rem.1, h⟩)
          exact ⟨fun h ↦ hy_not_bad (Or.inr (Or.inr h.symm)),
            fun h ↦ hy_not_bad (Or.inr (Or.inl h.symm))⟩
        · have hx_rem := Finset.mem_sdiff.mp (hS''_sub hx')
          have hx_not_bad : ¬(x = y ∨ f₁ x = f₂ y ∨ f₂ x = f₁ y) := fun h ↦
            hx_rem.2 (Finset.mem_filter.mpr ⟨hx_rem.1, h⟩)
          exact ⟨fun h ↦ hx_not_bad (Or.inr (Or.inl h)),
            fun h ↦ hx_not_bad (Or.inr (Or.inr h))⟩
        · exact hS''_pw hx' hy' hne

/-- Elementary exponential-vs-cubic decay bound: for `c > 0`, `A ≥ 0`, `η > 0`, and `n ≥ 1` with
`24 * A / (c ^ 4 * η) ≤ n`, we have `A * n ^ 3 * exp (-c * n) ≤ η`. -/
theorem mul_pow_three_mul_exp_neg_le {c A η : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hη : 0 < η)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : 24 * A / (c ^ 4 * η) ≤ (n : ℝ)) :
    A * (n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ)) ≤ η := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hexp_ge : (c * (n : ℝ)) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (n : ℝ)) hcn_pos.le 4
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  rw [hfac] at hexp_ge
  have hexp_neg : Real.exp (-c * (n : ℝ)) ≤ 24 / (c * (n : ℝ)) ^ 4 := by
    rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
    have hpos : 0 < (c * (n : ℝ)) ^ 4 / 24 := by positivity
    calc
      (Real.exp (c * (n : ℝ)))⁻¹ ≤ ((c * (n : ℝ)) ^ 4 / 24)⁻¹ :=
        inv_anti₀ hpos hexp_ge
      _ = 24 / (c * (n : ℝ)) ^ 4 := by field_simp
  have h1 : A * (n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ)) ≤
      A * (n : ℝ) ^ 3 * (24 / (c * (n : ℝ)) ^ 4) :=
    mul_le_mul_of_nonneg_left hexp_neg (by positivity)
  have h2 : A * (n : ℝ) ^ 3 * (24 / (c * (n : ℝ)) ^ 4) = 24 * A / (c ^ 4 * (n : ℝ)) := by
    have hne1 : c ≠ 0 := hc.ne'
    have hne2 : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have h3 : 24 * A / (c ^ 4 * (n : ℝ)) ≤ η := by
    have hdenom : 0 < c ^ 4 * (n : ℝ) := by positivity
    rw [div_le_iff₀ hdenom]
    have hmul := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ c ^ 4 * η by positivity)
    have hsimp : c ^ 4 * η * (24 * A / (c ^ 4 * η)) = 24 * A := by
      have hne : c ^ 4 * η ≠ 0 := (by positivity : (0 : ℝ) < c ^ 4 * η).ne'
      field_simp
    linarith
  exact le_trans h1 (h2 ▸ h3)

end CombinatorialAndTailHelpers

end

end Papers.arxiv_2609_06706
