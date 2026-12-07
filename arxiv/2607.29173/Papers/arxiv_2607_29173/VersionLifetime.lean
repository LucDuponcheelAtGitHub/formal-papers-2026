module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekai Wu, Jiabao Jin, Peng Cheng, Wangze
   Ni, Haoyang Li, Lei Chen, Junjie Yao, Jingkuan Song, Heng Tao Shen, "MERIT: Efficient
   In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes",
   arXiv:2607.29173, https://arxiv.org/abs/2607.29173. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2607_29173.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Lifetime Bound for MERIT's Version Counter

This module formalizes Section 5.2 (`main.tex:688-700`, Eq. `(3)`) of
Zekai Wu et al., *"MERIT: Efficient In-Place Deletion for Dynamic Graph-Based Approximate Nearest
Neighbor Indexes"* (`arXiv:2607.29173`).

Under the idealized uniform-reuse model where each of `U` version increments independently selects
one of `n` physical slots uniformly at random, the reuse count `X_i` of each slot `i` follows
`Binomial(U, 1/n)` with mean `μ = U / n`. Applying `CslibFrontier.Probability.Chernoff`'s sharp
multiplicative Chernoff bound (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`) together
with a union bound over all `n` slots yields Eq. `(3)`:
`Pr[max_i X_i ≥ V_max] ≤ n * exp (-g(μ))` where `g(μ) = V_max * log (V_max / μ) - V_max + μ`.

## Main definitions

* `Papers.arxiv_2607_29173.uniformReusePMF`: uniform product distribution on `Fin U → Fin n`
  modeling `U` independent uniform slot selections (`main.tex:690`).
* `Papers.arxiv_2607_29173.slotCount`, `Papers.arxiv_2607_29173.maxSlotCount`: per-slot reuse
  count `X_i` and maximum reuse count `max_i X_i` (`main.tex:690-694`).
* `Papers.arxiv_2607_29173.wrapRateFn`: the Chernoff rate function
  `g(μ) = V_max * log (V_max / μ) - V_max + μ` (`eq:wrap-bound`, `main.tex:693`).

## Main results

* `Papers.arxiv_2607_29173.slotCount_hasLaw_binomial`: exact `Binomial(U, 1/n)` law of each
  slot count `X_i` using Mathlib's `ProbabilityTheory.binomial` (`main.tex:690`).
* `Papers.arxiv_2607_29173.prob_slotCount_ge_le`: per-slot Chernoff tail bound
  `Pr[X_i ≥ V_max] ≤ exp (-g(μ))`.
* `Papers.arxiv_2607_29173.prob_maxSlotCount_ge_le`: **Eq. `(3)` (`eq:wrap-bound`)**
  `Pr[max_i X_i ≥ V_max] ≤ n * exp (-g(μ))` for `0 < U` and `U / n < V_max` (`main.tex:691-698`).
* `Papers.arxiv_2607_29173.wrapRateFn_pos`, `Papers.arxiv_2607_29173.wrapRateFn_strictAntiOn`,
  `Papers.arxiv_2607_29173.existsUnique_safeMean`: strict positivity, monotonicity, and unique
  solution `μ_δ ∈ (0, V_max)` of `n * exp (-g(μ_δ)) = δ` yielding safe budget `U = n * μ`
  (`main.tex:699`).
* `Papers.arxiv_2607_29173.merit_calibration_bounds`: exact bracketing `63501 < μ_δ < 63502`
  for `V_max = 2^16 = 65536`, `n = 10^8`, `δ = 10^{-6}` (`main.tex:699`).
-/

public section

namespace Papers.arxiv_2607_29173

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Idealized uniform-reuse model and Binomial law (`main.tex:690`) -/

/-- Uniform product distribution on `Fin U → Fin n` modeling `U` independent version increments
each choosing one of `n` physical vertex slots uniformly at random (`main.tex:690`). -/
noncomputable def uniformReusePMF (U n : ℕ) [NeZero n] : PMF (Fin U → Fin n) :=
  Cslib.Probability.PMF.uniformOfFintype (Fin U → Fin n)

/-- Number of increments `X_i(ω)` hitting physical slot `i` (`main.tex:690`). -/
def slotCount {U n : ℕ} (i : Fin n) (ω : Fin U → Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin U ↦ ω j = i).card

/-- Maximum reuse count `max_i X_i(ω)` across all `n` physical slots (`main.tex:694`). -/
def maxSlotCount {U n : ℕ} (ω : Fin U → Fin n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ slotCount i ω

/-- Chernoff rate function `g(μ) = V_max * log (V_max / μ) - V_max + μ` from Eq. `(3)`
(`eq:wrap-bound`, `main.tex:693`). -/
noncomputable def wrapRateFn (Vmax μ : ℝ) : ℝ :=
  Vmax * Real.log (Vmax / μ) - Vmax + μ

/-- Combinatorial fiber count: the number of sequences `ω : Fin U → Fin n` hitting slot `i`
exactly `k` times is `U.choose k * (n - 1)^(U - k)`. -/
theorem card_filter_slotCount_eq (U n : ℕ) (i : Fin n) (k : ℕ) :
    (Finset.univ.filter fun ω : Fin U → Fin n ↦ slotCount i ω = k).card =
      U.choose k * (n - 1) ^ (U - k) := by
  induction U generalizing k with
  | zero =>
    have hzero : ∀ ω : Fin 0 → Fin n, slotCount i ω = 0 := by
      intro ω
      simp [slotCount]
    cases k with
    | zero =>
      simp [hzero]
    | succ k' =>
      simp [hzero]
  | succ U ih =>
    let eqv : (Fin (U + 1) → Fin n) ≃ Fin n × (Fin U → Fin n) :=
      { toFun := fun ω ↦ (ω 0, fun j ↦ ω j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun ω ↦ by
          funext j
          refine Fin.cases ?_ ?_ j <;> simp
        right_inv := fun p ↦ by
          ext <;> simp }
    have hcount : ∀ p : Fin n × (Fin U → Fin n),
        slotCount i (eqv.symm p) =
          (if p.1 = i then 1 else 0) + slotCount i p.2 := by
      intro p
      simp only [slotCount, eqv, Equiv.coe_fn_symm_mk]
      rw [Fin.card_filter_univ_succ]
      by_cases h : p.1 = i <;> simp [h, add_comm]
    have hcardEquiv :
        (Finset.univ.filter fun ω : Fin (U + 1) → Fin n ↦ slotCount i ω = k).card =
          (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
            (if p.1 = i then 1 else 0) + slotCount i p.2 = k).card := by
      refine Finset.card_bij (fun ω _ ↦ eqv ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hcount (eqv ω), eqv.symm_apply_apply]
        exact hω.2
      · intro ω₁ _ ω₂ _ hEq
        exact eqv.injective hEq
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨eqv.symm p, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eqv.apply_symm_apply p⟩
        rw [hcount]
        exact hp.2
    rw [hcardEquiv]
    have hsplit :
        (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
            (if p.1 = i then 1 else 0) + slotCount i p.2 = k) =
          (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
              p.1 = i ∧ 1 + slotCount i p.2 = k) ∪
            (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
              p.1 ≠ i ∧ slotCount i p.2 = k) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : p.1 = i <;> simp [h]
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
          p.1 = i ∧ 1 + slotCount i p.2 = k)
        (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
          p.1 ≠ i ∧ slotCount i p.2 = k) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      exact hp2.2.1 hp1.2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hpart2 :
        (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
            p.1 ≠ i ∧ slotCount i p.2 = k).card =
          (n - 1) * (U.choose k * (n - 1) ^ (U - k)) := by
      have hprod :
          (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
              p.1 ≠ i ∧ slotCount i p.2 = k) =
            (Finset.univ.erase i) ×ˢ
              (Finset.univ.filter fun τ : Fin U → Fin n ↦ slotCount i τ = k) := by
        ext p
        simp [Finset.mem_product, Finset.mem_erase, Finset.mem_filter]
      rw [hprod, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, ih k]
    cases k with
    | zero =>
      have hpart1 :
          (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
              p.1 = i ∧ 1 + slotCount i p.2 = 0).card = 0 := by
        simp
      rw [hpart1, hpart2]
      simp [pow_succ']
    | succ k' =>
      have hpart1 :
          (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
              p.1 = i ∧ 1 + slotCount i p.2 = k' + 1).card =
            U.choose k' * (n - 1) ^ (U - k') := by
        have hprod :
            (Finset.univ.filter fun p : Fin n × (Fin U → Fin n) ↦
                p.1 = i ∧ 1 + slotCount i p.2 = k' + 1) =
              ({i} : Finset (Fin n)) ×ˢ
                (Finset.univ.filter fun τ : Fin U → Fin n ↦ slotCount i τ = k') := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_singleton]
          omega
        rw [hprod, Finset.card_product, Finset.card_singleton, one_mul, ih k']
      rw [hpart1, hpart2, Nat.choose_succ_succ, Nat.succ_sub_succ]
      by_cases hle : k' + 1 ≤ U
      · have hsub : U - k' = (U - (k' + 1)) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      · have hch0 : U.choose (k' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]

/-- Unit-interval probability `1 / n ∈ [0, 1]` for uniform selection among `n ≥ 1` slots. -/
noncomputable def uniformSlotProb (n : ℕ) [NeZero n] : unitInterval :=
  ⟨(n : ℝ)⁻¹, inv_nonneg.2 (Nat.cast_nonneg n),
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- **Exact `Binomial(U, 1/n)` law of each slot's reuse count** (Section 5.2, `main.tex:690`):
under `uniformReusePMF U n`, each slot count `X_i` has exact law `ProbabilityTheory.binomial U
(1 / n)`. -/
theorem slotCount_hasLaw_binomial (U n : ℕ) [NeZero n] (i : Fin n) :
    let : MeasurableSpace (Fin U → Fin n) := ⊤
    HasLaw (slotCount (U := U) i) (ProbabilityTheory.binomial U (uniformSlotProb n))
      (uniformReusePMF U n).toMeasure := by
  let _ : MeasurableSpace (Fin U → Fin n) := ⊤
  have hmeas : Measurable (slotCount (U := U) i) := measurable_of_countable _
  refine ⟨hmeas.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hdisj : s = ⋃ k ∈ s, ({k} : Set ℕ) := by ext x; simp
  rw [hdisj, Set.preimage_iUnion₂]
  have hpair : s.PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) := by
    intro a _ b _ hab
    simp [hab]
  have hpairPre : s.PairwiseDisjoint (fun k : ℕ ↦ slotCount (U := U) i ⁻¹' {k}) := by
    intro a ha b hb hab
    exact (hpair ha hb hab).preimage (slotCount (U := U) i)
  rw [measure_biUnion s.to_countable hpairPre (fun k _ ↦ hmeas (measurableSet_singleton k)),
    measure_biUnion s.to_countable hpair (fun k _ ↦ measurableSet_singleton k)]
  refine tsum_congr fun ⟨k, _⟩ ↦ ?_
  rw [ProbabilityTheory.binomial_singleton,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hmeas (measurableSet_singleton k)),
    uniformReusePMF, PMF.toOuterMeasure_apply_fintype]
  have hsum :
      ∑ ω : Fin U → Fin n,
        (slotCount i ⁻¹' {k}).indicator
          (Cslib.Probability.PMF.uniformOfFintype (Fin U → Fin n)) ω =
        ((Finset.univ.filter fun ω : Fin U → Fin n ↦ slotCount i ω = k).card : ℝ≥0∞) *
          ((n : ℝ≥0∞) ^ U)⁻¹ := by
    calc
      ∑ ω : Fin U → Fin n,
          (slotCount i ⁻¹' {k}).indicator
            (Cslib.Probability.PMF.uniformOfFintype (Fin U → Fin n)) ω
          = ∑ ω : Fin U → Fin n,
              if slotCount i ω = k then ((n : ℝ≥0∞) ^ U)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases h : slotCount i ω = k
        · have hmem : ω ∈ slotCount i ⁻¹' {k} := h
          simp only [Set.indicator_of_mem hmem, h, ↓reduceIte,
            Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
            Nat.cast_pow]
        · have hnot : ω ∉ slotCount i ⁻¹' {k} := h
          simp only [Set.indicator_of_notMem hnot, h, ↓reduceIte]
      _ = ((Finset.univ.filter fun ω : Fin U → Fin n ↦ slotCount i ω = k).card : ℝ≥0∞) *
            ((n : ℝ≥0∞) ^ U)⁻¹ := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rw [hsum, card_filter_slotCount_eq U n i k]
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnGe1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hrealEq :
      ((U.choose k * (n - 1) ^ (U - k) : ℕ) : ℝ) / ((n : ℝ) ^ U) =
        (U.choose k : ℝ) * (uniformSlotProb n : ℝ) ^ k *
          (1 - (uniformSlotProb n : ℝ)) ^ (U - k) := by
    by_cases hkU : k ≤ U
    · simp only [uniformSlotProb, Subtype.coe_mk]
      have hsub : (1 : ℝ) - (n : ℝ)⁻¹ = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hnGe1, Nat.cast_one, sub_div, div_self hnPos.ne', one_div]
      rw [hsub, div_pow, inv_pow, ← one_div]
      have hpow : (n : ℝ) ^ k * (n : ℝ) ^ (U - k) = (n : ℝ) ^ U := by
        rw [← pow_add, Nat.add_sub_cancel' hkU]
      push_cast
      field_simp [hnPos.ne']
      rw [mul_assoc _ ((n : ℝ) ^ k), hpow]
    · have hch0 : U.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch0]
  rw [← hrealEq, ENNReal.ofReal_div_of_pos (pow_pos hnPos U),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hnPos.le, ENNReal.ofReal_natCast,
    div_eq_mul_inv]

/-! ### Chernoff and union bound: Eq. `(3)` (`eq:wrap-bound`, `main.tex:691-698`) -/

/-- **Per-slot multiplicative Chernoff bound** (`main.tex:690-698`): using
`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`, for `0 < U`, `n ≥ 1`, and
`μ = U / n < V_max`, `Pr[X_i ≥ V_max] ≤ exp (-g(μ))`. -/
theorem prob_slotCount_ge_le {U n Vmax : ℕ} [NeZero n] (hU : 0 < U)
    (hμ : (U : ℝ) / (n : ℝ) < (Vmax : ℝ)) (i : Fin n) :
    ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ slotCount i ω}).toReal ≤
      Real.exp (-wrapRateFn (Vmax : ℝ) ((U : ℝ) / (n : ℝ))) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.2 hU
  set μ : ℝ := (U : ℝ) / (n : ℝ)
  have hμPos : 0 < μ := div_pos hUpos hnPos
  set δ : ℝ := (Vmax : ℝ) / μ - 1
  have hδ : 0 ≤ δ := by
    have : 1 ≤ (Vmax : ℝ) / μ := (one_le_div hμPos).2 hμ.le
    linarith
  let p : Fin U → PMF (Fin n) := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype (Fin n)
  let score : Fin U → Fin n → ℝ := fun _ a ↦ if a = i then 1 else 0
  have hscore : ∀ j a, a ∈ (p j).support → score j a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _
    by_cases h : a = i <;> simp [score, h]
  have hmean : ∑ j : Fin U, ∑ a : Fin n, (p j a).toReal * score j a = μ := by
    have hinner : ∀ j : Fin U, ∑ a : Fin n, (p j a).toReal * score j a = (n : ℝ)⁻¹ := by
      intro j
      simp only [p, score, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← div_eq_mul_inv]
  have hpiEq : Cslib.Probability.PMF.pi p = uniformReusePMF U n := by
    simpa [p, uniformReusePMF] using
      (Cslib.Probability.PMF.pi_uniformOfFintype (ι := Fin U) (α := fun _ ↦ Fin n))
  have hsetEq :
      {ω : Fin U → Fin n | Vmax ≤ slotCount i ω} =
        {ω : Fin U → Fin n | (1 + δ) * μ ≤ ∑ j : Fin U, score j (ω j)} := by
    ext ω
    have hsumScore : ∑ j : Fin U, score j (ω j) = (slotCount i ω : ℝ) := by
      simp [score, slotCount]
    have hmul : (1 + δ) * μ = (Vmax : ℝ) := by
      simp only [δ]
      field_simp [hμPos.ne']
      ring
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsumScore, hmul]
    exact_mod_cast Iff.rfl
  have hchernoff :=
    Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p score hscore hmean.le hδ
  rw [hpiEq, ← hsetEq] at hchernoff
  have hexpEq :
      μ * (δ - (1 + δ) * Real.log (1 + δ)) = -wrapRateFn (Vmax : ℝ) μ := by
    have h1δ : 1 + δ = (Vmax : ℝ) / μ := by simp [δ]
    rw [h1δ, wrapRateFn]
    simp only [δ]
    field_simp [hμPos.ne']
    ring
  rwa [hexpEq] at hchernoff

/-- **Version-counter wrap-around probability bound (Eq. `(3)`, `eq:wrap-bound`,
`main.tex:691-698`)**: under the idealized uniform-reuse model with `U > 0` increments across
`n ≥ 1` slots and mean `μ = U / n < V_max`,
`Pr[max_i X_i ≥ V_max] ≤ n * exp (-g(μ))`, where `g(μ) = V_max * log (V_max / μ) - V_max + μ`. -/
theorem prob_maxSlotCount_ge_le {U n Vmax : ℕ} [NeZero n] (hU : 0 < U)
    (hμ : (U : ℝ) / (n : ℝ) < (Vmax : ℝ)) :
    ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ maxSlotCount ω}).toReal ≤
      (n : ℝ) * Real.exp (-wrapRateFn (Vmax : ℝ) ((U : ℝ) / (n : ℝ))) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.2 hU
  have hVmaxPos : 0 < Vmax := by
    have hposR : (0 : ℝ) < (Vmax : ℝ) := (div_pos hUpos hnPos).trans hμ
    exact_mod_cast hposR
  have hsub :
      {ω : Fin U → Fin n | Vmax ≤ maxSlotCount ω} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω : Fin U → Fin n | Vmax ≤ slotCount i ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, maxSlotCount] at hω
    by_contra hnone
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists,
      not_le] at hnone
    have hle : Finset.univ.sup (fun i : Fin n ↦ slotCount i ω) ≤ Vmax - 1 := by
      refine Finset.sup_le fun i _ ↦ ?_
      have hi : slotCount i ω < Vmax := hnone i trivial
      omega
    omega
  have hunion :
      (uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ maxSlotCount ω} ≤
        ∑ i : Fin n, (uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ slotCount i ω} :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  have hsumNeTop :
      (∑ i : Fin n, (uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ slotCount i ω}) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have htoReal :
      ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ maxSlotCount ω}).toReal ≤
        ∑ i : Fin n,
          ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ slotCount i ω}).toReal := by
    calc
      ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ maxSlotCount ω}).toReal
          ≤ (∑ i : Fin n,
              (uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ slotCount i ω}).toReal :=
        ENNReal.toReal_mono hsumNeTop hunion
      _ = ∑ i : Fin n,
            ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ slotCount i ω}).toReal :=
        ENNReal.toReal_sum fun i _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  calc
    ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ maxSlotCount ω}).toReal
        ≤ ∑ i : Fin n,
            ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ slotCount i ω}).toReal := htoReal
    _ ≤ ∑ _i : Fin n, Real.exp (-wrapRateFn (Vmax : ℝ) ((U : ℝ) / (n : ℝ))) :=
      Finset.sum_le_sum fun i _ ↦ prob_slotCount_ge_le hU hμ i
    _ = (n : ℝ) * Real.exp (-wrapRateFn (Vmax : ℝ) ((U : ℝ) / (n : ℝ))) := by
      simp

/-- At `U = 0` increments and `V_max ≥ 1`, no slot can wrap around, so `Pr[max_i X_i ≥ V_max] = 0`
(complementing the `0 < U` domain guard of `prob_maxSlotCount_ge_le`). -/
theorem prob_maxSlotCount_ge_zero {n Vmax : ℕ} [NeZero n] (hV : 1 ≤ Vmax) :
    ((uniformReusePMF 0 n).toOuterMeasure {ω | Vmax ≤ maxSlotCount ω}).toReal = 0 := by
  have hempty : {ω : Fin 0 → Fin n | Vmax ≤ maxSlotCount ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hzero : maxSlotCount ω = 0 := by
      simp [maxSlotCount, slotCount]
    omega
  rw [hempty]
  simp

/-! ### Analytic properties and unique safe budget `μ_δ` (`main.tex:699`) -/

/-- `g(V_max) = 0` for `V_max > 0`. -/
theorem wrapRateFn_self {Vmax : ℝ} (hV : 0 < Vmax) :
    wrapRateFn Vmax Vmax = 0 := by
  rw [wrapRateFn, div_self hV.ne', Real.log_one, mul_zero, zero_sub, neg_add_cancel]

/-- `g(μ) > 0` for every `0 < μ < V_max` (`main.tex:693`). -/
theorem wrapRateFn_pos {Vmax μ : ℝ} (hμ0 : 0 < μ) (hμV : μ < Vmax) :
    0 < wrapRateFn Vmax μ := by
  have hV : 0 < Vmax := hμ0.trans hμV
  have hdiv : μ / Vmax < 1 := (div_lt_one hV).2 hμV
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hμ0 hV) hdiv.ne
  have hlogInv : Real.log (Vmax / μ) = -Real.log (μ / Vmax) := by
    rw [← Real.log_inv, inv_div]
  rw [wrapRateFn, hlogInv]
  have hmul : Vmax * (μ / Vmax - 1) = μ - Vmax := by
    field_simp [hV.ne']
  nlinarith [mul_lt_mul_of_pos_left hlog hV]

/-- `g(μ)` is strictly decreasing on `(0, V_max)` (`main.tex:693-699`). -/
theorem wrapRateFn_strictAntiOn {Vmax : ℝ} (hV : 0 < Vmax) :
    StrictAntiOn (wrapRateFn Vmax) (Set.Ioo 0 Vmax) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have hbV : b < Vmax := hb.2
  have hdiv : a / b < 1 := (div_lt_one hb0).2 hab
  have hlog := Real.log_lt_sub_one_of_pos (div_pos ha0 hb0) hdiv.ne
  have hdiff : wrapRateFn Vmax a - wrapRateFn Vmax b = Vmax * Real.log (b / a) - (b - a) := by
    rw [wrapRateFn, wrapRateFn, Real.log_div hV.ne' ha0.ne', Real.log_div hV.ne' hb0.ne',
      Real.log_div hb0.ne' ha0.ne']
    ring
  have hlogInv : Real.log (b / a) = -Real.log (a / b) := by
    rw [← Real.log_inv, inv_div]
  have h1 : (b - a) / b < Real.log (b / a) := by
    rw [hlogInv]
    have : a / b - 1 = -((b - a) / b) := by field_simp [hb0.ne']; ring
    linarith
  have h2 : b - a < Vmax * ((b - a) / b) := by
    have hpos : 0 < (b - a) / b := div_pos (by linarith) hb0
    have hmul : b * ((b - a) / b) < Vmax * ((b - a) / b) := mul_lt_mul_of_pos_right hbV hpos
    have hcancel : b * ((b - a) / b) = b - a := by field_simp [hb0.ne']
    linarith
  have h3 : Vmax * ((b - a) / b) < Vmax * Real.log (b / a) := mul_lt_mul_of_pos_left h1 hV
  linarith

/-- **Unique safe-budget mean `μ_δ`** (Section 5.2, `main.tex:699`): for `V_max > 0`, `n ≥ 1`,
and failure probability target `0 < δ < n`, there exists a unique `μ_δ ∈ (0, V_max)` solving
`n * exp (-g(μ_δ)) = δ`. -/
theorem existsUnique_safeMean {Vmax n δ : ℝ} (hV : 0 < Vmax) (hδ0 : 0 < δ) (hδn : δ < n) :
    ∃! μ : ℝ, μ ∈ Set.Ioo 0 Vmax ∧ n * Real.exp (-wrapRateFn Vmax μ) = δ := by
  have hn0 : 0 < n := hδ0.trans hδn
  have htargetPos : 0 < Real.log (n / δ) := Real.log_pos ((one_lt_div hδ0).2 hδn)
  let c : ℝ := Real.log (n / δ) / Vmax + 1
  have hcPos : 0 < c := by positivity
  let μ0 : ℝ := Vmax * Real.exp (-c)
  have hμ0Pos : 0 < μ0 := mul_pos hV (Real.exp_pos _)
  have hμ0LtV : μ0 < Vmax := by
    have hexp : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  have hgμ0 : Real.log (n / δ) < wrapRateFn Vmax μ0 := by
    have hdiv : Vmax / μ0 = Real.exp c := by
      simp only [μ0]
      rw [div_eq_iff hμ0Pos.ne', mul_comm, mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one]
    rw [wrapRateFn, hdiv, Real.log_exp]
    have hVc : Vmax * c = Real.log (n / δ) + Vmax := by
      simp only [c]
      field_simp [hV.ne']
    linarith
  have hcont : ContinuousOn (fun μ ↦ wrapRateFn Vmax μ) (Set.Icc μ0 Vmax) := by
    intro μ hμ
    have hμPos : 0 < μ := lt_of_lt_of_le hμ0Pos hμ.1
    have hdivCont : ContinuousAt (fun x ↦ Vmax / x) μ :=
      continuousAt_const.div continuousAt_id hμPos.ne'
    have hlogCont : ContinuousAt (fun x ↦ Real.log (Vmax / x)) μ :=
      (Real.continuousAt_log (div_pos hV hμPos).ne').comp hdivCont
    exact (((continuousAt_const.mul hlogCont).sub continuousAt_const).add
      continuousAt_id).continuousWithinAt
  have hmemIcc : Real.log (n / δ) ∈ Set.Icc (wrapRateFn Vmax Vmax) (wrapRateFn Vmax μ0) := by
    rw [wrapRateFn_self hV]
    exact ⟨htargetPos.le, hgμ0.le⟩
  obtain ⟨μ, hμIcc, hμEq⟩ := intermediate_value_Icc' hμ0LtV.le hcont hmemIcc
  dsimp only at hμEq
  have hμPos : 0 < μ := lt_of_lt_of_le hμ0Pos hμIcc.1
  have hμLtV : μ < Vmax := by
    rcases eq_or_lt_of_le hμIcc.2 with rfl | hlt
    · rw [wrapRateFn_self hV] at hμEq
      linarith
    · exact hlt
  have hsolve : n * Real.exp (-wrapRateFn Vmax μ) = δ := by
    rw [hμEq, Real.exp_neg, Real.exp_log (div_pos hn0 hδ0)]
    field_simp [hn0.ne', hδ0.ne']
  refine ⟨μ, ⟨⟨hμPos, hμLtV⟩, hsolve⟩, ?_⟩
  intro μ' ⟨hμ'Ioo, hsolve'⟩
  have hEqExp : Real.exp (-wrapRateFn Vmax μ') = Real.exp (-wrapRateFn Vmax μ) := by
    have : n * Real.exp (-wrapRateFn Vmax μ') = n * Real.exp (-wrapRateFn Vmax μ) :=
      hsolve'.trans hsolve.symm
    exact mul_left_cancel₀ hn0.ne' this
  have hEqG : wrapRateFn Vmax μ' = wrapRateFn Vmax μ := by
    have := Real.exp_injective hEqExp
    linarith
  exact (wrapRateFn_strictAntiOn hV).injOn hμ'Ioo ⟨hμPos, hμLtV⟩ hEqG

/-- Any increment budget `0 < U` with mean `U / n ≤ μ_δ` satisfies the target failure bound
`Pr[max_i X_i ≥ V_max] ≤ δ` (`main.tex:699`). -/
theorem prob_maxSlotCount_ge_le_of_le_safeMean {U n Vmax : ℕ} [NeZero n] {δ μδ : ℝ}
    (hU : 0 < U) (hμδ : μδ ∈ Set.Ioo (0 : ℝ) (Vmax : ℝ))
    (hsolve : (n : ℝ) * Real.exp (-wrapRateFn (Vmax : ℝ) μδ) = δ)
    (hbudget : (U : ℝ) / (n : ℝ) ≤ μδ) :
    ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ maxSlotCount ω}).toReal ≤ δ := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.2 hU
  have hVpos : (0 : ℝ) < (Vmax : ℝ) := hμδ.1.trans hμδ.2
  have hμlt : (U : ℝ) / (n : ℝ) < (Vmax : ℝ) := lt_of_le_of_lt hbudget hμδ.2
  have hgLe : wrapRateFn (Vmax : ℝ) μδ ≤ wrapRateFn (Vmax : ℝ) ((U : ℝ) / (n : ℝ)) := by
    rcases eq_or_lt_of_le hbudget with hEq | hlt
    · rw [hEq]
    · exact ((wrapRateFn_strictAntiOn hVpos) ⟨div_pos hUpos hnPos, hμlt⟩ hμδ hlt).le
  calc
    ((uniformReusePMF U n).toOuterMeasure {ω | Vmax ≤ maxSlotCount ω}).toReal
        ≤ (n : ℝ) * Real.exp (-wrapRateFn (Vmax : ℝ) ((U : ℝ) / (n : ℝ))) :=
      prob_maxSlotCount_ge_le hU hμlt
    _ ≤ (n : ℝ) * Real.exp (-wrapRateFn (Vmax : ℝ) μδ) := by
      gcongr
    _ = δ := hsolve

/-! ### Elementary `log (1 + t)` Taylor bounds and paper numerical calibration (`main.tex:699`) -/

private theorem log_one_add_ge_deg4 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
  have hfDeriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (x ^ 4 / (1 + x)) x := by
    intro x hx
    have hx1 : (1 + x : ℝ) ≠ 0 := by linarith [Set.mem_Ici.1 hx]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      simpa [one_div] using h1.log hx1
    have hpoly :
        HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4)
          (1 - x + x ^ 2 - x ^ 3) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
        simpa using ((hasDerivAt_pow 3 x).div_const (3 : ℝ))
      have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
        simpa using ((hasDerivAt_pow 4 x).div_const (4 : ℝ))
      exact ((h1.fun_sub h2).fun_add h3).fun_sub h4
    have hEq : 1 / (1 + x) - (1 - x + x ^ 2 - x ^ 3) = x ^ 4 / (1 + x) := by
      field_simp [hx1]
      ring
    simpa only [f, hEq] using hlog.fun_sub hpoly
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hfDeriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hfDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hfDeriv x (interior_subset hx)).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        positivity)
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  linarith [show f t = Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4) from rfl]

private theorem log_one_add_le_deg5 {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 := by
  let g : ℝ → ℝ := fun x ↦
    (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5) - Real.log (1 + x)
  have hgDeriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (x ^ 5 / (1 + x)) x := by
    intro x hx
    have hx1 : (1 + x : ℝ) ≠ 0 := by linarith [Set.mem_Ici.1 hx]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      simpa [one_div] using h1.log hx1
    have hpoly :
        HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + y ^ 5 / 5)
          (1 - x + x ^ 2 - x ^ 3 + x ^ 4) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
        simpa using ((hasDerivAt_pow 3 x).div_const (3 : ℝ))
      have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
        simpa using ((hasDerivAt_pow 4 x).div_const (4 : ℝ))
      have h5 : HasDerivAt (fun y : ℝ ↦ y ^ 5 / 5) (x ^ 4) x := by
        simpa using ((hasDerivAt_pow 5 x).div_const (5 : ℝ))
      exact (((h1.fun_sub h2).fun_add h3).fun_sub h4).fun_add h5
    have hEq : (1 - x + x ^ 2 - x ^ 3 + x ^ 4) - 1 / (1 + x) = x ^ 5 / (1 + x) := by
      field_simp [hx1]
      ring
    simpa only [g, hEq] using hpoly.fun_sub hlog
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hgDeriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hgDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hgDeriv x (interior_subset hx)).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        positivity)
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle
  linarith [show g t =
    (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5) - Real.log (1 + t) from rfl]

/-- **Calibration of MERIT's 16-bit version lifetime** (Section 5.2, `main.tex:699`):
for `V_max = 2^16 = 65536`, `n = 10^8`, and `δ = 10^{-6}`:
1. At `μ = 63501`, `10^8 * exp (-g(63501)) < 10^{-6}` (so `U = 6.3501 × 10^{12}` increments achieve
   wrap-around probability strictly below `10^{-6}`).
2. At `μ = 63502`, `10^{-6} < 10^8 * exp (-g(63502))`.
3. Consequently, the unique root `μ_δ ∈ (0, 65536)` solving `10^8 * exp (-g(μ_δ)) = 10^{-6}`
   satisfies `63501 < μ_δ < 63502` (rounding to `63502`, with `U_safe = 10^8 * μ_δ ≈ 6.35 × 10^{12}`
   increments, exceeding `20.1` years at `10^4` increments/second). -/
theorem merit_calibration_bounds :
    (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) 63501) < (10 : ℝ) ^ (-6 : ℤ) ∧
      (10 : ℝ) ^ (-6 : ℤ) < (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) 63502) ∧
      ∀ μδ : ℝ, μδ ∈ Set.Ioo (0 : ℝ) (meritMaxVersion : ℝ) →
        (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) μδ) = (10 : ℝ) ^ (-6 : ℤ) →
        63501 < μδ ∧ μδ < 63502 := by
  have hV : (meritMaxVersion : ℝ) = 65536 := by rw [meritMaxVersion_eq]; norm_num
  have hlog10_lo : (2.3025850926 : ℝ) < Real.log 10 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlog10_hi : Real.log 10 < (2.3025850934 : ℝ) := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h14log10 : Real.log ((10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ)) = 14 * Real.log 10 := by
    have hpow : (10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ) = (10 : ℝ) ^ (14 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have hg63501 : 14 * Real.log 10 < wrapRateFn (meritMaxVersion : ℝ) 63501 := by
    rw [hV, wrapRateFn]
    have hratio : (65536 : ℝ) / 63501 = 1 + (2035 : ℝ) / 63501 := by norm_num
    rw [hratio]
    have hlb := log_one_add_ge_deg4 (t := (2035 : ℝ) / 63501) (by norm_num)
    have hnum : 14 * (2.3025850934 : ℝ) <
        65536 * ((2035 : ℝ) / 63501 - ((2035 : ℝ) / 63501) ^ 2 / 2 +
          ((2035 : ℝ) / 63501) ^ 3 / 3 - ((2035 : ℝ) / 63501) ^ 4 / 4) - 65536 + 63501 := by
      norm_num
    nlinarith [hnum, hlb, hlog10_hi]
  have hg63502 : wrapRateFn (meritMaxVersion : ℝ) 63502 < 14 * Real.log 10 := by
    rw [hV, wrapRateFn]
    have hratio : (65536 : ℝ) / 63502 = 1 + (2034 : ℝ) / 63502 := by norm_num
    rw [hratio]
    have hub := log_one_add_le_deg5 (t := (2034 : ℝ) / 63502) (by norm_num)
    have hnum :
        65536 * ((2034 : ℝ) / 63502 - ((2034 : ℝ) / 63502) ^ 2 / 2 +
          ((2034 : ℝ) / 63502) ^ 3 / 3 - ((2034 : ℝ) / 63502) ^ 4 / 4 +
          ((2034 : ℝ) / 63502) ^ 5 / 5) - 65536 + 63502 < 14 * (2.3025850926 : ℝ) := by
      norm_num
    nlinarith [hnum, hub, hlog10_lo]
  have h1 : (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) 63501) <
      (10 : ℝ) ^ (-6 : ℤ) := by
    have hlt : Real.log ((10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ)) <
        wrapRateFn (meritMaxVersion : ℝ) 63501 := by
      rwa [h14log10]
    have hexp : Real.exp (-wrapRateFn (meritMaxVersion : ℝ) 63501) <
        ((10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ))⁻¹ := by
      rw [← Real.exp_log (show (0 : ℝ) < (10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ) by norm_num),
        ← Real.exp_neg]
      exact Real.exp_lt_exp.2 (by linarith [hlt])
    have hmul := mul_lt_mul_of_pos_left hexp (show (0 : ℝ) < (10 ^ 8 : ℝ) by norm_num)
    have hsimp : (10 ^ 8 : ℝ) * ((10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ))⁻¹ = (10 : ℝ) ^ (-6 : ℤ) := by
      norm_num
    rwa [hsimp] at hmul
  have h2 : (10 : ℝ) ^ (-6 : ℤ) <
      (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) 63502) := by
    have hlt : wrapRateFn (meritMaxVersion : ℝ) 63502 <
        Real.log ((10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ)) := by
      rwa [h14log10]
    have hexp : ((10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ))⁻¹ <
        Real.exp (-wrapRateFn (meritMaxVersion : ℝ) 63502) := by
      rw [← Real.exp_log (show (0 : ℝ) < (10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ) by norm_num),
        ← Real.exp_neg]
      exact Real.exp_lt_exp.2 (by linarith [hlt])
    have hmul := mul_lt_mul_of_pos_left hexp (show (0 : ℝ) < (10 ^ 8 : ℝ) by norm_num)
    have hsimp : (10 ^ 8 : ℝ) * ((10 ^ 8 : ℝ) / (10 : ℝ) ^ (-6 : ℤ))⁻¹ = (10 : ℝ) ^ (-6 : ℤ) := by
      norm_num
    rwa [hsimp] at hmul
  refine ⟨h1, h2, fun μδ hIoo hEq ↦ ?_⟩
  have hVpos : (0 : ℝ) < (meritMaxVersion : ℝ) := by rw [hV]; norm_num
  have h63501Ioo : (63501 : ℝ) ∈ Set.Ioo (0 : ℝ) (meritMaxVersion : ℝ) := by rw [hV]; norm_num
  have h63502Ioo : (63502 : ℝ) ∈ Set.Ioo (0 : ℝ) (meritMaxVersion : ℝ) := by rw [hV]; norm_num
  constructor
  · by_contra hle
    push Not at hle
    have hg : wrapRateFn (meritMaxVersion : ℝ) 63501 ≤ wrapRateFn (meritMaxVersion : ℝ) μδ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact ((wrapRateFn_strictAntiOn hVpos) hIoo h63501Ioo hlt).le
    have hleExp :
        (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) μδ) ≤
          (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) 63501) := by
      gcongr
    linarith
  · by_contra hge
    push Not at hge
    have hg : wrapRateFn (meritMaxVersion : ℝ) μδ ≤ wrapRateFn (meritMaxVersion : ℝ) 63502 := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_rfl
      · exact ((wrapRateFn_strictAntiOn hVpos) h63502Ioo hIoo hlt).le
    have hleExp :
        (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) 63502) ≤
          (10 ^ 8 : ℝ) * Real.exp (-wrapRateFn (meritMaxVersion : ℝ) μδ) := by
      gcongr
    linarith

/-- Concrete non-vacuity witness for `prob_maxSlotCount_ge_le` with `U = 2`, `n = 2`, `V_max = 2`
(`μ = 1 < 2`), alongside the paper's `n = 10^8, U = 6.3501 × 10^{12}, V_max = 65536` safety
guarantee. -/
theorem versionLifetime_nonvacuity_witness :
    ((uniformReusePMF 2 2).toOuterMeasure {ω | 2 ≤ maxSlotCount ω}).toReal ≤
      (2 : ℝ) * Real.exp (-wrapRateFn 2 ((2 : ℝ) / 2)) ∧
    ((uniformReusePMF (63501 * 10 ^ 8) (10 ^ 8)).toOuterMeasure
      {ω | meritMaxVersion ≤ maxSlotCount ω}).toReal < (10 : ℝ) ^ (-6 : ℤ) := by
  have h1 :
      ((uniformReusePMF 2 2).toOuterMeasure {ω | 2 ≤ maxSlotCount ω}).toReal ≤
        (2 : ℝ) * Real.exp (-wrapRateFn 2 ((2 : ℝ) / 2)) :=
    prob_maxSlotCount_ge_le (U := 2) (n := 2) (Vmax := 2) (by norm_num) (by norm_num)
  have h2 :
      ((uniformReusePMF (63501 * 10 ^ 8) (10 ^ 8)).toOuterMeasure
        {ω | meritMaxVersion ≤ maxSlotCount ω}).toReal < (10 : ℝ) ^ (-6 : ℤ) := by
    have hμ : ((63501 * 10 ^ 8 : ℕ) : ℝ) / ((10 ^ 8 : ℕ) : ℝ) = 63501 := by norm_num
    have hlt : ((63501 * 10 ^ 8 : ℕ) : ℝ) / ((10 ^ 8 : ℕ) : ℝ) < (meritMaxVersion : ℝ) := by
      rw [hμ, meritMaxVersion_eq]
      norm_num
    have hbound := prob_maxSlotCount_ge_le (U := 63501 * 10 ^ 8) (n := 10 ^ 8)
      (Vmax := meritMaxVersion) (by norm_num) hlt
    have hnEq : ((10 ^ 8 : ℕ) : ℝ) = (10 ^ 8 : ℝ) := by norm_num
    rw [hμ, hnEq] at hbound
    exact lt_of_le_of_lt hbound merit_calibration_bounds.1
  exact ⟨h1, h2⟩

end Papers.arxiv_2607_29173
