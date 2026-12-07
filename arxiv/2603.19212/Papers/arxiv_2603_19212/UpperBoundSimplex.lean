module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs
public import Papers.arxiv_2603_19212.MultiplicativeBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2603_19212.PrimeDensity
import Papers.arxiv_2603_19212.Propinquity
import Papers.arxiv_2603_19212.UpperSimplex

/-!
# Upper Bound on the Restricted Divisor Propinquity Sum (Lemma 4.4 and Section 4)

Formalizes Lemma 4.4 and the three-range upper bound on
`∑_{a ∈ P(2y) ∩ S_Q} L(a) / a` in terms of `poissonWeightedSum (poissonParam δ y) (thresholdIdx y)`
from Section 4 of Jeremy Schlitt, *Multiplication tables for integers with restricted prime
factors* (`arXiv:2603.19212v2`), proved directly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_19212.restrictedPropinquitySum`
- `Papers.arxiv_2603_19212.restrictedPropinquitySum_def`
- `Papers.arxiv_2603_19212.restrictedPropinquitySum_nonneg`
- `Papers.arxiv_2603_19212.sum_smoothSquarefree_restricted_eq_sum_restrictedPropinquitySum`
- `Papers.arxiv_2603_19212.exists_restrictedPropinquitySum_le`
- `Papers.arxiv_2603_19212.exists_sum_smoothSquarefree_divisorPropinquity_le`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`, Section 4):
- Definition of `T_Q(k, 2y)`: `restrictedPropinquitySum`
- Lemma 4.4: `exists_restrictedPropinquitySum_le`
- Three-range bound (`k > 10 v`, `v < k ≤ 10 v`, `0 ≤ k ≤ v`):
  `exists_sum_smoothSquarefree_divisorPropinquity_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set Finset
open scoped ENNReal

/-! ### Restricted Propinquity Sum `T_Q(k, z)` and Partition by Prime Factor Count -/

/-- Restricted divisor propinquity sum `T_Q(k, z) = ∑_{a ∈ P(z) ∩ S_Q, ω(a) = k} L(a) / a`. -/
noncomputable def restrictedPropinquitySum (Q : Set ℕ) (k : ℕ) (z : ℝ) : ℝ :=
  ∑ a ∈ @Finset.filter ℕ (fun a ↦ a ∈ restrictedInts Q ∧ a.primeFactors.card = k)
      (Classical.decPred _) (smoothSquarefreeFinset z),
    divisorPropinquity a / (a : ℝ)

/-- Definitional unfolding of `restrictedPropinquitySum`. -/
lemma restrictedPropinquitySum_def (Q : Set ℕ) (k : ℕ) (z : ℝ) :
    restrictedPropinquitySum Q k z =
      ∑ a ∈ @Finset.filter ℕ (fun a ↦ a ∈ restrictedInts Q ∧ a.primeFactors.card = k)
          (Classical.decPred _) (smoothSquarefreeFinset z),
        divisorPropinquity a / (a : ℝ) := by
  rw [restrictedPropinquitySum]

/-- `restrictedPropinquitySum Q k z` is nonnegative. -/
lemma restrictedPropinquitySum_nonneg (Q : Set ℕ) (k : ℕ) (z : ℝ) :
    0 ≤ restrictedPropinquitySum Q k z :=
  Finset.sum_nonneg fun a _ ↦ div_nonneg (divisorPropinquity_nonneg a) (Nat.cast_nonneg a)

/-- Partition of `∑_{a ∈ P(z) ∩ S_Q} L(a) / a` by `ω(a) = a.primeFactors.card`. -/
lemma sum_smoothSquarefree_restricted_eq_sum_restrictedPropinquitySum (Q : Set ℕ) (z : ℝ)
    {N : ℕ}
    (hN : ∀ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
        (smoothSquarefreeFinset z),
      a.primeFactors.card ≤ N) :
    ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
        (smoothSquarefreeFinset z),
      divisorPropinquity a / (a : ℝ) =
      ∑ k ∈ Finset.range (N + 1), restrictedPropinquitySum Q k z := by
  classical
  have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint (fun k ↦
      @Finset.filter ℕ (fun a ↦ a ∈ restrictedInts Q ∧ a.primeFactors.card = k)
        (Classical.decPred _) (smoothSquarefreeFinset z)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.2.symm.trans ha₂.2.2)
  have hbiU : (Finset.range (N + 1)).biUnion (fun k ↦
      @Finset.filter ℕ (fun a ↦ a ∈ restrictedInts Q ∧ a.primeFactors.card = k)
        (Classical.decPred _) (smoothSquarefreeFinset z)) =
      @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
        (smoothSquarefreeFinset z) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, haP, haQ, _⟩; exact ⟨haP, haQ⟩
    · rintro ⟨haP, haQ⟩
      refine ⟨a.primeFactors.card, ?_, haP, haQ, rfl⟩
      exact Nat.lt_succ_of_le (hN a (Finset.mem_filter.mpr ⟨haP, haQ⟩))
  rw [← hbiU, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ (restrictedPropinquitySum_def Q k z).symm

private lemma restrictedPropinquitySum_zero (Q : Set ℕ) (z : ℝ) :
    restrictedPropinquitySum Q 0 z = Real.log 2 := by
  rw [restrictedPropinquitySum_def]
  have hfilt : @Finset.filter ℕ (fun a ↦ a ∈ restrictedInts Q ∧ a.primeFactors.card = 0)
      (Classical.decPred _) (smoothSquarefreeFinset z) = {1} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_smoothSquarefreeFinset_iff,
      mem_smoothSquarefree_iff]
    constructor
    · rintro ⟨⟨ha1, _, _⟩, _, hcard⟩
      have hemp : a.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      rcases Nat.primeFactors_eq_empty.mp hemp with rfl | rfl
      · omega
      · rfl
    · rintro rfl
      exact ⟨⟨le_rfl, squarefree_one, by simp⟩, one_mem_restrictedInts Q, by simp⟩
  rw [hfilt, Finset.sum_singleton, divisorPropinquity_one, Nat.cast_one, div_one]

private lemma prod_primeFactors_of_sqf {a : ℕ} (ha1 : 1 ≤ a) (hsqf : Squarefree a) :
    ∏ p ∈ a.primeFactors, p = a := by
  have ha0 : a ≠ 0 := by omega
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization ha0]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hle1 : a.factorization p ≤ 1 := hsqf.natFactorization_le_one p
  have hpos : 0 < a.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization a ▸ hp))
  have heq : a.factorization p = 1 := by omega
  rw [heq, pow_one]

private lemma restrictedPropinquitySum_eq_sum_powersetCard {Q : Set ℕ} [DecidablePred (· ∈ Q)]
    (hprime : ∀ p ∈ Q, p.Prime) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    restrictedPropinquitySum Q k z =
      ∑ s ∈ ((Finset.Icc 1 ⌊z⌋₊).filter (· ∈ Q)).powersetCard k,
        divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ) := by
  classical
  let P : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter (· ∈ Q)
  rw [restrictedPropinquitySum_def]
  refine Finset.sum_bij (fun a _ ↦ a.primeFactors) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha
    rcases ha with ⟨haP, haQ, hcard⟩
    rcases mem_smoothSquarefreeFinset_iff.mp haP with ⟨_, _, hpf⟩
    refine Finset.mem_powersetCard.mpr ⟨fun p hp ↦ ?_, hcard⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
      Nat.le_floor (hpf p hp)⟩, (mem_restrictedInts_iff.mp haQ).2 p hp⟩
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_filter] at ha₁ ha₂
    have h1 := mem_smoothSquarefreeFinset_iff.mp ha₁.1
    have h2 := mem_smoothSquarefreeFinset_iff.mp ha₂.1
    rw [← prod_primeFactors_of_sqf h1.1 h1.2.1, ← prod_primeFactors_of_sqf h2.1 h2.2.1, h]
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨hsP, hscard⟩
    have hsPrime : ∀ p ∈ s, p.Prime := fun p hp ↦ hprime p (Finset.mem_filter.mp (hsP hp)).2
    have hpf_eq : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hsPrime
    refine ⟨∏ p ∈ s, p, ?_, hpf_eq⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_, ?_⟩
    · refine mem_smoothSquarefreeFinset_iff.mpr ⟨Finset.prod_pos fun p hp ↦ (hsPrime p hp).pos,
        squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦
          Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hsPrime p hp)
            (hsPrime q hq)).mpr hpq)) fun p hp ↦ (hsPrime p hp).prime.squarefree,
        fun p hp ↦ ?_⟩
      rw [hpf_eq] at hp
      exact (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsP hp)).1).2).trans
        (Nat.floor_le hz)
    · refine mem_restrictedInts_iff.mpr ⟨Finset.prod_pos fun p hp ↦ (hsPrime p hp).pos,
        fun p hp ↦ ?_⟩
      rw [hpf_eq] at hp
      exact (Finset.mem_filter.mp (hsP hp)).2
    · rw [hpf_eq, hscard]
  · intro a ha
    simp only [Finset.mem_filter] at ha
    have h1 := mem_smoothSquarefreeFinset_iff.mp ha.1
    rw [prod_primeFactors_of_sqf h1.1 h1.2.1]

/-! ### Elementary Prime Reciprocal, Combinatorial, and Series Helpers -/

private lemma abs_primeRecipSumIn_sub_delta_log_log_le {Q : Set ℕ} {δ κ x : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hx : 2 ≤ x) :
    |primeRecipSumIn Q x - δ * Real.log (Real.log x)| ≤ 11 * κ := by
  have h1 := abs_primeRecipSumIn_sub_le hQ hx
  have h2 := abs_primeDensityConst_le hQ
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : (1 / 2 : ℝ) < Real.log x := hlog2.trans_le (Real.log_le_log two_pos hx)
  have hκ0 : 0 ≤ κ := by linarith [hQ.2.2.2.1]
  have h4div : 4 * κ / Real.log x ≤ 8 * κ :=
    (div_le_div_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) hlogx.le).trans_eq
      (by ring)
  have htri : |primeRecipSumIn Q x - δ * Real.log (Real.log x)| ≤
      |primeRecipSumIn Q x - (δ * Real.log (Real.log x) + primeDensityConst Q δ)| +
        |primeDensityConst Q δ| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_add_le
      (primeRecipSumIn Q x - (δ * Real.log (Real.log x) + primeDensityConst Q δ))
      (primeDensityConst Q δ)
  linarith

private lemma primeRecipSumIn_two_mul_le {Q : Set ℕ} {δ κ y : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hy : Real.exp (Real.exp 1) < y) :
    primeRecipSumIn Q (2 * y) ≤ δ * Real.log (Real.log y) + 12 * κ := by
  have hy_gt_e : Real.exp 1 < y :=
    lt_trans (Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])) hy
  have hy_pos : 0 < y := lt_trans (Real.exp_pos 1) hy_gt_e
  have h2y_ge2 : 2 ≤ 2 * y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogy_gt_e : Real.exp 1 < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  have hlogy_pos : 0 < Real.log y := lt_trans (Real.exp_pos 1) hlogy_gt_e
  have hlog2_lt_1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2y_le : Real.log (2 * y) ≤ 2 * Real.log y := by
    rw [Real.log_mul two_ne_zero hy_pos.ne']
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hll2y_le : Real.log (Real.log (2 * y)) ≤ Real.log (Real.log y) + 1 := by
    have hlog2y_pos : 0 < Real.log (2 * y) :=
      Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc Real.log (Real.log (2 * y))
        ≤ Real.log (2 * Real.log y) := Real.log_le_log hlog2y_pos hlog2y_le
      _ = Real.log 2 + Real.log (Real.log y) := Real.log_mul two_ne_zero hlogy_pos.ne'
      _ ≤ Real.log (Real.log y) + 1 := by linarith
  have habs := abs_primeRecipSumIn_sub_delta_log_log_le hQ h2y_ge2
  have hup := (abs_le.mp habs).2
  have hδ1 : δ ≤ 1 := hQ.2.2.1
  have hδ0 : 0 < δ := hQ.2.1
  have hκ2 : 2 ≤ κ := hQ.2.2.2.1
  nlinarith

private lemma factorial_mul_sum_powersetCard_prod_le {α : Type*}
    (P : Finset α) (f : α → ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) (k : ℕ) :
    (k.factorial : ℝ) * ∑ s ∈ P.powersetCard k, ∏ x ∈ s, f x ≤ (∑ x ∈ P, f x) ^ k := by
  classical
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc, pow_succ']
    have hstep : ((m : ℝ) + 1) * ∑ s ∈ P.powersetCard (m + 1), ∏ x ∈ s, f x ≤
        (∑ x ∈ P, f x) * ∑ t ∈ P.powersetCard m, ∏ x ∈ t, f x := by
      have hlhs : ((m : ℝ) + 1) * ∑ s ∈ P.powersetCard (m + 1), ∏ x ∈ s, f x =
          ∑ s ∈ P.powersetCard (m + 1), ∑ x ∈ s, f x * ∏ y ∈ s.erase x, f y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hcard : s.card = m + 1 := (Finset.mem_powersetCard.mp hs).2
        have hconst : ∑ x ∈ s, f x * ∏ y ∈ s.erase x, f y = ∑ _ ∈ s, ∏ y ∈ s, f y :=
          Finset.sum_congr rfl fun x hx ↦ Finset.mul_prod_erase s f hx
        rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add, Nat.cast_one]
      rw [hlhs]
      have hswap : ∑ s ∈ P.powersetCard (m + 1), ∑ x ∈ s, f x * ∏ y ∈ s.erase x, f y =
          ∑ x ∈ P, f x * ∑ t ∈ (P.erase x).powersetCard m, ∏ y ∈ t, f y := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨s, x⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
          refine ⟨hp.1.1 hp.2, Finset.erase_subset_erase x hp.1.1, ?_⟩
          rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega
        · intro ⟨s₁, x₁⟩ hp₁ ⟨s₂, x₂⟩ hp₂ h
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          rcases h with ⟨rfl, herase⟩
          simp only [Finset.mem_sigma] at hp₁ hp₂
          have hs : s₁ = s₂ := by
            rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, herase]
          subst hs; rfl
        · intro ⟨x, t⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
          have hxt : x ∉ t := fun hx ↦ (Finset.mem_erase.mp (hp.2.1 hx)).1 rfl
          refine ⟨⟨insert x t, x⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset hp.1 (hp.2.1.trans (Finset.erase_subset x P)), ?_⟩,
              Finset.mem_insert_self x t⟩
            rw [Finset.card_insert_of_notMem hxt, hp.2.2]
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
            exact Finset.erase_insert hxt
        · intro _ _; rfl
      rw [hswap, Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf x hx)
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.erase_subset x P)) fun t ht _ ↦ ?_
      exact Finset.prod_nonneg fun y hy ↦ hf y ((Finset.mem_powersetCard.mp ht).1 hy)
    calc ((m : ℝ) + 1) * ((m.factorial : ℝ) * ∑ s ∈ P.powersetCard (m + 1), ∏ x ∈ s, f x)
        = (m.factorial : ℝ) * (((m : ℝ) + 1) * ∑ s ∈ P.powersetCard (m + 1), ∏ x ∈ s, f x) := by
          ring
      _ ≤ (m.factorial : ℝ) * ((∑ x ∈ P, f x) * ∑ t ∈ P.powersetCard m, ∏ x ∈ t, f x) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ x ∈ P, f x) * ((m.factorial : ℝ) * ∑ t ∈ P.powersetCard m, ∏ x ∈ t, f x) := by ring
      _ ≤ (∑ x ∈ P, f x) * (∑ x ∈ P, f x) ^ m :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)

private lemma restrictedPropinquitySum_le_pow_div_factorial {Q : Set ℕ}
    (hprime : ∀ p ∈ Q, p.Prime) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    restrictedPropinquitySum Q k z ≤ (2 * primeRecipSumIn Q z) ^ k / (k.factorial : ℝ) := by
  classical
  let P : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter (· ∈ Q)
  rw [restrictedPropinquitySum_eq_sum_powersetCard hprime k hz]
  have hterm : ∀ s ∈ P.powersetCard k,
      divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        (2 : ℝ) ^ k * ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := by
    intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨hsP, hscard⟩
    let e := s.orderEmbOfFin hscard
    have hePrime : ∀ i : Fin k, (e i).Prime := fun i ↦
      hprime _ (Finset.mem_filter.mp (hsP (Finset.orderEmbOfFin_mem s hscard i))).2
    have hprod_eq : ∏ i : Fin k, e i = ∏ p ∈ s, p := by
      refine Finset.prod_bij (fun (i : Fin k) _ ↦ e i)
        (fun i _ ↦ Finset.orderEmbOfFin_mem s hscard i)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      have hmem : p ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin s hscard]; exact hp
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have hL : divisorPropinquity (∏ p ∈ s, p) ≤ (2 : ℝ) ^ k := by
      rw [← hprod_eq]
      have h1 := divisorPropinquity_prod_primes_le hePrime e.strictMono (Nat.zero_le k)
      simp only [Nat.sub_zero, not_lt_zero, Finset.filter_false, Finset.prod_empty, Nat.cast_one,
        Real.log_one, zero_add] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      exact h1.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k])
    have hprod_inv : (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) = 1 / ((∏ p ∈ s, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hprod_inv, mul_one_div]
    exact div_le_div_of_nonneg_right hL (Nat.cast_nonneg _)
  have hsum_le : ∑ s ∈ P.powersetCard k,
        divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
      (2 : ℝ) ^ k * ∑ s ∈ P.powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hcomb := factorial_mul_sum_powersetCard_prod_le P (fun p ↦ (1 : ℝ) / (p : ℝ))
    (fun _ _ ↦ by positivity) k
  have hS_eq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) = primeRecipSumIn Q z :=
    (primeRecipSumIn_def Q z).symm
  rw [hS_eq] at hcomb
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hcomb_div : ∑ s ∈ P.powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) ≤
      (primeRecipSumIn Q z) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]; exact hcomb
  calc ∑ s ∈ P.powersetCard k, divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ k * ∑ s ∈ P.powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := hsum_le
    _ ≤ (2 : ℝ) ^ k * ((primeRecipSumIn Q z) ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomb_div (by positivity)
    _ = (2 * primeRecipSumIn Q z) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring

/-! ### Lemma 4.4: Embedding into the Upper Simplex Integral -/

/-- **Lemma 4.4**: for `0 < c` and `κ ≥ 2`, there exist
`y₀ > exp (exp 1)` and constants `C₁, C₂ > 0` such that uniformly for `HasPrimeDensity Q δ κ`
with `c ≤ δ`, `y > y₀`, and `1 ≤ k ≤ 10 * thresholdIdx y`,
`T_Q(k, 2y) ≤ C₁ * (2 δ log log y + C₂ κ)^k * U_k(v)`. -/
theorem exists_restrictedPropinquitySum_le {c κ : ℝ} (hc0 : 0 < c) (hκ : 2 ≤ κ) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {y : ℝ}, y₀ < y → ∀ {k : ℕ}, 1 ≤ k → k ≤ 10 * thresholdIdx y →
          restrictedPropinquitySum Q k (2 * y) ≤
            C₁ * (2 * δ * Real.log (Real.log y) + C₂ * κ) ^ k *
              upperSimplexIntegral k (thresholdIdx y : ℝ) := by
  let L₀ : ℝ := max 2 (12 * κ / c)
  let y₀ : ℝ := Real.exp (Real.exp L₀)
  let C₁ : ℝ := Real.exp (25 * κ / c)
  refine ⟨y₀, C₁, 24, ?_, Real.exp_pos _, by norm_num, fun {Q δ} hQ hcδ {y} hy {k} _ _ ↦ ?_⟩
  · exact Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (lt_of_lt_of_le one_lt_two (le_max_left _ _)))
  classical
  have hy_gt_ee : Real.exp (Real.exp 1) < y :=
    lt_trans (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr
      (lt_of_lt_of_le one_lt_two (le_max_left _ _)))) hy
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_gt_ee
  have hlogy_gt : Real.exp L₀ < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  have hL_gt : L₀ < Real.log (Real.log y) := by
    have := Real.log_lt_log (Real.exp_pos _) hlogy_gt
    rwa [Real.log_exp] at this
  have hL_ge2 : 2 < Real.log (Real.log y) := lt_of_le_of_lt (le_max_left _ _) hL_gt
  have hL_ge_kc : 12 * κ / c < Real.log (Real.log y) := lt_of_le_of_lt (le_max_right _ _) hL_gt
  set S : ℝ := primeRecipSumIn Q (2 * y)
  set v : ℕ := thresholdIdx y
  -- Lower and upper bounds on `S = primeRecipSumIn Q (2 * y)`.
  have h2y_ge2 : 2 ≤ 2 * y := by
    have h1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
      (Real.add_one_le_exp (Real.exp 1) |>.trans hy_gt_ee.le)
    linarith
  have hS_pos : 0 < S := by
    have habs := abs_primeRecipSumIn_sub_delta_log_log_le hQ h2y_ge2
    have hlo := (abs_le.mp habs).1
    have hll_mono : Real.log (Real.log y) ≤ Real.log (Real.log (2 * y)) := by
      have hlogy_pos : 0 < Real.log y := lt_trans (Real.exp_pos _) hlogy_gt
      exact Real.log_le_log hlogy_pos (Real.log_le_log hy_pos (by linarith))
    have hcL : 12 * κ < c * Real.log (Real.log y) := by
      linarith [(div_lt_iff₀ hc0).mp hL_ge_kc]
    have hδL : c * Real.log (Real.log y) ≤ δ * Real.log (Real.log (2 * y)) :=
      mul_le_mul hcδ hll_mono (by linarith) hQ.2.1.le
    linarith
  have hS_ub : S ≤ δ * Real.log (Real.log y) + 12 * κ :=
    primeRecipSumIn_two_mul_le hQ hy_gt_ee
  have hv_ub : Real.log (Real.log y) ≤ ((v : ℝ) + 1) * Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlt := Nat.lt_floor_add_one (Real.log (Real.log y) / Real.log 2)
    rw [← thresholdIdx_def] at hlt
    exact ((div_lt_iff₀ hlog2_pos).mp hlt).le
  have hS_ub_v : S ≤ δ * ((v : ℝ) * Real.log 2) + 13 * κ := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [hQ.2.1, hQ.2.2.1]
  -- Define the prime set `P` and the disjoint subintervals `I p ⊆ (0, 1]`.
  let P : Finset ℕ := (Finset.Icc 1 ⌊2 * y⌋₊).filter (· ∈ Q)
  have hS_sum : S = ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := primeRecipSumIn_def Q (2 * y)
  let tLo : ℕ → ℝ := fun p ↦ S⁻¹ * ∑ q ∈ P.filter (· < p), (1 : ℝ) / (q : ℝ)
  let tHi : ℕ → ℝ := fun p ↦ S⁻¹ * ∑ q ∈ P.filter (· ≤ p), (1 : ℝ) / (q : ℝ)
  let I : ℕ → Set ℝ := fun p ↦ Set.Ioc (tLo p) (tHi p)
  have ht_diff : ∀ p ∈ P, tHi p - tLo p = S⁻¹ * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hins : P.filter (· ≤ p) = insert p (P.filter (· < p)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hqP, hqp⟩
        rcases eq_or_lt_of_le hqp with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hqP, hlt⟩
      · rintro (rfl | ⟨hqP, hlt⟩)
        · exact ⟨hp, le_rfl⟩
        · exact ⟨hqP, hlt.le⟩
    have hnot : p ∉ P.filter (· < p) := by simp
    dsimp only [tLo, tHi]
    rw [hins, Finset.sum_insert hnot]
    ring
  have htLo_nn : ∀ p : ℕ, 0 ≤ tLo p := fun p ↦
    mul_nonneg (inv_nonneg.mpr hS_pos.le) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have htHi_le1 : ∀ p : ℕ, tHi p ≤ 1 := fun p ↦ by
    dsimp only [tHi]
    have hsub : ∑ q ∈ P.filter (· ≤ p), (1 : ℝ) / (q : ℝ) ≤ S := by
      rw [hS_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity
    calc S⁻¹ * ∑ q ∈ P.filter (· ≤ p), (1 : ℝ) / (q : ℝ)
        ≤ S⁻¹ * S := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hS_pos.le)
      _ = 1 := inv_mul_cancel₀ hS_pos.ne'
  have ht_mono : ∀ {p₁ p₂ : ℕ}, p₁ < p₂ → tHi p₁ ≤ tLo p₂ := fun {p₁ p₂} hlt ↦ by
    dsimp only [tLo, tHi]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS_pos.le)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
        lt_of_le_of_lt (Finset.mem_filter.mp hq).2 hlt⟩)
      fun _ _ _ ↦ by positivity
  have hI_disj : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (I p₁) (I p₂) := fun {p₁ p₂} hne ↦ by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := ht_mono hlt; linarith [hx₁.2, hx₂.1]
    · have := ht_mono hgt; linarith [hx₁.1, hx₂.2]
  -- Pointwise prime logarithm bound: `log p ≤ C₁ * 2^(v * ξ)` for every `p ∈ P` and `ξ ∈ I p`.
  have hlogp_le : ∀ p ∈ P, ∀ ξ ∈ I p,
      Real.log (p : ℝ) ≤ C₁ * (2 : ℝ) ^ ((v : ℝ) * ξ) := by
    intro p hp ξ hξ
    have hpQ : p ∈ Q := (Finset.mem_filter.mp hp).2
    have hpPrime : p.Prime := hQ.1 p hpQ
    have hξ_nn : 0 ≤ ξ := le_trans (htLo_nn p) hξ.1.le
    have hξ_le1 : ξ ≤ 1 := hξ.2.trans (htHi_le1 p)
    by_cases hp2 : p = 2
    · subst hp2
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hC1_ge1 : 1 ≤ C₁ := Real.one_le_exp (by positivity)
      have h2pow_ge1 : 1 ≤ (2 : ℝ) ^ ((v : ℝ) * ξ) :=
        Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg v) hξ_nn)
      have : (1 : ℝ) ≤ C₁ * (2 : ℝ) ^ ((v : ℝ) * ξ) := by nlinarith
      simpa using hlog2_le1.trans this
    · have hp3 : 3 ≤ p := by have := hpPrime.two_le; omega
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPrime.two_le
      have hp_le_2y : p ≤ ⌊2 * y⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hsum_p : primeRecipSumIn Q (p : ℝ) = ∑ q ∈ P.filter (· ≤ p), (1 : ℝ) / (q : ℝ) := by
        rw [primeRecipSumIn_def, Nat.floor_natCast]
        congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, P]
        constructor
        · rintro ⟨⟨hq1, hqp⟩, hqQ⟩; exact ⟨⟨⟨hq1, hqp.trans hp_le_2y⟩, hqQ⟩, hqp⟩
        · rintro ⟨⟨⟨hq1, _⟩, hqQ⟩, hqp⟩; exact ⟨⟨hq1, hqp⟩, hqQ⟩
      have hSξ_ge : primeRecipSumIn Q (p : ℝ) - (1 : ℝ) / (p : ℝ) ≤ S * ξ := by
        have h1 : S * tLo p ≤ S * ξ := mul_le_mul_of_nonneg_left hξ.1.le hS_pos.le
        have h2 : S * tHi p - S * tLo p = (1 : ℝ) / (p : ℝ) := by
          rw [← mul_sub, ht_diff p hp, mul_inv_cancel_left₀ hS_pos.ne']
        have h3 : S * tHi p = primeRecipSumIn Q (p : ℝ) := by
          rw [hsum_p]; dsimp only [tHi]; rw [mul_inv_cancel_left₀ hS_pos.ne']
        linarith
      have hrecip_lo := (abs_le.mp (abs_primeRecipSumIn_sub_delta_log_log_le hQ hp_ge2)).1
      have hinvp_le : (1 : ℝ) / (p : ℝ) ≤ κ := by
        have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        linarith
      have hSξ_ub : S * ξ ≤ δ * ((v : ℝ) * Real.log 2) * ξ + 13 * κ := by
        calc S * ξ ≤ (δ * ((v : ℝ) * Real.log 2) + 13 * κ) * ξ :=
              mul_le_mul_of_nonneg_right hS_ub_v hξ_nn
          _ = δ * ((v : ℝ) * Real.log 2) * ξ + 13 * κ * ξ := by ring
          _ ≤ δ * ((v : ℝ) * Real.log 2) * ξ + 13 * κ := by nlinarith
      have hδ_ll : δ * Real.log (Real.log (p : ℝ)) ≤
          δ * ((v : ℝ) * Real.log 2 * ξ) + 25 * κ := by linarith
      have hll_le : Real.log (Real.log (p : ℝ)) ≤ (v : ℝ) * Real.log 2 * ξ + 25 * κ / c := by
        have h1 : Real.log (Real.log (p : ℝ)) ≤ (v : ℝ) * Real.log 2 * ξ + 25 * κ / δ := by
          rw [← mul_le_mul_iff_right₀ hQ.2.1]
          have : δ * ((v : ℝ) * Real.log 2 * ξ + 25 * κ / δ) =
              δ * ((v : ℝ) * Real.log 2 * ξ) + 25 * κ := by
            field_simp [hQ.2.1.ne']
          linarith
        have h2 : 25 * κ / δ ≤ 25 * κ / c :=
          div_le_div_of_nonneg_left (by positivity) hc0 hcδ
        linarith
      have hlogp_pos : 0 < Real.log (p : ℝ) := by
        exact Real.log_pos (by exact_mod_cast hpPrime.one_lt)
      calc Real.log (p : ℝ)
          = Real.exp (Real.log (Real.log (p : ℝ))) := (Real.exp_log hlogp_pos).symm
        _ ≤ Real.exp ((v : ℝ) * Real.log 2 * ξ + 25 * κ / c) := Real.exp_le_exp.mpr hll_le
        _ = C₁ * Real.exp (Real.log 2 * ((v : ℝ) * ξ)) := by
            rw [Real.exp_add]; dsimp only [C₁]; ring_nf
        _ = C₁ * (2 : ℝ) ^ ((v : ℝ) * ξ) := by
            rw [Real.rpow_def_of_pos two_pos]
  -- Define the box `B s` for each `s ∈ P.powersetCard k` and compare its integral.
  let B : Finset ℕ → Set (Fin k → ℝ) := fun s ↦
    if h : s.card = k then Set.univ.pi fun i : Fin k ↦ I (s.orderEmbOfFin h i) else ∅
  have hB_eq : ∀ {s : Finset ℕ} (hc : s.card = k),
      B s = Set.univ.pi fun i : Fin k ↦ I (s.orderEmbOfFin hc i) := fun hc ↦ by
    dsimp only [B]; split_ifs; rfl
  have hB_meas : ∀ s ∈ P.powersetCard k, MeasurableSet (B s) := fun s hs ↦ by
    rw [hB_eq (Finset.mem_powersetCard.mp hs).2]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hB_sub : ∀ s ∈ P.powersetCard k, B s ⊆ upperSimplexRegion k := fun s hs ↦ by
    have hc := (Finset.mem_powersetCard.mp hs).2
    rw [hB_eq hc]
    intro ξ hξ
    refine mem_upperSimplexRegion_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i₁ i₂ hle ↦ ?_⟩
    · exact le_trans (htLo_nn _) (hξ i trivial).1.le
    · exact (hξ i trivial).2.trans (htHi_le1 _)
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hplt : s.orderEmbOfFin hc i₁ < s.orderEmbOfFin hc i₂ :=
          (s.orderEmbOfFin hc).strictMono hlt
        have htm := ht_mono hplt
        linarith [(hξ i₁ trivial).2, (hξ i₂ trivial).1]
  have hB_disj : (P.powersetCard k : Set (Finset ℕ)).PairwiseDisjoint B := by
    intro s₁ hs₁ s₂ hs₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ξ hξ₁ hξ₂
    have hc₁ := (Finset.mem_powersetCard.mp hs₁).2
    have hc₂ := (Finset.mem_powersetCard.mp hs₂).2
    rw [hB_eq hc₁] at hξ₁
    rw [hB_eq hc₂] at hξ₂
    have he_eq : ∀ i : Fin k, s₁.orderEmbOfFin hc₁ i = s₂.orderEmbOfFin hc₂ i := by
      intro i
      by_contra hneq
      exact Set.disjoint_left.mp (hI_disj hneq) (hξ₁ i trivial) (hξ₂ i trivial)
    apply hne
    ext p
    have h1 : p ∈ s₁ ↔ p ∈ Set.range (s₁.orderEmbOfFin hc₁) := by
      rw [Finset.range_orderEmbOfFin s₁ hc₁]; rfl
    have h2 : p ∈ s₂ ↔ p ∈ Set.range (s₂.orderEmbOfFin hc₂) := by
      rw [Finset.range_orderEmbOfFin s₂ hc₂]; rfl
    rw [h1, h2]
    simp only [Set.mem_range, he_eq]
  have hB_term : ∀ s ∈ P.powersetCard k,
      divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        C₁ * (2 * S) ^ k * ∫ ξ in B s, upperIntegrand k (v : ℝ) ξ := by
    intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨hsP, hscard⟩
    let e := s.orderEmbOfFin hscard
    have heP : ∀ i : Fin k, e i ∈ P := fun i ↦ hsP (Finset.orderEmbOfFin_mem s hscard i)
    have hePrime : ∀ i : Fin k, (e i).Prime := fun i ↦ hQ.1 _ (Finset.mem_filter.mp (heP i)).2
    have hprod_eq : ∏ i : Fin k, e i = ∏ p ∈ s, p := by
      refine Finset.prod_bij (fun (i : Fin k) _ ↦ e i)
        (fun i _ ↦ Finset.orderEmbOfFin_mem s hscard i)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin s hscard]; exact hp
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have hvol_B : (volume (B s)).toReal = S⁻¹ ^ k / ((∏ p ∈ s, p : ℕ) : ℝ) := by
      have hBeq : B s = Set.univ.pi fun i : Fin k ↦ I (e i) := hB_eq hscard
      rw [hBeq, MeasureTheory.volume_pi_pi]
      have hIvol : ∀ i : Fin k, volume (I (e i)) = ENNReal.ofReal (S⁻¹ * ((1 : ℝ) / (e i : ℝ))) :=
        fun i ↦ by rw [Real.volume_Ioc, ht_diff (e i) (heP i)]
      simp_rw [hIvol]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ by positivity),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, hprod_eq, mul_one_div]
    have hpt : ∀ ξ ∈ B s,
        divisorPropinquity (∏ p ∈ s, p) ≤ C₁ * (2 : ℝ) ^ k * upperIntegrand k (v : ℝ) ξ := by
      intro ξ hξ
      have hξ' : ∀ i : Fin k, ξ i ∈ I (e i) := fun i ↦ by
        rw [hB_eq hscard] at hξ; exact hξ i trivial
      have hM_pos : 0 < C₁ * (2 : ℝ) ^ k := by positivity
      rw [← div_le_iff₀' hM_pos, upperIntegrand_def, Finset.le_inf'_iff]
      intro j _
      rw [div_le_iff₀' hM_pos]
      have hj_le : j.1 ≤ k := Nat.le_of_lt_succ j.isLt
      have hL := divisorPropinquity_prod_primes_le hePrime e.strictMono hj_le
      rw [hprod_eq] at hL
      set S_j : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1)
      have hlog_prod : Real.log ((∏ i ∈ S_j, e i : ℕ) : ℝ) = ∑ i ∈ S_j, Real.log (e i : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod fun i _ ↦ by exact_mod_cast (hePrime i).ne_zero]
      have hsum_log : ∑ i ∈ S_j, Real.log (e i : ℝ) ≤
          C₁ * ∑ i ∈ S_j, (2 : ℝ) ^ ((v : ℝ) * ξ i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hlogp_le (e i) (heP i) (ξ i) (hξ' i)
      have hlog2_le : Real.log 2 ≤ C₁ :=
        (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1).trans (Real.one_le_exp (by positivity))
      have h2pow : (2 : ℝ) ^ (k - j.1) = (2 : ℝ) ^ k * (2 : ℝ) ^ (-(j.1 : ℝ)) := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, pow_sub₀ (2 : ℝ) (by norm_num) hj_le]
      calc divisorPropinquity (∏ p ∈ s, p)
          ≤ (2 : ℝ) ^ (k - j.1) * (Real.log ((∏ i ∈ S_j, e i : ℕ) : ℝ) + Real.log 2) := hL
        _ = (2 : ℝ) ^ k * (2 : ℝ) ^ (-(j.1 : ℝ)) *
              ((∑ i ∈ S_j, Real.log (e i : ℝ)) + Real.log 2) := by rw [hlog_prod, h2pow]
        _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-(j.1 : ℝ)) *
              (C₁ * (∑ i ∈ S_j, (2 : ℝ) ^ ((v : ℝ) * ξ i)) + C₁) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum_log hlog2_le) (by positivity)
        _ = C₁ * (2 : ℝ) ^ k * ((2 : ℝ) ^ (-(j.1 : ℝ)) *
              ((∑ i ∈ S_j, (2 : ℝ) ^ ((v : ℝ) * ξ i)) + 1)) := by ring
    have hint_B : IntegrableOn (upperIntegrand k (v : ℝ)) (B s) :=
      (integrableOn_upperIntegrand k (v : ℝ)).mono_set (hB_sub s hs)
    have hvol_fin : volume (B s) ≠ ⊤ :=
      ((measure_mono (hB_sub s hs)).trans_lt
        ((volume_upperSimplexRegion_le_one k).trans_lt ENNReal.one_lt_top)).ne
    have hint_le : (volume (B s)).toReal * divisorPropinquity (∏ p ∈ s, p) ≤
        C₁ * (2 : ℝ) ^ k * ∫ ξ in B s, upperIntegrand k (v : ℝ) ξ := by
      have h1 : ∫ _ in B s, divisorPropinquity (∏ p ∈ s, p) ≤
          ∫ ξ in B s, C₁ * (2 : ℝ) ^ k * upperIntegrand k (v : ℝ) ξ :=
        setIntegral_mono_on (integrableOn_const hvol_fin) (hint_B.const_mul _)
          (hB_meas s hs) hpt
      rw [setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul] at h1
      exact h1
    rw [hvol_B] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (pow_nonneg hS_pos.le k)
    have hlhs_eq : S ^ k * (S⁻¹ ^ k / ((∏ p ∈ s, p : ℕ) : ℝ) * divisorPropinquity (∏ p ∈ s, p)) =
        divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ) := by
      have hSS : S ^ k * S⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS_pos.ne', one_pow]
      calc S ^ k * (S⁻¹ ^ k / ((∏ p ∈ s, p : ℕ) : ℝ) * divisorPropinquity (∏ p ∈ s, p))
          = (S ^ k * S⁻¹ ^ k) * (divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
            ring
        _ = divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ) := by rw [hSS, one_mul]
    have hrhs_eq : S ^ k * (C₁ * (2 : ℝ) ^ k * ∫ ξ in B s, upperIntegrand k (v : ℝ) ξ) =
        C₁ * (2 * S) ^ k * ∫ ξ in B s, upperIntegrand k (v : ℝ) ξ := by
      rw [mul_pow]; ring
    linarith
  -- Sum over all `s ∈ P.powersetCard k` and compare with `upperSimplexIntegral k v`.
  have hsum_int : ∑ s ∈ P.powersetCard k, ∫ ξ in B s, upperIntegrand k (v : ℝ) ξ ≤
      upperSimplexIntegral k (v : ℝ) := by
    rw [← MeasureTheory.integral_biUnion_finset (P.powersetCard k) hB_meas hB_disj
      (fun s hs ↦ (integrableOn_upperIntegrand k (v : ℝ)).mono_set (hB_sub s hs)),
      upperSimplexIntegral_def]
    refine MeasureTheory.setIntegral_mono_set (integrableOn_upperIntegrand k (v : ℝ))
      (Filter.Eventually.of_forall fun ξ ↦ upperIntegrand_nonneg k (v : ℝ) ξ)
      (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
    obtain ⟨s, hs, hξs⟩ := Set.mem_iUnion₂.mp hξ
    exact hB_sub s hs hξs
  have h2S_le : 2 * S ≤ 2 * δ * Real.log (Real.log y) + 24 * κ := by linarith
  have hU_nn : 0 ≤ upperSimplexIntegral k (v : ℝ) := by
    rw [upperSimplexIntegral_def]
    exact setIntegral_nonneg (measurableSet_upperSimplexRegion k) fun ξ _ ↦
      upperIntegrand_nonneg k (v : ℝ) ξ
  rw [restrictedPropinquitySum_eq_sum_powersetCard hQ.1 k (by linarith)]
  calc ∑ s ∈ P.powersetCard k, divisorPropinquity (∏ p ∈ s, p) / ((∏ p ∈ s, p : ℕ) : ℝ)
      ≤ ∑ s ∈ P.powersetCard k, C₁ * (2 * S) ^ k * ∫ ξ in B s, upperIntegrand k (v : ℝ) ξ :=
        Finset.sum_le_sum hB_term
    _ = C₁ * (2 * S) ^ k * ∑ s ∈ P.powersetCard k, ∫ ξ in B s, upperIntegrand k (v : ℝ) ξ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C₁ * (2 * S) ^ k * upperSimplexIntegral k (v : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_int (by positivity)
    _ ≤ C₁ * (2 * δ * Real.log (Real.log y) + 24 * κ) ^ k * upperSimplexIntegral k (v : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2S_le k) (by positivity))
          hU_nn

/-! ### Three-Range Upper Bound on `∑_{a ∈ P(2y) ∩ S_Q} L(a) / a` -/

private lemma geom_half_sum_le (n : ℕ) :
    ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) n
  rw [h, div_le_iff_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma linear_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have htel : (1 - r) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * r ^ j =
      (∑ j ∈ Finset.range n, r ^ j) - (n : ℝ) * r ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ]
      push_cast; ring
  have hgeom : ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, div_le_iff_of_neg (by linarith : r - 1 < 0)]
    have hmul : (1 / (1 - r)) * (r - 1) = -1 := by field_simp [h1r.ne']; ring
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  have hle1 : (1 - r) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * r ^ j ≤ 1 / (1 - r) := by
    have : 0 ≤ (n : ℝ) * r ^ n := by positivity
    linarith
  calc ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * r ^ j
      = ((1 - r) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * r ^ j) / (1 - r) := by
        field_simp [h1r.ne']
    _ ≤ (1 / (1 - r)) / (1 - r) := div_le_div_of_nonneg_right hle1 h1r.le
    _ = 1 / (1 - r) ^ 2 := by rw [div_div, sq]

private lemma poisson_ratio_step_le {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    {a : ℕ} (ha : ∀ j : ℕ, lam / ((a + j + 1 : ℕ) : ℝ) ≤ R) (d : ℕ) :
    lam ^ (a + d) / ((a + d).factorial : ℝ) ≤ R ^ d * (lam ^ a / (a.factorial : ℝ)) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hstep : lam ^ (a + (m + 1)) / ((a + (m + 1)).factorial : ℝ) =
        (lam / ((a + m + 1 : ℕ) : ℝ)) * (lam ^ (a + m) / ((a + m).factorial : ℝ)) := by
      rw [show a + (m + 1) = (a + m) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [hstep, pow_succ', mul_assoc]
    exact mul_le_mul (ha m) ih (by positivity) hR

private lemma poisson_shift_bound {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (k : ℕ) :
    (lam + M) ^ k ≤ Real.exp ((k : ℝ) * (M / lam)) * lam ^ k := by
  have h1 : 1 + M / lam ≤ Real.exp (M / lam) := by linarith [Real.add_one_le_exp (M / lam)]
  have hpow : (1 + M / lam) ^ k ≤ Real.exp ((k : ℝ) * (M / lam)) := by
    calc (1 + M / lam) ^ k
        ≤ (Real.exp (M / lam)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp ((k : ℝ) * (M / lam)) := (Real.exp_nat_mul (M / lam) k).symm
  have hrew : (lam + M) ^ k = (1 + M / lam) ^ k * lam ^ k := by
    rw [← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hlam.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hlam.le k)

private lemma poissonWeightedSum_ge_term {lam : ℝ} (hlam : 0 ≤ lam) {v k : ℕ}
    (hk1 : 1 ≤ k) (hkv : k ≤ v) :
    (lam ^ k / (k.factorial : ℝ)) * (((v - k + 1 : ℕ) : ℝ) / (v : ℝ)) ≤
      poissonWeightedSum lam v := by
  rw [poissonWeightedSum_def]
  exact Finset.single_le_sum
    (f := fun j : ℕ ↦ (lam ^ j / (j.factorial : ℝ)) * (((v - j + 1 : ℕ) : ℝ) / (v : ℝ)))
    (fun j _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hk1, hkv⟩)

private lemma poissonWeightedSum_ge_last {lam : ℝ} (hlam : 0 ≤ lam) {v : ℕ} (hv : 1 ≤ v) :
    lam ^ v / ((v + 1).factorial : ℝ) ≤ poissonWeightedSum lam v := by
  have h1 := poissonWeightedSum_ge_term hlam hv le_rfl
  simp only [Nat.sub_self, zero_add, Nat.cast_one] at h1
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hle : lam ^ v / ((v + 1).factorial : ℝ) ≤
      (lam ^ v / (v.factorial : ℝ)) * (1 / (v : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show lam ^ v / (((v : ℝ) + 1) * (v.factorial : ℝ)) =
        (lam ^ v / (v.factorial : ℝ)) * (1 / ((v : ℝ) + 1)) by field_simp]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hv_pos (by linarith)) (by positivity)
  exact hle.trans h1

private lemma sum_restrictedPropinquitySum_high_le {Q : Set ℕ}
    (hprime : ∀ p ∈ Q, p.Prime) {y lam lam₁ E_shift : ℝ} {v N : ℕ}
    (hy0 : 0 ≤ y) (hv1 : 1 ≤ v) (hlam_pos : 0 < lam) (hlam1_pos : 0 < lam₁)
    (hE : 0 ≤ E_shift) (h2S_le : 2 * primeRecipSumIn Q (2 * y) ≤ lam₁)
    (hlam1_le_2v : lam₁ ≤ 2 * (v : ℝ)) (hshift : lam₁ ^ v ≤ E_shift * lam ^ v) :
    ∑ k ∈ Finset.Icc (10 * v + 1) N, restrictedPropinquitySum Q k (2 * y) ≤
      4 * E_shift * poissonWeightedSum lam v := by
  have hpt : ∀ k ∈ Finset.Icc (10 * v + 1) N,
      restrictedPropinquitySum Q k (2 * y) ≤
        (1 / 2 : ℝ) ^ (k - (10 * v + 1)) *
          (lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ)) := by
    intro k hk
    have hk_ge : 10 * v + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 := (restrictedPropinquitySum_le_pow_div_factorial hprime k (by linarith)).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [primeRecipSumIn_nonneg Q (2 * y)]) h2S_le k)
        (by positivity))
    have h2 := poisson_ratio_step_le hlam1_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (a := 10 * v + 1) (fun j ↦ by
        rw [div_le_iff₀ (by positivity)]
        have : (4 * v : ℝ) ≤ ((10 * v + 1 + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 4 * v ≤ 10 * v + 1 + j + 1 by omega)
        linarith) (k - (10 * v + 1))
    rw [Nat.add_sub_cancel' hk_ge] at h2
    exact h1.trans h2
  have hsum_tail : ∑ k ∈ Finset.Icc (10 * v + 1) N, restrictedPropinquitySum Q k (2 * y) ≤
      2 * (lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ)) := by
    calc ∑ k ∈ Finset.Icc (10 * v + 1) N, restrictedPropinquitySum Q k (2 * y)
        ≤ ∑ k ∈ Finset.Icc (10 * v + 1) N,
            (1 / 2 : ℝ) ^ (k - (10 * v + 1)) *
              (lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.Icc (10 * v + 1) N, (1 / 2 : ℝ) ^ (k - (10 * v + 1))) *
            (lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hbij : ∑ k ∈ Finset.Icc (10 * v + 1) N, (1 / 2 : ℝ) ^ (k - (10 * v + 1)) ≤
              ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ r := by
            have himg : (Finset.Icc (10 * v + 1) N).image (fun k ↦ k - (10 * v + 1)) ⊆
                Finset.range (N + 1) := by
              intro r hr
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
              simp only [Finset.mem_Icc] at hk
              exact Finset.mem_range.mpr (by omega)
            have hinj : Set.InjOn (fun k ↦ k - (10 * v + 1))
                (Finset.Icc (10 * v + 1) N : Set ℕ) := by
              intro k₁ hk₁ k₂ hk₂ h
              simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
              dsimp only at h
              omega
            rw [← Finset.sum_image hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
          exact hbij.trans (geom_half_sum_le (N + 1))
  have hstepA : lam₁ ^ (4 * v + 1) / ((4 * v + 1).factorial : ℝ) ≤
      (2 : ℝ) ^ (3 * v) * (lam₁ ^ (v + 1) / ((v + 1).factorial : ℝ)) := by
    have h := poisson_ratio_step_le hlam1_pos.le (by norm_num : (0 : ℝ) ≤ 2) (a := v + 1)
      (fun j ↦ by
        rw [div_le_iff₀ (by positivity)]
        have : (v : ℝ) ≤ ((v + 1 + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show v ≤ v + 1 + j + 1 by omega)
        linarith) (3 * v)
    rwa [show v + 1 + 3 * v = 4 * v + 1 by omega] at h
  have hstepB : lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ (6 * v) * (lam₁ ^ (4 * v + 1) / ((4 * v + 1).factorial : ℝ)) := by
    have h := poisson_ratio_step_le hlam1_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (a := 4 * v + 1) (fun j ↦ by
        rw [div_le_iff₀ (by positivity)]
        have : (4 * v : ℝ) ≤ ((4 * v + 1 + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 4 * v ≤ 4 * v + 1 + j + 1 by omega)
        linarith) (6 * v)
    rwa [show 4 * v + 1 + 6 * v = 10 * v + 1 by omega] at h
  have h10v_le : lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ) ≤
      2 * (lam₁ ^ v / ((v + 1).factorial : ℝ)) := by
    have hpow_comb : (1 / 2 : ℝ) ^ (6 * v) * (2 : ℝ) ^ (3 * v) = (1 / 2 : ℝ) ^ (3 * v) := by
      rw [show 6 * v = 3 * v + 3 * v by omega, pow_add, mul_assoc, ← mul_pow]
      norm_num
    have hdecay : (1 / 2 : ℝ) ^ (3 * v) * lam₁ ≤ 2 := by
      have hv_pow : (v : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast (Nat.lt_two_pow_self (n := v)).le
      have h3v : (1 / 2 : ℝ) ^ (3 * v) ≤ (1 / 2 : ℝ) ^ v :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have hmul_id : (1 / 2 : ℝ) ^ v * (2 : ℝ) ^ v = 1 := by rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ (3 * v) * lam₁
          ≤ (1 / 2 : ℝ) ^ v * (2 * (v : ℝ)) :=
            mul_le_mul h3v hlam1_le_2v hlam1_pos.le (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ v * (2 * (2 : ℝ) ^ v) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * ((1 / 2 : ℝ) ^ v * (2 : ℝ) ^ v) := by ring
        _ = 2 := by rw [hmul_id, mul_one]
    calc lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ)
        ≤ (1 / 2 : ℝ) ^ (6 * v) *
            ((2 : ℝ) ^ (3 * v) * (lam₁ ^ (v + 1) / ((v + 1).factorial : ℝ))) :=
          hstepB.trans (mul_le_mul_of_nonneg_left hstepA (by positivity))
      _ = ((1 / 2 : ℝ) ^ (6 * v) * (2 : ℝ) ^ (3 * v)) * lam₁ *
            (lam₁ ^ v / ((v + 1).factorial : ℝ)) := by rw [pow_succ]; ring
      _ = ((1 / 2 : ℝ) ^ (3 * v) * lam₁) * (lam₁ ^ v / ((v + 1).factorial : ℝ)) := by
          rw [hpow_comb]
      _ ≤ 2 * (lam₁ ^ v / ((v + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hdecay (by positivity)
  calc ∑ k ∈ Finset.Icc (10 * v + 1) N, restrictedPropinquitySum Q k (2 * y)
      ≤ 2 * (lam₁ ^ (10 * v + 1) / ((10 * v + 1).factorial : ℝ)) := hsum_tail
    _ ≤ 2 * (2 * (lam₁ ^ v / ((v + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left h10v_le (by norm_num)
    _ ≤ 4 * (E_shift * lam ^ v / ((v + 1).factorial : ℝ)) := by
        have := div_le_div_of_nonneg_right hshift
          (by positivity : (0 : ℝ) ≤ ((v + 1).factorial : ℝ))
        linarith
    _ = 4 * E_shift * (lam ^ v / ((v + 1).factorial : ℝ)) := by ring
    _ ≤ 4 * E_shift * poissonWeightedSum lam v :=
        mul_le_mul_of_nonneg_left (poissonWeightedSum_ge_last hlam_pos.le hv1) (by positivity)

private lemma sum_restrictedPropinquitySum_mid_le {Q : Set ℕ}
    {y C₁ K_U lam lam₁ E_shift : ℝ} {v : ℕ}
    (hC₁ : 0 < C₁) (hKU : 0 < K_U) (hE : 0 ≤ E_shift) (hv1 : 1 ≤ v)
    (hlam_pos : 0 < lam) (hlam1_pos : 0 < lam₁)
    (hratio : lam₁ / ((v : ℝ) * Real.sqrt 2) ≤ 99 / 100)
    (hshift : lam₁ ^ v ≤ E_shift * lam ^ v)
    (hbound : ∀ k ∈ Finset.Icc (v + 1) (10 * v),
      restrictedPropinquitySum Q k (2 * y) ≤
        C₁ * K_U * (lam₁ ^ k / ((k + 1).factorial : ℝ)) *
          ((1 + |(v : ℝ) - (k : ℝ)|) /
            ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1))) :
    ∑ k ∈ Finset.Icc (v + 1) (10 * v), restrictedPropinquitySum Q k (2 * y) ≤
      C₁ * K_U * 10000 * E_shift * poissonWeightedSum lam v := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
  have hterm2 : ∀ k ∈ Finset.Icc (v + 1) (10 * v),
      restrictedPropinquitySum Q k (2 * y) ≤
        C₁ * K_U * (lam₁ ^ v / ((v + 1).factorial : ℝ)) *
          ((((k - v : ℕ) : ℝ) + 1) * (99 / 100 : ℝ) ^ (k - v)) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hkv1, _⟩
    have hstep1 := hbound k hk
    set j : ℕ := k - v
    have hkj : k = v + j := by dsimp only [j]; omega
    have habs : 1 + |(v : ℝ) - (k : ℝ)| = (j : ℝ) + 1 := by
      rw [hkj, Nat.cast_add, show (v : ℝ) - ((v : ℝ) + (j : ℝ)) = -(j : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg j)]
      ring
    have hsqrt_pow : (Real.sqrt 2) ^ j ≤ (2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1 := by
      have heq : (Real.sqrt 2) ^ j = (2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) j,
          ← Real.rpow_mul two_pos.le, hkj, Nat.cast_add]
        congr 1; ring
      linarith
    have hfac_ratio : lam₁ ^ k / ((k + 1).factorial : ℝ) ≤
        (lam₁ / (v : ℝ)) ^ j * (lam₁ ^ v / ((v + 1).factorial : ℝ)) := by
      have hfac_ineq : ((v + 1).factorial : ℝ) * (v : ℝ) ^ j ≤ ((v + j + 1).factorial : ℝ) := by
        rw [show v + j + 1 = (v + 1) + j by omega]
        have hnat : ∀ d : ℕ, (v + 1).factorial * v ^ d ≤ ((v + 1) + d).factorial := by
          intro d
          induction d with
          | zero => simp
          | succ m ih =>
            rw [show (v + 1) + (m + 1) = ((v + 1) + m) + 1 by omega, Nat.factorial_succ,
              pow_succ]
            have hvle : v ≤ (v + 1) + m + 1 := by omega
            calc (v + 1).factorial * (v ^ m * v)
                = ((v + 1).factorial * v ^ m) * v := by ring
              _ ≤ ((v + 1) + m).factorial * ((v + 1) + m + 1) := Nat.mul_le_mul ih hvle
              _ = ((v + 1) + m + 1) * ((v + 1) + m).factorial := by ring
        exact_mod_cast hnat j
      rw [hkj, pow_add, div_pow,
        show lam₁ ^ j / (v : ℝ) ^ j * (lam₁ ^ v / ((v + 1).factorial : ℝ)) =
            lam₁ ^ v * lam₁ ^ j / (((v + 1).factorial : ℝ) * (v : ℝ) ^ j) by
          rw [div_mul_div_comm, mul_comm (lam₁ ^ j), mul_comm ((v : ℝ) ^ j)]]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ineq
    have hdiv_pow : (lam₁ / (v : ℝ)) ^ j / ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1) ≤
        (99 / 100 : ℝ) ^ j := by
      calc (lam₁ / (v : ℝ)) ^ j / ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1)
          ≤ (lam₁ / (v : ℝ)) ^ j / (Real.sqrt 2) ^ j :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_pow
        _ = (lam₁ / ((v : ℝ) * Real.sqrt 2)) ^ j := by rw [← div_pow, div_div]
        _ ≤ (99 / 100 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hratio j
    calc restrictedPropinquitySum Q k (2 * y)
        ≤ C₁ * K_U * (lam₁ ^ k / ((k + 1).factorial : ℝ)) *
            (((j : ℝ) + 1) / ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1)) := by
          rw [← habs]; exact hstep1
      _ ≤ C₁ * K_U * ((lam₁ / (v : ℝ)) ^ j * (lam₁ ^ v / ((v + 1).factorial : ℝ))) *
            (((j : ℝ) + 1) / ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfac_ratio (by positivity)) (by positivity)
      _ = C₁ * K_U * (lam₁ ^ v / ((v + 1).factorial : ℝ)) *
            (((j : ℝ) + 1) * ((lam₁ / (v : ℝ)) ^ j /
              ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1))) := by ring
      _ ≤ C₁ * K_U * (lam₁ ^ v / ((v + 1).factorial : ℝ)) *
            (((j : ℝ) + 1) * (99 / 100 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiv_pow (by positivity)) (by positivity)
  have hsum_j : ∑ k ∈ Finset.Icc (v + 1) (10 * v),
      ((((k - v : ℕ) : ℝ) + 1) * (99 / 100 : ℝ) ^ (k - v)) ≤ 10000 := by
    have himg : (Finset.Icc (v + 1) (10 * v)).image (fun k ↦ k - v) ⊆
        Finset.range (9 * v + 1) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun k ↦ k - v) (Finset.Icc (v + 1) (10 * v) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at h
      omega
    rw [← Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) * (99 / 100 : ℝ) ^ j) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans
      ((linear_geom_sum_le (by norm_num) (by norm_num) (9 * v + 1)).trans_eq (by norm_num))
  calc ∑ k ∈ Finset.Icc (v + 1) (10 * v), restrictedPropinquitySum Q k (2 * y)
      ≤ ∑ k ∈ Finset.Icc (v + 1) (10 * v),
          C₁ * K_U * (lam₁ ^ v / ((v + 1).factorial : ℝ)) *
            ((((k - v : ℕ) : ℝ) + 1) * (99 / 100 : ℝ) ^ (k - v)) := Finset.sum_le_sum hterm2
    _ = C₁ * K_U * (lam₁ ^ v / ((v + 1).factorial : ℝ)) *
          ∑ k ∈ Finset.Icc (v + 1) (10 * v),
            ((((k - v : ℕ) : ℝ) + 1) * (99 / 100 : ℝ) ^ (k - v)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C₁ * K_U * (lam₁ ^ v / ((v + 1).factorial : ℝ)) * 10000 :=
        mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ ≤ C₁ * K_U * (E_shift * lam ^ v / ((v + 1).factorial : ℝ)) * 10000 := by
        have hdiv := div_le_div_of_nonneg_right hshift
          (by positivity : (0 : ℝ) ≤ ((v + 1).factorial : ℝ))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity))
          (by norm_num)
    _ = C₁ * K_U * 10000 * E_shift * (lam ^ v / ((v + 1).factorial : ℝ)) := by ring
    _ ≤ C₁ * K_U * 10000 * E_shift * poissonWeightedSum lam v :=
        mul_le_mul_of_nonneg_left (poissonWeightedSum_ge_last hlam_pos.le hv1) (by positivity)

private lemma sum_poisson_low_le {c lam : ℝ} {v : ℕ}
    (hc0 : 0 < c) (hv_ge : 10000 ≤ v) (hlam_ge_cv : c * (v : ℝ) ≤ lam)
    (hlam_le_2v : lam ≤ 2 * (v : ℝ)) (hlam_ge_16 : 16 ≤ lam) :
    ∑ k ∈ Finset.Icc 1 v, (((v - k + 1 : ℕ) : ℝ) * lam ^ k) / ((k + 1).factorial : ℝ) ≤
      (8 / c) * poissonWeightedSum lam v := by
  let g : ℕ → ℝ := fun k ↦ (((v - k + 1 : ℕ) : ℝ) * lam ^ k) / ((k + 1).factorial : ℝ)
  have hlam_pos : 0 < lam := by linarith
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  set k_cut : ℕ := ⌊lam / 4⌋₊
  have hk_cut_le_half : 2 * k_cut ≤ v := by
    have h1 : (k_cut : ℝ) ≤ lam / 4 := Nat.floor_le (by positivity)
    have h2 : (2 * k_cut : ℝ) ≤ (v : ℝ) := by linarith
    exact_mod_cast h2
  have hk_cut_ge1 : 1 ≤ k_cut := Nat.le_floor (by linarith)
  have hk_cut_lt_v : k_cut + 1 ≤ v := by omega
  have hsplit3 : ∑ k ∈ Finset.Icc 1 v, g k =
      (∑ k ∈ Finset.Icc 1 k_cut, g k) + (∑ k ∈ Finset.Icc (k_cut + 1) v, g k) := by
    have hU : Finset.Icc 1 v = Finset.Icc 1 k_cut ∪ Finset.Icc (k_cut + 1) v := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 k_cut) (Finset.Icc (k_cut + 1) v) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hU, Finset.sum_union hd]
  have hhi_pt : ∀ k ∈ Finset.Icc (k_cut + 1) v,
      g k ≤ (4 / c) * ((lam ^ k / (k.factorial : ℝ)) * (((v - k + 1 : ℕ) : ℝ) / (v : ℝ))) := by
    intro k hk
    have hk_ge : k_cut + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1_gt : lam / 4 < (k : ℝ) + 1 := by
      have hlt := Nat.lt_floor_add_one (lam / 4)
      have hkr : (k_cut : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    have hcv_le : (c / 4) * (v : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hinv : 1 / ((k : ℝ) + 1) ≤ (4 / c) * (1 / (v : ℝ)) := by
      rw [show (4 / c) * (1 / (v : ℝ)) = 1 / ((c / 4) * (v : ℝ)) by
        field_simp [hc0.ne', hv_pos.ne']]
      exact one_div_le_one_div_of_le (by positivity) hcv_le
    dsimp only [g]
    have hk1_fac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hk1_fac,
      show (((v - k + 1 : ℕ) : ℝ) * lam ^ k) / (((k : ℝ) + 1) * (k.factorial : ℝ)) =
        (1 / ((k : ℝ) + 1)) * ((lam ^ k / (k.factorial : ℝ)) * ((v - k + 1 : ℕ) : ℝ)) by
          field_simp]
    calc (1 / ((k : ℝ) + 1)) * ((lam ^ k / (k.factorial : ℝ)) * ((v - k + 1 : ℕ) : ℝ))
        ≤ ((4 / c) * (1 / (v : ℝ))) *
            ((lam ^ k / (k.factorial : ℝ)) * ((v - k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (4 / c) * ((lam ^ k / (k.factorial : ℝ)) * (((v - k + 1 : ℕ) : ℝ) / (v : ℝ))) := by
          ring
  have hhi_sum : ∑ k ∈ Finset.Icc (k_cut + 1) v, g k ≤ (4 / c) * poissonWeightedSum lam v := by
    calc ∑ k ∈ Finset.Icc (k_cut + 1) v, g k
        ≤ ∑ k ∈ Finset.Icc (k_cut + 1) v,
            (4 / c) * ((lam ^ k / (k.factorial : ℝ)) * (((v - k + 1 : ℕ) : ℝ) / (v : ℝ))) :=
          Finset.sum_le_sum hhi_pt
      _ = (4 / c) * ∑ k ∈ Finset.Icc (k_cut + 1) v,
            (lam ^ k / (k.factorial : ℝ)) * (((v - k + 1 : ℕ) : ℝ) / (v : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 / c) * poissonWeightedSum lam v := by
          rw [poissonWeightedSum_def]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc (by omega) le_rfl) fun _ _ _ ↦ by positivity
  have hstep_g : ∀ k : ℕ, 1 ≤ k → k ≤ k_cut → g k ≤ (1 / 2 : ℝ) * g (k + 1) := by
    intro k _ hk_le
    have hvk3 : 3 ≤ v - k := by omega
    have hvk_sub : v - (k + 1) + 1 = v - k := by omega
    have hratio_vk : 3 * (((v - k + 1 : ℕ) : ℝ)) ≤ 4 * ((v - k : ℕ) : ℝ) := by
      exact_mod_cast (show 3 * (v - k + 1) ≤ 4 * (v - k) by omega)
    have hk2_le : (k : ℝ) + 2 ≤ (3 / 8 : ℝ) * lam := by
      have hk_r : (k : ℝ) ≤ lam / 4 :=
        (Nat.cast_le.mpr hk_le).trans (Nat.floor_le (by positivity))
      linarith
    dsimp only [g]
    have hk2_fac : ((k + 1 + 1).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    rw [hvk_sub, pow_succ, hk2_fac]
    rw [show (1 / 2 : ℝ) * (((v - k : ℕ) : ℝ) * (lam ^ k * lam) /
          (((k : ℝ) + 2) * ((k + 1).factorial : ℝ))) =
        ((v - k : ℕ) : ℝ) * lam * lam ^ k /
          (2 * ((k : ℝ) + 2) * ((k + 1).factorial : ℝ)) by
          rw [div_mul_div_comm]; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcore : ((v - k + 1 : ℕ) : ℝ) * (2 * ((k : ℝ) + 2)) ≤ ((v - k : ℕ) : ℝ) * lam := by
      nlinarith
    have hfac_nn : 0 ≤ lam ^ k * ((k + 1).factorial : ℝ) := by positivity
    calc ((v - k + 1 : ℕ) : ℝ) * lam ^ k * (2 * ((k : ℝ) + 2) * ((k + 1).factorial : ℝ))
        = (((v - k + 1 : ℕ) : ℝ) * (2 * ((k : ℝ) + 2))) *
            (lam ^ k * ((k + 1).factorial : ℝ)) := by ring
      _ ≤ (((v - k : ℕ) : ℝ) * lam) * (lam ^ k * ((k + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hcore hfac_nn
      _ = ((v - k : ℕ) : ℝ) * lam * lam ^ k * ((k + 1).factorial : ℝ) := by ring
  have hgeom_g : ∀ d : ℕ, d ≤ k_cut →
      g (k_cut + 1 - d) ≤ (1 / 2 : ℝ) ^ d * g (k_cut + 1) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hstep := hstep_g (k_cut + 1 - (m + 1)) (by omega) (by omega)
      have hadd : k_cut + 1 - (m + 1) + 1 = k_cut + 1 - m := by omega
      rw [hadd] at hstep
      calc g (k_cut + 1 - (m + 1))
          ≤ (1 / 2 : ℝ) * g (k_cut + 1 - m) := hstep
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * g (k_cut + 1)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) * g (k_cut + 1) := by rw [pow_succ']; ring
  have hlo_sum : ∑ k ∈ Finset.Icc 1 k_cut, g k ≤ (4 / c) * poissonWeightedSum lam v := by
    have h1 : ∑ k ∈ Finset.Icc 1 k_cut, g k ≤
        g (k_cut + 1) * ∑ k ∈ Finset.Icc 1 k_cut, (1 / 2 : ℝ) ^ (k_cut + 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_le⟩
      have hgd := hgeom_g (k_cut + 1 - k) (by omega)
      rw [show k_cut + 1 - (k_cut + 1 - k) = k by omega] at hgd
      linarith
    have hsum_half : ∑ k ∈ Finset.Icc 1 k_cut, (1 / 2 : ℝ) ^ (k_cut + 1 - k) ≤ 1 := by
      have hbij : ∑ k ∈ Finset.Icc 1 k_cut, (1 / 2 : ℝ) ^ (k_cut + 1 - k) =
          (1 / 2 : ℝ) * ∑ r ∈ Finset.range k_cut, (1 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k_cut - k)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun r hr ↦ ⟨k_cut - r,
            by simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega,
            by simp only [Finset.mem_range] at hr; omega⟩)
          (fun k hk ↦ by
            simp only [Finset.mem_Icc] at hk
            rw [show k_cut + 1 - k = (k_cut - k) + 1 by omega, pow_succ'])
      rw [hbij]
      linarith [geom_half_sum_le k_cut]
    have hgk1 : g (k_cut + 1) ≤ (4 / c) * poissonWeightedSum lam v := by
      refine (hhi_pt (k_cut + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hk_cut_lt_v⟩)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (poissonWeightedSum_ge_term hlam_pos.le (by omega) hk_cut_lt_v) (by positivity)
    have hgk1_nn : 0 ≤ g (k_cut + 1) := by dsimp only [g]; positivity
    calc ∑ k ∈ Finset.Icc 1 k_cut, g k
        ≤ g (k_cut + 1) * 1 :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_half hgk1_nn)
      _ = g (k_cut + 1) := mul_one _
      _ ≤ (4 / c) * poissonWeightedSum lam v := hgk1
  change ∑ k ∈ Finset.Icc 1 v, g k ≤ (8 / c) * poissonWeightedSum lam v
  rw [hsplit3]
  exact (add_le_add hlo_sum hhi_sum).trans_eq (by ring)

/-- **Section 4 Upper Bound**: uniformly for `HasPrimeDensity Q δ κ` with `0 < c ≤ δ ≤ 1`,
`c ≤ 1 / 10`, `2 ≤ κ`, and `y > y₀(c, κ)`,
`∑_{a ∈ P(2y) ∩ S_Q} L(a) / a ≪_{c,κ} poissonWeightedSum (poissonParam δ y) (thresholdIdx y)`. -/
theorem exists_sum_smoothSquarefree_divisorPropinquity_le {c κ : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {y : ℝ}, y₀ < y →
          ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
              (smoothSquarefreeFinset (2 * y)),
            divisorPropinquity a / (a : ℝ) ≤
            C * poissonWeightedSum (poissonParam δ y) (thresholdIdx y) := by
  obtain ⟨y₄, C₁, C₂, hy₄, hC₁, hC₂, hlem44⟩ := exists_restrictedPropinquitySum_le hc0 hκ
  obtain ⟨K_le, hKle_pos, hU_le⟩ := exists_upperSimplexIntegral_le_of_le
  obtain ⟨K_U, hKU_pos, hU_all⟩ := exists_upperSimplexIntegral_le
  let M : ℝ := max C₂ 24
  have hM_ge24 : 24 ≤ M := le_max_right _ _
  have hM_geC2 : C₂ ≤ M := le_max_left _ _
  let L₀ : ℝ := 1000 * M * κ / c
  let y₀ : ℝ := max y₄ (Real.exp (Real.exp L₀))
  let E_shift : ℝ := Real.exp (10 * M * κ / c)
  let C : ℝ := 1 + 4 * E_shift + C₁ * K_U * 10000 * E_shift + C₁ * K_le * E_shift * (8 / c)
  refine ⟨y₀, C, hy₄.trans_le (le_max_left _ _), by positivity, fun {Q δ} hQ hcδ {y} hy ↦ ?_⟩
  have hy_gt4 : y₄ < y := (le_max_left _ _).trans_lt hy
  have hy_gt_ee : Real.exp (Real.exp 1) < y := hy₄.trans hy_gt4
  have hy_gt_exp : Real.exp (Real.exp L₀) < y := (le_max_right _ _).trans_lt hy
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_gt_ee
  set L : ℝ := Real.log (Real.log y)
  set v : ℕ := thresholdIdx y
  set lam : ℝ := poissonParam δ y
  set lam₁ : ℝ := lam + M * κ
  have hL_gt : L₀ < L := by
    have h1 : Real.exp L₀ < Real.log y := by
      have := Real.log_lt_log (Real.exp_pos _) hy_gt_exp
      rwa [Real.log_exp] at this
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hcL : 1000 * M * κ < c * L := by
    linarith [(div_lt_iff₀ hc0).mp hL_gt]
  have hL0_ge : 480000 ≤ L₀ := by
    dsimp only [L₀]
    rw [le_div_iff₀ hc0]
    nlinarith
  have hL_pos : 0 < L := by linarith
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hv_lo : (v : ℝ) * Real.log 2 ≤ L := by
    rw [← le_div_iff₀ hlog2_pos]
    dsimp only [v]; rw [thresholdIdx_def]
    exact Nat.floor_le (div_nonneg hL_pos.le hlog2_pos.le)
  have hv_hi : L < ((v : ℝ) + 1) * Real.log 2 := by
    rw [← div_lt_iff₀ hlog2_pos]
    dsimp only [v]; rw [thresholdIdx_def]
    exact Nat.lt_floor_add_one (L / Real.log 2)
  have hv_ge_10000 : 10000 ≤ v := by
    have hv_ge_L : L < (v : ℝ) + 1 := by
      have : ((v : ℝ) + 1) * Real.log 2 ≤ ((v : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have : (10000 : ℝ) ≤ (v : ℝ) := by linarith
    exact_mod_cast this
  have hv1 : 1 ≤ v := by omega
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
  have hlam_eq : lam = 2 * δ * L := poissonParam_def δ y
  have hlam_lo : 2000 * M * κ < lam := by
    rw [hlam_eq]
    have h1 : c * L ≤ δ * L := mul_le_mul_of_nonneg_right hcδ hL_pos.le
    linarith
  have hlam_pos : 0 < lam := by
    linarith [mul_nonneg (show (0 : ℝ) ≤ M by linarith) (show (0 : ℝ) ≤ κ by linarith)]
  have hlam_ge_cv : c * (v : ℝ) ≤ lam := by
    rw [hlam_eq]
    have h1 : (v : ℝ) ≤ 2 * L := by
      have : (v : ℝ) * (1 / 2 : ℝ) ≤ (v : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_lo.le hv_pos.le
      linarith
    calc c * (v : ℝ) ≤ c * (2 * L) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = 2 * c * L := by ring
      _ ≤ 2 * δ * L := mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
  have hMk : M * κ ≤ L / 1000 := by
    have : c * L ≤ L := mul_le_of_le_one_left hL_pos.le (by linarith)
    linarith
  have hlam1_tight : lam₁ ≤ 1.388 * (v : ℝ) := by
    dsimp only [lam₁]; rw [hlam_eq]
    have hδ1 : δ ≤ 1 := hQ.2.2.1
    have h2δL : 2 * δ * L ≤ 2 * L :=
      mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
    have hL_v : L ≤ 0.6932 * (v : ℝ) := by
      have hv_r : (10000 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge_10000
      have h1 : ((v : ℝ) + 1) * Real.log 2 ≤ ((v : ℝ) + 1) * 0.6931471808 :=
        mul_le_mul_of_nonneg_left hlog2_hi.le (by positivity)
      linarith
    linarith
  have hlam_le_2v : lam ≤ 2 * (v : ℝ) := by
    have : 0 ≤ M * κ := by positivity
    linarith
  have hlam1_le_2v : lam₁ ≤ 2 * (v : ℝ) := by linarith
  have hlam1_pos : 0 < lam₁ := by positivity
  have hlam1_shift : ∀ {k : ℕ}, k ≤ 10 * v → lam₁ ^ k ≤ E_shift * lam ^ k := by
    intro k hk
    have h1 := poisson_shift_bound hlam_pos (by positivity : 0 ≤ M * κ) k
    have hexp_le : (k : ℝ) * (M * κ / lam) ≤ 10 * M * κ / c := by
      have hk_r : (k : ℝ) ≤ 10 * (v : ℝ) := by exact_mod_cast hk
      have hdiv_le : M * κ / lam ≤ M * κ / (c * (v : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlam_ge_cv
      calc (k : ℝ) * (M * κ / lam)
          ≤ (10 * (v : ℝ)) * (M * κ / (c * (v : ℝ))) :=
            mul_le_mul hk_r hdiv_le (by positivity) (by positivity)
        _ = 10 * M * κ / c := by field_simp [hv_pos.ne', hc0.ne']
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (by positivity))
  -- Partition the sum by `ω(a) = a.primeFactors.card` up to `N = max (10 * v) ⌊2 * y⌋₊`.
  let N : ℕ := max (10 * v) ⌊2 * y⌋₊
  have hN_card : ∀ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
      (smoothSquarefreeFinset (2 * y)), a.primeFactors.card ≤ N := by
    classical
    intro a ha
    have haP := mem_smoothSquarefreeFinset_iff.mp (Finset.mem_filter.mp ha).1
    have hsub : a.primeFactors ⊆ Finset.Icc 1 ⌊2 * y⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_floor (haP.2.2 p hp)⟩
    exact ((Finset.card_le_card hsub).trans_eq (by simp)).trans (le_max_right _ _)
  rw [sum_smoothSquarefree_restricted_eq_sum_restrictedPropinquitySum Q (2 * y) hN_card]
  have hsplit_range : ∑ k ∈ Finset.range (N + 1), restrictedPropinquitySum Q k (2 * y) =
      restrictedPropinquitySum Q 0 (2 * y) +
        (∑ k ∈ Finset.Icc 1 v, restrictedPropinquitySum Q k (2 * y)) +
        (∑ k ∈ Finset.Icc (v + 1) (10 * v), restrictedPropinquitySum Q k (2 * y)) +
        (∑ k ∈ Finset.Icc (10 * v + 1) N, restrictedPropinquitySum Q k (2 * y)) := by
    have h10v : 10 * v ≤ N := le_max_left _ _
    have hU : Finset.range (N + 1) =
        insert 0 (Finset.Icc 1 v ∪ Finset.Icc (v + 1) (10 * v) ∪ Finset.Icc (10 * v + 1) N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hd1 : Disjoint (Finset.Icc 1 v) (Finset.Icc (v + 1) (10 * v)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc 1 v ∪ Finset.Icc (v + 1) (10 * v))
        (Finset.Icc (10 * v + 1) N) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
    have h0not : 0 ∉ Finset.Icc 1 v ∪ Finset.Icc (v + 1) (10 * v) ∪ Finset.Icc (10 * v + 1) N := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hU, Finset.sum_insert h0not, Finset.sum_union hd2, Finset.sum_union hd1]
    ring
  rw [hsplit_range]
  -- Piece 0 (`k = 0`): `T_Q(0, 2y) = log 2 ≤ poissonWeightedSum lam v`.
  have hpiece0 : restrictedPropinquitySum Q 0 (2 * y) ≤ poissonWeightedSum lam v := by
    rw [restrictedPropinquitySum_zero]
    have h1 := poissonWeightedSum_ge_term hlam_pos.le (v := v) (k := 1) le_rfl hv1
    have hterm1 : (lam ^ 1 / ((1 : ℕ).factorial : ℝ)) * (((v - 1 + 1 : ℕ) : ℝ) / (v : ℝ)) =
        lam := by
      rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_add_cancel hv1,
        div_self hv_pos.ne', mul_one]
    rw [hterm1] at h1
    have hlam_ge1 : 1 ≤ lam := by nlinarith
    linarith
  -- Piece 1 (Range 1, `10 * v < k ≤ N`).
  have h2S_le : 2 * primeRecipSumIn Q (2 * y) ≤ lam₁ := by
    have hS := primeRecipSumIn_two_mul_le hQ hy_gt_ee
    dsimp only [lam₁]; rw [hlam_eq]; nlinarith
  have hpiece1 : ∑ k ∈ Finset.Icc (10 * v + 1) N, restrictedPropinquitySum Q k (2 * y) ≤
      4 * E_shift * poissonWeightedSum lam v :=
    sum_restrictedPropinquitySum_high_le hQ.1 hy_pos.le hv1 hlam_pos hlam1_pos
      (Real.exp_pos _).le h2S_le hlam1_le_2v (hlam1_shift (by omega))
  -- Piece 2 (Range 2, `v + 1 ≤ k ≤ 10 * v`).
  have hratio : lam₁ / ((v : ℝ) * Real.sqrt 2) ≤ 99 / 100 := by
    have hsqrt2 : (1.414 : ℝ) < Real.sqrt 2 := by
      have h1 : (1.414 : ℝ) ^ 2 < 2 := by norm_num
      calc (1.414 : ℝ) = Real.sqrt ((1.414 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) h1
    rw [div_le_iff₀ (by positivity)]
    have h1 : (99 / 100 : ℝ) * ((v : ℝ) * 1.414) ≤ (99 / 100 : ℝ) * ((v : ℝ) * Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt2.le hv_pos.le) (by norm_num)
    linarith
  have hlam_C2 : 2 * δ * L + C₂ * κ ≤ lam₁ := by
    dsimp only [lam₁]; rw [hlam_eq]
    have : C₂ * κ ≤ M * κ := mul_le_mul_of_nonneg_right hM_geC2 (by linarith)
    linarith
  have hlam_C2_nn : 0 ≤ 2 * δ * L + C₂ * κ := by
    have hδ_pos : 0 < δ := hQ.2.1
    positivity
  have hpiece2 : ∑ k ∈ Finset.Icc (v + 1) (10 * v), restrictedPropinquitySum Q k (2 * y) ≤
      C₁ * K_U * 10000 * E_shift * poissonWeightedSum lam v := by
    refine sum_restrictedPropinquitySum_mid_le hC₁ hKU_pos (Real.exp_pos _).le hv1
      hlam_pos hlam1_pos hratio (hlam1_shift (by omega)) fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hkv1, hk10v⟩
    have h44 := hlem44 hQ hcδ hy_gt4 (by omega : 1 ≤ k) hk10v
    have h45 := hU_all (by omega : 1 ≤ k) hk10v
    have hU_nn : 0 ≤ upperSimplexIntegral k (v : ℝ) := by
      rw [upperSimplexIntegral_def]
      exact setIntegral_nonneg (measurableSet_upperSimplexRegion k) fun ξ _ ↦
        upperIntegrand_nonneg k (v : ℝ) ξ
    have h1 := h44.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_C2_nn hlam_C2 k) hC₁.le) hU_nn)
    exact (h1.trans (mul_le_mul_of_nonneg_left h45 (by positivity))).trans_eq
      (by rw [mul_assoc (C₁ * K_U), div_mul_div_comm]; ring)
  -- Piece 3 (Range 3, `1 ≤ k ≤ v`).
  have hpiece3 : ∑ k ∈ Finset.Icc 1 v, restrictedPropinquitySum Q k (2 * y) ≤
      C₁ * K_le * E_shift * (8 / c) * poissonWeightedSum lam v := by
    have hpt3 : ∀ k ∈ Finset.Icc 1 v,
        restrictedPropinquitySum Q k (2 * y) ≤
          C₁ * K_le * E_shift *
            ((((v - k + 1 : ℕ) : ℝ) * lam ^ k) / ((k + 1).factorial : ℝ)) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkv⟩
      have h44 := hlem44 hQ hcδ hy_gt4 hk1 (by omega)
      have hU := hU_le hk1 hkv
      have hU_nn : 0 ≤ upperSimplexIntegral k (v : ℝ) := by
        rw [upperSimplexIntegral_def]
        exact setIntegral_nonneg (measurableSet_upperSimplexRegion k) fun ξ _ ↦
          upperIntegrand_nonneg k (v : ℝ) ξ
      have hs := hlam1_shift (k := k) (by omega)
      calc restrictedPropinquitySum Q k (2 * y)
          ≤ C₁ * lam₁ ^ k * upperSimplexIntegral k (v : ℝ) :=
            h44.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_C2_nn hlam_C2 k) hC₁.le) hU_nn)
        _ ≤ C₁ * (E_shift * lam ^ k) *
              (K_le * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs hC₁.le) hU hU_nn (by positivity)
        _ = C₁ * K_le * E_shift *
              ((((v - k + 1 : ℕ) : ℝ) * lam ^ k) / ((k + 1).factorial : ℝ)) := by ring
    have hlow := sum_poisson_low_le hc0 hv_ge_10000 hlam_ge_cv hlam_le_2v (by nlinarith)
    calc ∑ k ∈ Finset.Icc 1 v, restrictedPropinquitySum Q k (2 * y)
        ≤ ∑ k ∈ Finset.Icc 1 v,
            C₁ * K_le * E_shift *
              ((((v - k + 1 : ℕ) : ℝ) * lam ^ k) / ((k + 1).factorial : ℝ)) :=
          Finset.sum_le_sum hpt3
      _ = C₁ * K_le * E_shift *
            ∑ k ∈ Finset.Icc 1 v,
              (((v - k + 1 : ℕ) : ℝ) * lam ^ k) / ((k + 1).factorial : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C₁ * K_le * E_shift * ((8 / c) * poissonWeightedSum lam v) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = C₁ * K_le * E_shift * (8 / c) * poissonWeightedSum lam v := by ring
  -- Combine all four pieces.
  dsimp only [C]
  linarith

end Papers.arxiv_2603_19212
