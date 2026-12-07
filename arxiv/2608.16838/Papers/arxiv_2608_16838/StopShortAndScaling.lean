module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16838.Defs
public import Papers.arxiv_2608_16838.Estimators
public import Papers.arxiv_2608_16838.TallyMatrices
public import Papers.arxiv_2608_16838.SmallSampleUniqueness
public import Papers.arxiv_2608_16838.ConvexMinimal
public import Papers.arxiv_2608_16838.ExAnteFramework

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stop-Short DMI Estimators and Arbitrary Sample-Count Scaling

Section 4.1, Section 4.4, and Appendix E.2 of Aznag, Bowers, Cummings, Hartline, vonAllmen,
and Waggoner, "Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `threeInARowStopEstimator`, `threeInARowStopEstimator_eval_eq`,
  `exAnteExpectation_threeInARowStopEstimator`,
  `exAnteExpectedSamples_threeInARowStopEstimator_le`: Section 4.1 three-in-a-row stop-short
  DMI estimator achieving at most `4 - (1 / 4) ^ 3` samples in expectation.
* `stopShort4Estimator`, `stopShort5Estimator`, `stopShortMixed`: exact 4-sample and 5-sample
  stop-short DMI estimators and their randomized mixture.
* `stopShortLiteral_expectedSamples_diagUniformTwo`, `stopShortLiteral_not_exAnteBounded`,
  `stopShortProofSwapped_expectedSamples_diagUniformTwo`,
  `stopShortProofSwapped_not_exAnteBounded`, `stopShortMixed_repaired`,
  `stopShortRepaired_theorem`: counterexamples to the literal `(1/4, 3/4)` weights and
  proof-swapped `(3/4, 1/4)` weights in `Theorem 30` (`arxiv-main.tex:684-709`), sharp threshold
  `p ∈ [7/9, 1)`, and repaired variance-reduction theorem.
* `scaledEstimatorLiteral`, `scaledEstimatorLiteral_not_unbiased`, `scaledEstimator`,
  `randExAnteExpectation_scaledEstimator`, `randExAnteExpectedSamples_scaledEstimator`,
  `randExAnteVariance_scaledEstimator`: counterexample to the swapped probabilities in
  `Definition 43` (`arxiv-main.tex:845-847`), repaired `(α, k)`-scaled estimator, and exact
  variance formula.

## Formalization Notes

* `Theorem 30` (`arxiv-main.tex:684-709`): the literal weights
  `(1/4, 3/4)` yield `147/32 > 4` expected samples at `diagUniformTwo`, and the proof's
  swapped weights `(3/4, 1/4)` yield `129/32 > 4` because the 5-sample stop-short estimator
  uses `39/8` (`4.875`), not `4.75`, expected samples at `diagUniformTwo`. Mixing with
  probability `p ∈ [7/9, 1)` on the 4-sample stop-short estimator repairs the theorem.
* `Definition 43` (`arxiv-main.tex:845-847`): the probabilities `α` and `1 - α`
  are swapped relative to lines 849–851 and `Proposition 44` (`arxiv-main.tex:856-864`).
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators ENNReal Matrix NNReal
open MeasureTheory ProbabilityTheory

public section

/-! ### Prefix Tally Helpers and Binary Multinomial Summation -/

section TallyHelpers

/-- Increment one cell of a tally matrix upon observing one additional sample `p`. -/
def extendTally {k n m : ℕ} (q : TallyMatrix k n m) (p : Fin n × Fin m) :
    TallyMatrix (k + 1) n m where
  toFun i j := q.toFun i j + if (i, j) = p then 1 else 0
  sum_eq := by
    simp_rw [Finset.sum_add_distrib, q.sum_eq]
    congr 1
    rw [← Fintype.sum_prod_type' (f := fun i j ↦ if (i, j) = p then (1 : ℕ) else 0)]
    simp

@[simp, grind =]
lemma extendTally_toFun {k n m : ℕ} (q : TallyMatrix k n m) (p : Fin n × Fin m)
    (i : Fin n) (j : Fin m) :
    (extendTally q p).toFun i j = q.toFun i j + if (i, j) = p then 1 else 0 :=
  (rfl)

lemma seqToTally_snoc {k n m : ℕ} (seq : Fin (k + 1) → Fin n × Fin m) :
    seqToTally seq = extendTally (seqToTally (Fin.init seq)) (seq (Fin.last k)) := by
  ext i j
  simp only [seqToTally_toFun, extendTally_toFun, Finset.card_filter, Fin.sum_univ_castSucc,
    Fin.init_def]
  congr 1
  simp [eq_comm]

/-- Integer numerator of `convexMinimalDMITally` on `2 × 2` tally counts `(a, b, c, d)`. -/
def dmiNum4 (a b c d : ℤ) : ℤ :=
  a * d * ((a - 1) * (d - 1) - b * c) + b * c * ((b - 1) * (c - 1) - a * d)

lemma dmiNum4_def (a b c d : ℤ) :
    dmiNum4 a b c d =
      a * d * ((a - 1) * (d - 1) - b * c) + b * c * ((b - 1) * (c - 1) - a * d) :=
  (rfl)

/-- Integer numerator of `convexMinimalDMITally k q` for `q : TallyMatrix k 2 2`. -/
def convexMinimalDMINum {k : ℕ} (q : TallyMatrix k 2 2) : ℤ :=
  dmiNum4 (q.toFun 0 0) (q.toFun 0 1) (q.toFun 1 0) (q.toFun 1 1)

lemma convexMinimalDMI_tally_eq_num {k : ℕ} (q : TallyMatrix k 2 2) :
    convexMinimalDMITally k q =
      (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) * (convexMinimalDMINum q : ℝ) := by
  rw [convexMinimalDMI_tally_def, convexMinimalDMINum, dmiNum4_def]
  push_cast
  ring

/-- Decidable check whether all 4 single-sample extensions of `(a, b, c, d)` share the same
`dmiNum4` value. -/
def canStopShortTuple (a b c d : ℕ) : Bool :=
  let v0 := dmiNum4 (a + 1) b c d
  decide (dmiNum4 a (b + 1) c d = v0 ∧
    dmiNum4 a b (c + 1) d = v0 ∧ dmiNum4 a b c (d + 1) = v0)

/-- Decidable check whether all 4 extensions of `q : TallyMatrix k 2 2` have the same
`convexMinimalDMINum` value. -/
def canStopShort {k : ℕ} (q : TallyMatrix k 2 2) : Bool :=
  canStopShortTuple (q.toFun 0 0) (q.toFun 0 1) (q.toFun 1 0) (q.toFun 1 1)

lemma canStopShort_eq_true_iff {k : ℕ} (q : TallyMatrix k 2 2) :
    canStopShort q = true ↔
      ∀ p : Fin 2 × Fin 2,
        convexMinimalDMINum (extendTally q p) = convexMinimalDMINum (extendTally q (0, 0)) := by
  simp only [canStopShort, canStopShortTuple, decide_eq_true_eq, convexMinimalDMINum,
    extendTally_toFun]
  constructor
  · rintro ⟨h01, h10, h11⟩ ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h (0, 1)
    · simpa using h (1, 0)
    · simpa using h (1, 1)

lemma convexMinimalDMI_tally_extend_eq_of_canStopShort {k : ℕ} {q : TallyMatrix k 2 2}
    (hq : canStopShort q = true) (p : Fin 2 × Fin 2) :
    convexMinimalDMITally (k + 1) (extendTally q p) =
      convexMinimalDMITally (k + 1) (extendTally q (0, 0)) := by
  rw [convexMinimalDMI_tally_eq_num, convexMinimalDMI_tally_eq_num,
    (canStopShort_eq_true_iff q).mp hq p]

/-- Explicit triangular sum over all `2 × 2` tally tuples `(a, b, c, d)` summing to `k`. -/
def tallyTwoSum (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1),
    ∑ b ∈ Finset.range (k + 1 - a),
      ∑ c ∈ Finset.range (k + 1 - a - b),
        f a b c (k - a - b - c)

private lemma sum_range_sub_eq_sum_triple (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ Finset.range (k + 1),
      ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b),
          g a b c (k - a - b - c)) =
      ∑ x ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun x ↦ x.1.1 + x.1.2 + x.2 ≤ k),
        g x.1.1 x.1.2 x.2 (k - x.1.1 - x.1.2 - x.2) := by
  classical
  symm
  let S : Finset ((ℕ × ℕ) × ℕ) :=
    ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
      (fun x ↦ x.1.1 + x.1.2 + x.2 ≤ k)
  have h1 :
      (∑ x ∈ S, g x.1.1 x.1.2 x.2 (k - x.1.1 - x.1.2 - x.2)) =
        ∑ a ∈ Finset.range (k + 1),
          ∑ x ∈ S.filter (fun x ↦ x.1.1 = a),
            g x.1.1 x.1.2 x.2 (k - x.1.1 - x.1.2 - x.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : (ℕ × ℕ) × ℕ ↦ x.1.1)]
    intro x hx
    exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1
  rw [h1]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have h2 :
      (∑ x ∈ S.filter (fun x ↦ x.1.1 = a), g x.1.1 x.1.2 x.2 (k - x.1.1 - x.1.2 - x.2)) =
        ∑ b ∈ Finset.range (k + 1 - a),
          ∑ x ∈ (S.filter (fun x ↦ x.1.1 = a)).filter (fun x ↦ x.1.2 = b),
            g x.1.1 x.1.2 x.2 (k - x.1.1 - x.1.2 - x.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : (ℕ × ℕ) × ℕ ↦ x.1.2)]
    intro x hx
    have hxS := (Finset.mem_filter.mp hx).1
    have hxa : x.1.1 = a := (Finset.mem_filter.mp hx).2
    have hsum := (Finset.mem_filter.mp hxS).2
    rw [Finset.mem_range]
    omega
  rw [h2]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_lt : b < k + 1 - a := Finset.mem_range.mp hb
  rw [Nat.lt_sub_iff_add_lt] at hb_lt
  have hab : a + b ≤ k := by omega
  clear hb_lt
  refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ ?_
  · intro x hx
    have hx1 := (Finset.mem_filter.mp hx).1
    have hxS := (Finset.mem_filter.mp hx1).1
    have hxa : x.1.1 = a := (Finset.mem_filter.mp hx1).2
    have hxb : x.1.2 = b := (Finset.mem_filter.mp hx).2
    have hsum := (Finset.mem_filter.mp hxS).2
    rw [Finset.mem_range]
    omega
  · intro x₁ hx₁ x₂ hx₂ h2eq
    have hx1a : x₁.1.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
    have hx2a : x₂.1.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
    have hx1b : x₁.1.2 = b := (Finset.mem_filter.mp hx₁).2
    have hx2b : x₂.1.2 = b := (Finset.mem_filter.mp hx₂).2
    ext <;> simp_all
  · intro c hc
    have hc_lt : c < k + 1 - a - b := Finset.mem_range.mp hc
    rw [Nat.lt_sub_iff_add_lt, Nat.lt_sub_iff_add_lt] at hc_lt
    have habc : a + b + c ≤ k := Nat.lt_succ_iff.mp (by omega)
    refine ⟨((a, b), c), ?_, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc, and_true]
    exact ⟨Nat.lt_succ_of_le ha_le, Nat.lt_succ_of_le (by omega),
      Nat.lt_succ_of_le (by omega), habc⟩
  · intro x hx
    have hxa : x.1.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hxb : x.1.2 = b := (Finset.mem_filter.mp hx).2
    rw [hxa, hxb]

theorem tallyExpectation_eq_tallyTwoSum {k : ℕ} (F : PMF (Fin 2 × Fin 2))
    (h : TallyMatrix k 2 2 → ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ q : TallyMatrix k 2 2,
      h q = f (q.toFun 0 0) (q.toFun 0 1) (q.toFun 1 0) (q.toFun 1 1)) :
    tallyExpectation F h =
      tallyTwoSum k fun a b c d ↦
        ((k.factorial : ℝ) /
          ((a.factorial * b.factorial * c.factorial * d.factorial : ℕ) : ℝ)) *
          ((jointMatrix F 0 0) ^ a * (jointMatrix F 0 1) ^ b *
           (jointMatrix F 1 0) ^ c * (jointMatrix F 1 1) ^ d) * f a b c d := by
  let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d ↦
    ((k.factorial : ℝ) /
      ((a.factorial * b.factorial * c.factorial * d.factorial : ℕ) : ℝ)) *
      ((jointMatrix F 0 0) ^ a * (jointMatrix F 0 1) ^ b *
       (jointMatrix F 1 0) ^ c * (jointMatrix F 1 1) ^ d) * f a b c d
  change tallyExpectation F h = tallyTwoSum k g
  rw [tallyExpectation_def, tallyTwoSum, sum_range_sub_eq_sum_triple k g]
  refine Finset.sum_bij
    (fun (q : TallyMatrix k 2 2) _ ↦ ((q.toFun 0 0, q.toFun 0 1), q.toFun 1 0))
    ?_ ?_ ?_ ?_
  · intro q _
    have hsum : q.toFun 0 0 + q.toFun 0 1 + q.toFun 1 0 + q.toFun 1 1 = k := by
      simpa [Fin.sum_univ_two, add_assoc] using q.sum_eq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · intro q₁ _ q₂ _ heq
    have h00 : q₁.toFun 0 0 = q₂.toFun 0 0 := congrArg (fun x ↦ x.1.1) heq
    have h01 : q₁.toFun 0 1 = q₂.toFun 0 1 := congrArg (fun x ↦ x.1.2) heq
    have h10 : q₁.toFun 1 0 = q₂.toFun 1 0 := congrArg (fun x ↦ x.2) heq
    have hs₁ : q₁.toFun 0 0 + q₁.toFun 0 1 + q₁.toFun 1 0 + q₁.toFun 1 1 = k := by
      simpa [Fin.sum_univ_two, add_assoc] using q₁.sum_eq
    have hs₂ : q₂.toFun 0 0 + q₂.toFun 0 1 + q₂.toFun 1 0 + q₂.toFun 1 1 = k := by
      simpa [Fin.sum_univ_two, add_assoc] using q₂.sum_eq
    have h11 : q₁.toFun 1 1 = q₂.toFun 1 1 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro ⟨⟨a, b⟩, c⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    have hle : a + b + c ≤ k := hx.2
    refine ⟨⟨![![a, b], ![c, k - a - b - c]], by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega⟩, Finset.mem_univ _, rfl⟩
  · intro q _
    have hs : q.toFun 0 0 + q.toFun 0 1 + q.toFun 1 0 + q.toFun 1 1 = k := by
      simpa [Fin.sum_univ_two, add_assoc] using q.sum_eq
    have h11 : k - q.toFun 0 0 - q.toFun 0 1 - q.toFun 1 0 = q.toFun 1 1 := by omega
    dsimp only [g]
    rw [h11, hf q, multinomialProb_def]
    simp only [Fin.prod_univ_two, Nat.cast_mul]
    ring

end TallyHelpers

/-! ### Section 4.1 Example: Three-in-a-Row Stop-Short Estimator -/

section ThreeInARowExample

/-- Three-in-a-row stop-short estimator (`arxiv-main.tex:673-677`): stops at `3` with output `0`
if the first three sample pairs are identical, and otherwise draws a fourth sample and evaluates
`convexMinimalDMI 4`. -/
def threeInARowStopEstimator : ExAnteEstimator 2 2 where
  stoppingTime := fun ω ↦ if ω 0 = ω 1 ∧ ω 1 = ω 2 then 3 else 4
  causal := by
    rw [isCausalStopping_iff]
    intro t ω ω' h
    by_cases ht3 : t = 3
    · subst ht3
      have h0 : ω 0 = ω' 0 := h ⟨0, by decide⟩
      have h1 : ω 1 = ω' 1 := h ⟨1, by decide⟩
      have h2 : ω 2 = ω' 2 := h ⟨2, by decide⟩
      simp [h0, h1, h2]
    · by_cases ht4 : t = 4
      · subst ht4
        have h0 : ω 0 = ω' 0 := h ⟨0, by decide⟩
        have h1 : ω 1 = ω' 1 := h ⟨1, by decide⟩
        have h2 : ω 2 = ω' 2 := h ⟨2, by decide⟩
        simp [h0, h1, h2]
      · have hl : (if ω 0 = ω 1 ∧ ω 1 = ω 2 then 3 else 4) ≠ t := by
          split_ifs <;> omega
        have hr : (if ω' 0 = ω' 1 ∧ ω' 1 = ω' 2 then 3 else 4) ≠ t := by
          split_ifs <;> omega
        simp [hl, hr]
  payoff := fun t seq ↦ if h : t = 4 then convexMinimalDMI 4 (seq ∘ Fin.cast h.symm) else 0

@[simp]
lemma threeInARowStopEstimator_stoppingTime (ω : ℕ → Fin 2 × Fin 2) :
    threeInARowStopEstimator.stoppingTime ω = if ω 0 = ω 1 ∧ ω 1 = ω 2 then 3 else 4 :=
  (rfl)

private lemma convexMinimalDMI_four_eq_zero_of_three_le {seq : Fin 4 → Fin 2 × Fin 2}
    {p : Fin 2 × Fin 2} (h : 3 ≤ (seqToTally seq).toFun p.1 p.2) :
    convexMinimalDMI 4 seq = 0 := by
  rw [convexMinimalDMI_apply, convexMinimalDMI_tally_four]
  set a := (seqToTally seq).toFun 0 0
  set b := (seqToTally seq).toFun 0 1
  set c := (seqToTally seq).toFun 1 0
  set d := (seqToTally seq).toFun 1 1
  have hor : 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c ∨ 3 ≤ d := by
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hne : ∀ x y z w : ℕ, x ≤ 2 → y ≤ 2 → z ≤ 2 → w ≤ 2 → (a, b, c, d) ≠ (x, y, z, w) := by
    intro x y z w hx hy hz hw heq
    rcases Prod.mk.inj heq with ⟨rfl, hbcd⟩
    rcases Prod.mk.inj hbcd with ⟨rfl, hcd⟩
    rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
    omega
  rw [ite_eq_right_iff.mpr (fun hA ↦ by
      rcases hA with hA | hA
      · exact absurd hA (hne 2 0 0 2 (by decide) (by decide) (by decide) (by decide))
      · exact absurd hA (hne 0 2 2 0 (by decide) (by decide) (by decide) (by decide))),
    ite_eq_right_iff.mpr (fun hB ↦
      absurd hB (hne 1 1 1 1 (by decide) (by decide) (by decide) (by decide)))]

theorem threeInARowStopEstimator_eval_eq (ω : ℕ → Fin 2 × Fin 2) :
    threeInARowStopEstimator.eval ω = convexMinimalDMI 4 (fun i : Fin 4 ↦ ω i.1) := by
  rw [ExAnteEstimator.eval_apply]
  dsimp only [threeInARowStopEstimator]
  by_cases h3 : ω 0 = ω 1 ∧ ω 1 = ω 2
  · have h34 : ¬ (3 = 4) := by decide
    simp only [h3, and_self, ↓reduceIte, h34, ↓reduceDIte]
    symm
    refine convexMinimalDMI_four_eq_zero_of_three_le (p := ω 0) ?_
    rw [seqToTally_toFun]
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆
        Finset.univ.filter (fun r : Fin 4 ↦ ω r.1 = ω 0) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hr with rfl | rfl | rfl
      · rfl
      · exact h3.1.symm
      · exact (h3.1.trans h3.2).symm
    have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    exact hcard ▸ Finset.card_le_card hsub
  · simp only [h3, ↓reduceIte, ↓reduceDIte]
    rfl

theorem exAnteExpectation_threeInARowStopEstimator (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectation threeInARowStopEstimator F = dmiNormalized F := by
  rw [exAnteExpectation_def]
  simp_rw [threeInARowStopEstimator_eval_eq]
  rw [integral_prefix_iidStreamMeasure]
  exact ((isUnbiasedEstimator_iff _ _).mp
    (isUnbiasedEstimator_convexMinimalDMI (le_refl 4)) F).symm

theorem exAnteExpectedSamples_threeInARowStopEstimator_le (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectedSamples threeInARowStopEstimator F ≤ 4 - (1 / 4 : ℝ) ^ 3 := by
  rw [exAnteExpectedSamples_def]
  let g3 : (Fin 3 → Fin 2 × Fin 2) → ℝ :=
    fun seq ↦ (4 : ℝ) - if seq 0 = seq 1 ∧ seq 1 = seq 2 then 1 else 0
  have hfn :
      (fun ω : ℕ → Fin 2 × Fin 2 ↦ (threeInARowStopEstimator.stoppingTime ω : ℝ)) =
        fun ω ↦ g3 (fun i : Fin 3 ↦ ω i.1) := by
    ext ω
    rw [threeInARowStopEstimator_stoppingTime]
    simp only [g3, Fin.val_zero, Fin.val_one, Fin.val_two]
    split_ifs <;> norm_num
  rw [hfn, integral_prefix_iidStreamMeasure 3 F g3, sampleExpectation_sub, sampleExpectation_const]
  have hprob :
      sampleExpectation 3 F
          (fun seq : Fin 3 → Fin 2 × Fin 2 ↦ if seq 0 = seq 1 ∧ seq 1 = seq 2 then (1 : ℝ) else 0) =
        ∑ p : Fin 2 × Fin 2, (jointMatrix F p.1 p.2) ^ 3 := by
    rw [sampleExpectation_def]
    let e : (Fin 3 → Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
      { toFun := fun seq ↦ (seq 0, seq 1, seq 2)
        invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
        left_inv := fun seq ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b, c⟩ ↦ rfl }
    have he_apply (seq : Fin 3 → Fin 2 × Fin 2) : e seq = (seq 0, seq 1, seq 2) := rfl
    have hsum :
        (∑ seq : Fin 3 → Fin 2 × Fin 2,
          (∏ r : Fin 3, jointMatrix F (seq r).1 (seq r).2) *
            (if seq 0 = seq 1 ∧ seq 1 = seq 2 then (1 : ℝ) else 0)) =
        ∑ p : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, ∑ c : Fin 2 × Fin 2,
          (jointMatrix F p.1 p.2 * jointMatrix F b.1 b.2 * jointMatrix F c.1 c.2) *
            (if p = b ∧ b = c then (1 : ℝ) else 0) := by
      rw [Fintype.sum_equiv e _
        (fun t : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
          (jointMatrix F t.1.1 t.1.2 * jointMatrix F t.2.1.1 t.2.1.2 *
            jointMatrix F t.2.2.1 t.2.2.2) *
            (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (1 : ℝ) else 0))
        fun seq ↦ by rw [he_apply, Fin.prod_univ_three, mul_assoc]]
      rw [Fintype.sum_prod_type]
      dsimp only
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fintype.sum_prod_type]
    rw [hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinner :
        (∑ b : Fin 2 × Fin 2, ∑ c : Fin 2 × Fin 2,
          (jointMatrix F p.1 p.2 * jointMatrix F b.1 b.2 * jointMatrix F c.1 c.2) *
            (if p = b ∧ b = c then (1 : ℝ) else 0)) =
        ∑ b : Fin 2 × Fin 2, if p = b then (jointMatrix F p.1 p.2) ^ 3 else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hpb : p = b
      · subst hpb
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, mul_one]; ring
        · intro c _ hcp
          simp [hcp.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hpb]
    rw [hinner]
    simp
  rw [hprob]
  have hsum1 : ∑ p : Fin 2 × Fin 2, jointMatrix F p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact sum_jointMatrix F
  have hex : ∃ p₀ : Fin 2 × Fin 2, (1 / 4 : ℝ) ≤ jointMatrix F p₀.1 p₀.2 := by
    by_contra hlt
    push Not at hlt
    have hlt_sum : ∑ p : Fin 2 × Fin 2, jointMatrix F p.1 p.2 <
        ∑ _p : Fin 2 × Fin 2, (1 / 4 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ hlt p
    have hcard : (∑ _p : Fin 2 × Fin 2, (1 / 4 : ℝ)) = 1 := by norm_num
    linarith
  rcases hex with ⟨p₀, hp₀⟩
  have hpow : (1 / 4 : ℝ) ^ 3 ≤ (jointMatrix F p₀.1 p₀.2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hp₀ 3
  have hle_sum : (jointMatrix F p₀.1 p₀.2) ^ 3 ≤
      ∑ p : Fin 2 × Fin 2, (jointMatrix F p.1 p.2) ^ 3 :=
    Finset.single_le_sum (fun p _ ↦ pow_nonneg (jointMatrix_nonneg F p.1 p.2) 3)
      (Finset.mem_univ p₀)
  linarith

end ThreeInARowExample

/-! ### Section 4.1 Exact 4-Sample and 5-Sample Stop-Short Estimators -/

section StopShortFourAndFive

private lemma tallyTwoSum_three (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    tallyTwoSum 3 g =
      (g 0 0 0 3 + g 0 0 1 2 + g 0 0 2 1 + g 0 0 3 0 +
       g 0 1 0 2 + g 0 1 1 1 + g 0 1 2 0 + g 0 2 0 1 + g 0 2 1 0 + g 0 3 0 0) +
      (g 1 0 0 2 + g 1 0 1 1 + g 1 0 2 0 + g 1 1 0 1 + g 1 1 1 0 + g 1 2 0 0) +
      (g 2 0 0 1 + g 2 0 1 0 + g 2 1 0 0 + g 3 0 0 0) := by
  simp only [tallyTwoSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

private lemma tallyTwoSum_four (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    tallyTwoSum 4 g =
      (g 0 0 0 4 + g 0 0 1 3 + g 0 0 2 2 + g 0 0 3 1 + g 0 0 4 0 +
       g 0 1 0 3 + g 0 1 1 2 + g 0 1 2 1 + g 0 1 3 0 +
       g 0 2 0 2 + g 0 2 1 1 + g 0 2 2 0 + g 0 3 0 1 + g 0 3 1 0 + g 0 4 0 0) +
      (g 1 0 0 3 + g 1 0 1 2 + g 1 0 2 1 + g 1 0 3 0 +
       g 1 1 0 2 + g 1 1 1 1 + g 1 1 2 0 + g 1 2 0 1 + g 1 2 1 0 + g 1 3 0 0) +
      (g 2 0 0 2 + g 2 0 1 1 + g 2 0 2 0 + g 2 1 0 1 + g 2 1 1 0 + g 2 2 0 0) +
      (g 3 0 0 1 + g 3 0 1 0 + g 3 1 0 0 + g 4 0 0 0) := by
  simp only [tallyTwoSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- General `(k + 1)`-sample stop-short estimator (`3 ≤ k`): stops at `k` whenever all 4
single-sample extensions of the `k`-sample prefix tally agree on `convexMinimalDMITally (k + 1)`,
and otherwise draws sample `k + 1` and evaluates `convexMinimalDMI (k + 1)`. -/
def makeStopShortEstimator (k : ℕ) (hk : 3 ≤ k) : ExAnteEstimator 2 2 where
  stoppingTime := fun ω ↦
    if canStopShort (seqToTally (fun i : Fin k ↦ ω i.1)) then k else k + 1
  causal := by
    rw [isCausalStopping_iff]
    intro t ω ω' h
    by_cases htk : t = k
    · rcases htk with rfl
      have hseq : (fun i : Fin t ↦ ω i.1) = (fun i : Fin t ↦ ω' i.1) :=
        funext fun i ↦ h i
      simp [hseq]
    · by_cases htk1 : t = k + 1
      · rcases htk1 with rfl
        have hseq : (fun i : Fin k ↦ ω i.1) = (fun i : Fin k ↦ ω' i.1) :=
          funext fun i ↦ h ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        simp [hseq]
      · have hl :
            (if canStopShort (seqToTally (fun i : Fin k ↦ ω i.1)) then k else k + 1) ≠ t := by
          split_ifs <;> omega
        have hr :
            (if canStopShort (seqToTally (fun i : Fin k ↦ ω' i.1)) then k else k + 1) ≠ t := by
          split_ifs <;> omega
        simp [hl, hr]
  payoff := fun t seq ↦
    if h : t = k then
      convexMinimalDMITally (k + 1)
        (extendTally (seqToTally (seq ∘ Fin.cast h.symm)) (0, 0))
    else if h1 : t = k + 1 then
      convexMinimalDMI (k + 1) (seq ∘ Fin.cast h1.symm)
    else 0

@[simp]
lemma makeStopShortEstimator_stoppingTime (k : ℕ) (hk : 3 ≤ k) (ω : ℕ → Fin 2 × Fin 2) :
    (makeStopShortEstimator k hk).stoppingTime ω =
      if canStopShort (seqToTally (fun i : Fin k ↦ ω i.1)) then k else k + 1 :=
  (rfl)

lemma makeStopShortEstimator_stoppingTime_le (k : ℕ) (hk : 3 ≤ k) (ω : ℕ → Fin 2 × Fin 2) :
    (makeStopShortEstimator k hk).stoppingTime ω ≤ k + 1 := by
  rw [makeStopShortEstimator_stoppingTime]
  split_ifs <;> omega

theorem makeStopShortEstimator_eval_eq (k : ℕ) (hk : 3 ≤ k) (ω : ℕ → Fin 2 × Fin 2) :
    (makeStopShortEstimator k hk).eval ω =
      convexMinimalDMI (k + 1) (fun i : Fin (k + 1) ↦ ω i.1) := by
  let seq₀ : Fin k → Fin 2 × Fin 2 := fun i ↦ ω i.1
  let seq₁ : Fin (k + 1) → Fin 2 × Fin 2 := fun i ↦ ω i.1
  have hinit : Fin.init seq₁ = seq₀ := by
    funext i
    rfl
  have hsnoc : seqToTally seq₁ = extendTally (seqToTally seq₀) (ω k) := by
    have hs := seqToTally_snoc seq₁
    rwa [hinit] at hs
  rw [ExAnteEstimator.eval_apply]
  dsimp only [makeStopShortEstimator]
  by_cases hstop : canStopShort (seqToTally seq₀) = true
  · simp only [seq₀, hstop, ↓reduceIte, ↓reduceDIte]
    change convexMinimalDMITally (k + 1) (extendTally (seqToTally seq₀) (0, 0)) =
      convexMinimalDMI (k + 1) seq₁
    rw [← convexMinimalDMI_tally_extend_eq_of_canStopShort hstop (ω k), ← hsnoc]
    exact (convexMinimalDMI_apply (k + 1) seq₁).symm
  · have hfalse : canStopShort (seqToTally seq₀) = false := Bool.eq_false_iff.mpr hstop
    have hk1_ne : ¬ (k + 1 = k) := by omega
    simp only [seq₀, hfalse, Bool.false_eq_true, ↓reduceIte, hk1_ne, ↓reduceDIte]
    rfl

theorem exAnteExpectation_makeStopShortEstimator (k : ℕ) (hk : 3 ≤ k)
    (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectation (makeStopShortEstimator k hk) F = dmiNormalized F := by
  rw [exAnteExpectation_def]
  simp_rw [makeStopShortEstimator_eval_eq k hk]
  rw [integral_prefix_iidStreamMeasure]
  exact ((isUnbiasedEstimator_iff _ _).mp
    (isUnbiasedEstimator_convexMinimalDMI (by omega : 4 ≤ k + 1)) F).symm

theorem exAnteVariance_makeStopShortEstimator (k : ℕ) (hk : 3 ≤ k)
    (F : PMF (Fin 2 × Fin 2)) :
    exAnteVariance (makeStopShortEstimator k hk) F =
      sampleVariance F (convexMinimalDMI (k + 1)) := by
  rw [exAnteVariance_def, exAnteExpectation_makeStopShortEstimator k hk]
  simp_rw [makeStopShortEstimator_eval_eq k hk]
  rw [integral_prefix_iidStreamMeasure (k + 1) F
      (fun seq ↦ (convexMinimalDMI (k + 1) seq - dmiNormalized F) ^ 2),
    sampleVariance_def,
    ((isUnbiasedEstimator_iff _ _).mp
      (isUnbiasedEstimator_convexMinimalDMI (by omega : 4 ≤ k + 1)) F).symm]

private lemma exAnteExpectedSamples_makeStopShortEstimator_eq_tallyTwoSum
    (k : ℕ) (hk : 3 ≤ k) (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectedSamples (makeStopShortEstimator k hk) F =
      (k : ℝ) + tallyTwoSum k fun a b c d ↦
        ((k.factorial : ℝ) /
          ((a.factorial * b.factorial * c.factorial * d.factorial : ℕ) : ℝ)) *
          ((jointMatrix F 0 0) ^ a * (jointMatrix F 0 1) ^ b *
           (jointMatrix F 1 0) ^ c * (jointMatrix F 1 1) ^ d) *
          (if canStopShortTuple a b c d then (0 : ℝ) else 1) := by
  rw [exAnteExpectedSamples_def]
  let g : (Fin k → Fin 2 × Fin 2) → ℝ :=
    fun seq ↦ (k : ℝ) + if canStopShort (seqToTally seq) then 0 else 1
  have hfn :
      (fun ω : ℕ → Fin 2 × Fin 2 ↦ ((makeStopShortEstimator k hk).stoppingTime ω : ℝ)) =
        fun ω ↦ g (fun i : Fin k ↦ ω i.1) := by
    ext ω
    rw [makeStopShortEstimator_stoppingTime]
    dsimp only [g]
    split_ifs <;> simp [Nat.cast_add]
  rw [hfn, integral_prefix_iidStreamMeasure k F g, sampleExpectation_add, sampleExpectation_const]
  congr 1
  let h : TallyMatrix k 2 2 → ℝ := fun q ↦ if canStopShort q then 0 else 1
  have hcomp :
      (fun seq : Fin k → Fin 2 × Fin 2 ↦
        if canStopShort (seqToTally seq) then (0 : ℝ) else 1) = h ∘ seqToTally := rfl
  rw [hcomp, sampleExpectation_comp_seqToTally]
  exact tallyExpectation_eq_tallyTwoSum F h
    (fun a b c d ↦ if canStopShortTuple a b c d then (0 : ℝ) else 1) (fun _ ↦ rfl)

/-- Exact 4-sample stop-short DMI estimator: stops at `3`
whenever the 3-sample prefix tally determines `convexMinimalDMITally 4` across all 4 extensions,
and otherwise draws a fourth sample. -/
def stopShort4Estimator : ExAnteEstimator 2 2 :=
  makeStopShortEstimator 3 (by decide)

/-- Exact 5-sample stop-short DMI estimator: stops at `4`
whenever the 4-sample prefix tally determines `convexMinimalDMITally 5` across all 4 extensions,
and otherwise draws a fifth sample. -/
def stopShort5Estimator : ExAnteEstimator 2 2 :=
  makeStopShortEstimator 4 (by decide)

private lemma canStopShort_three_iff_not_mem (q : TallyMatrix 3 2 2) :
    canStopShort q = true ↔
      (q.toFun 0 0, q.toFun 0 1, q.toFun 1 0, q.toFun 1 1) ∉
        ({(2, 0, 0, 1), (1, 0, 0, 2), (0, 2, 1, 0), (0, 1, 2, 0),
          (0, 1, 1, 1), (1, 0, 1, 1), (1, 1, 0, 1), (1, 1, 1, 0)} :
          Finset (ℕ × ℕ × ℕ × ℕ)) := by
  have hdec :
      ∀ a ∈ Finset.range 4, ∀ b ∈ Finset.range 4, ∀ c ∈ Finset.range 4, ∀ d ∈ Finset.range 4,
        a + b + c + d = 3 →
        (canStopShortTuple a b c d = true ↔
          (a, b, c, d) ∉
            ({(2, 0, 0, 1), (1, 0, 0, 2), (0, 2, 1, 0), (0, 1, 2, 0),
              (0, 1, 1, 1), (1, 0, 1, 1), (1, 1, 0, 1), (1, 1, 1, 0)} :
              Finset (ℕ × ℕ × ℕ × ℕ))) := by
    decide
  have hsum : q.toFun 0 0 + q.toFun 0 1 + q.toFun 1 0 + q.toFun 1 1 = 3 := by
    simpa [Fin.sum_univ_two, add_assoc] using q.sum_eq
  exact hdec (q.toFun 0 0) (Finset.mem_range.mpr (by omega))
    (q.toFun 0 1) (Finset.mem_range.mpr (by omega))
    (q.toFun 1 0) (Finset.mem_range.mpr (by omega))
    (q.toFun 1 1) (Finset.mem_range.mpr (by omega)) hsum

theorem stopShort4Estimator_stoppingTime_iff_const_ext (ω : ℕ → Fin 2 × Fin 2) :
    stopShort4Estimator.stoppingTime ω = 3 ↔
      ∀ p₁ p₂ : Fin 2 × Fin 2,
        convexMinimalDMITally 4 (extendTally (seqToTally (fun i : Fin 3 ↦ ω i.1)) p₁) =
          convexMinimalDMITally 4 (extendTally (seqToTally (fun i : Fin 3 ↦ ω i.1)) p₂) := by
  rw [stopShort4Estimator, makeStopShortEstimator_stoppingTime]
  have hne : ¬ (4 = 3) := by decide
  have hiff :
      (if canStopShort (seqToTally (fun i : Fin 3 ↦ ω i.1)) then 3 else 4) = 3 ↔
        canStopShort (seqToTally (fun i : Fin 3 ↦ ω i.1)) = true := by
    cases h : canStopShort (seqToTally (fun i : Fin 3 ↦ ω i.1)) <;> simp [hne]
  rw [hiff, canStopShort_eq_true_iff]
  constructor
  · intro h p₁ p₂
    rw [convexMinimalDMI_tally_eq_num, convexMinimalDMI_tally_eq_num, h p₁, h p₂]
  · intro h p
    have hp := h p (0, 0)
    rw [convexMinimalDMI_tally_eq_num, convexMinimalDMI_tally_eq_num] at hp
    have hcoef : (16 * ((4 - 4).factorial : ℝ) / (Nat.factorial 4 : ℝ)) ≠ 0 := by
      norm_num [Nat.factorial]
    exact_mod_cast mul_left_cancel₀ hcoef hp

theorem stopShort4Estimator_stoppingTime_iff_not_mem (ω : ℕ → Fin 2 × Fin 2) :
    let q := seqToTally (fun i : Fin 3 ↦ ω i.1)
    stopShort4Estimator.stoppingTime ω = 3 ↔
      (q.toFun 0 0, q.toFun 0 1, q.toFun 1 0, q.toFun 1 1) ∉
        ({(2, 0, 0, 1), (1, 0, 0, 2), (0, 2, 1, 0), (0, 1, 2, 0),
          (0, 1, 1, 1), (1, 0, 1, 1), (1, 1, 0, 1), (1, 1, 1, 0)} :
          Finset (ℕ × ℕ × ℕ × ℕ)) := by
  intro q
  rw [stopShort4Estimator, makeStopShortEstimator_stoppingTime]
  have hne : ¬ (4 = 3) := by decide
  have hiff :
      (if canStopShort q then 3 else 4) = 3 ↔ canStopShort q = true := by
    cases h : canStopShort q <;> simp [hne]
  exact hiff.trans (canStopShort_three_iff_not_mem q)

theorem stopShort4Estimator_eval_eq (ω : ℕ → Fin 2 × Fin 2) :
    stopShort4Estimator.eval ω = convexMinimalDMI 4 (fun i : Fin 4 ↦ ω i.1) :=
  makeStopShortEstimator_eval_eq 3 (by decide) ω

theorem exAnteExpectation_stopShort4Estimator (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectation stopShort4Estimator F = dmiNormalized F :=
  exAnteExpectation_makeStopShortEstimator 3 (by decide) F

theorem exAnteVariance_stopShort4Estimator (F : PMF (Fin 2 × Fin 2)) :
    exAnteVariance stopShort4Estimator F = sampleVariance F (convexMinimalDMI 4) :=
  exAnteVariance_makeStopShortEstimator 3 (by decide) F

theorem exAnteExpectedSamples_stopShort4Estimator_eq (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectedSamples stopShort4Estimator F =
      3 + (3 * (jointMatrix F 0 0 ^ 2 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 1 1 ^ 2 +
          jointMatrix F 0 1 ^ 2 * jointMatrix F 1 0 +
          jointMatrix F 0 1 * jointMatrix F 1 0 ^ 2) +
        6 * (jointMatrix F 0 1 * jointMatrix F 1 0 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 1 0 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 0 1 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 0 1 * jointMatrix F 1 0)) := by
  rw [stopShort4Estimator, exAnteExpectedSamples_makeStopShortEstimator_eq_tallyTwoSum,
    tallyTwoSum_three]
  norm_num [canStopShortTuple, dmiNum4, Nat.factorial]
  ring

theorem exAnteExpectedSamples_stopShort4Estimator_diagUniformTwo :
    exAnteExpectedSamples stopShort4Estimator diagUniformTwo = 15 / 4 := by
  rw [exAnteExpectedSamples_stopShort4Estimator_eq, jointMatrix_diagUniformTwo]
  norm_num

private lemma stopShort4_poly_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    3 + (3 * (a ^ 2 * d + a * d ^ 2 + b ^ 2 * c + b * c ^ 2) +
      6 * (b * c * d + a * c * d + a * b * d + a * b * c)) ≤ 15 / 4 := by
  have hid :
      15 / 4 * (a + b + c + d) ^ 3 -
          (3 * (a + b + c + d) ^ 3 +
            (3 * (a ^ 2 * d + a * d ^ 2 + b ^ 2 * c + b * c ^ 2) +
              6 * (b * c * d + a * c * d + a * b * d + a * b * c))) =
        (1 / 4 : ℝ) * (3 * (a + b + c + d) * ((a - d) ^ 2 + (b - c) ^ 2) +
          6 * (a ^ 2 * b + a * b ^ 2 + a ^ 2 * c + a * c ^ 2 +
            b ^ 2 * d + b * d ^ 2 + c ^ 2 * d + c * d ^ 2)) := by
    ring
  have hnonneg :
      0 ≤ (1 / 4 : ℝ) * (3 * (a + b + c + d) * ((a - d) ^ 2 + (b - c) ^ 2) +
        6 * (a ^ 2 * b + a * b ^ 2 + a ^ 2 * c + a * c ^ 2 +
          b ^ 2 * d + b * d ^ 2 + c ^ 2 * d + c * d ^ 2)) := by
    positivity
  rw [← hid, hsum] at hnonneg
  linarith only [hnonneg]

theorem exAnteExpectedSamples_stopShort4Estimator_le (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectedSamples stopShort4Estimator F ≤ 15 / 4 := by
  rw [exAnteExpectedSamples_stopShort4Estimator_eq]
  exact stopShort4_poly_le (jointMatrix_nonneg F 0 0) (jointMatrix_nonneg F 0 1)
    (jointMatrix_nonneg F 1 0) (jointMatrix_nonneg F 1 1)
    (by simpa [Fin.sum_univ_two, add_assoc] using sum_jointMatrix F)

theorem stopShort5Estimator_stoppingTime_iff_const_ext (ω : ℕ → Fin 2 × Fin 2) :
    stopShort5Estimator.stoppingTime ω = 4 ↔
      ∀ p₁ p₂ : Fin 2 × Fin 2,
        convexMinimalDMITally 5 (extendTally (seqToTally (fun i : Fin 4 ↦ ω i.1)) p₁) =
          convexMinimalDMITally 5 (extendTally (seqToTally (fun i : Fin 4 ↦ ω i.1)) p₂) := by
  rw [stopShort5Estimator, makeStopShortEstimator_stoppingTime]
  have hne : ¬ (5 = 4) := by decide
  have hiff :
      (if canStopShort (seqToTally (fun i : Fin 4 ↦ ω i.1)) then 4 else 5) = 4 ↔
        canStopShort (seqToTally (fun i : Fin 4 ↦ ω i.1)) = true := by
    cases h : canStopShort (seqToTally (fun i : Fin 4 ↦ ω i.1)) <;> simp [hne]
  rw [hiff, canStopShort_eq_true_iff]
  constructor
  · intro h p₁ p₂
    rw [convexMinimalDMI_tally_eq_num, convexMinimalDMI_tally_eq_num, h p₁, h p₂]
  · intro h p
    have hp := h p (0, 0)
    rw [convexMinimalDMI_tally_eq_num, convexMinimalDMI_tally_eq_num] at hp
    have hcoef : (16 * ((5 - 4).factorial : ℝ) / (Nat.factorial 5 : ℝ)) ≠ 0 := by
      norm_num [Nat.factorial]
    exact_mod_cast mul_left_cancel₀ hcoef hp

theorem stopShort5Estimator_eval_eq (ω : ℕ → Fin 2 × Fin 2) :
    stopShort5Estimator.eval ω = convexMinimalDMI 5 (fun i : Fin 5 ↦ ω i.1) :=
  makeStopShortEstimator_eval_eq 4 (by decide) ω

theorem exAnteExpectation_stopShort5Estimator (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectation stopShort5Estimator F = dmiNormalized F :=
  exAnteExpectation_makeStopShortEstimator 4 (by decide) F

theorem exAnteVariance_stopShort5Estimator (F : PMF (Fin 2 × Fin 2)) :
    exAnteVariance stopShort5Estimator F = sampleVariance F (convexMinimalDMI 5) :=
  exAnteVariance_makeStopShortEstimator 4 (by decide) F

theorem exAnteExpectedSamples_stopShort5Estimator_eq (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectedSamples stopShort5Estimator F =
      4 + (4 * (jointMatrix F 0 0 ^ 3 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 1 1 ^ 3 +
          jointMatrix F 0 1 ^ 3 * jointMatrix F 1 0 +
          jointMatrix F 0 1 * jointMatrix F 1 0 ^ 3) +
        6 * (jointMatrix F 0 0 ^ 2 * jointMatrix F 1 1 ^ 2 +
          jointMatrix F 0 1 ^ 2 * jointMatrix F 1 0 ^ 2) +
        12 * (jointMatrix F 0 0 ^ 2 * jointMatrix F 0 1 * jointMatrix F 1 0 +
          jointMatrix F 0 0 * jointMatrix F 0 1 ^ 2 * jointMatrix F 1 0 +
          jointMatrix F 0 0 * jointMatrix F 0 1 * jointMatrix F 1 0 ^ 2 +
          jointMatrix F 0 0 ^ 2 * jointMatrix F 0 1 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 0 1 ^ 2 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 0 1 * jointMatrix F 1 1 ^ 2 +
          jointMatrix F 0 0 ^ 2 * jointMatrix F 1 0 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 1 0 ^ 2 * jointMatrix F 1 1 +
          jointMatrix F 0 0 * jointMatrix F 1 0 * jointMatrix F 1 1 ^ 2 +
          jointMatrix F 0 1 ^ 2 * jointMatrix F 1 0 * jointMatrix F 1 1 +
          jointMatrix F 0 1 * jointMatrix F 1 0 ^ 2 * jointMatrix F 1 1 +
          jointMatrix F 0 1 * jointMatrix F 1 0 * jointMatrix F 1 1 ^ 2)) := by
  rw [stopShort5Estimator, exAnteExpectedSamples_makeStopShortEstimator_eq_tallyTwoSum,
    tallyTwoSum_four]
  norm_num [canStopShortTuple, dmiNum4, Nat.factorial]
  ring

theorem exAnteExpectedSamples_stopShort5Estimator_diagUniformTwo :
    exAnteExpectedSamples stopShort5Estimator diagUniformTwo = 39 / 8 := by
  rw [exAnteExpectedSamples_stopShort5Estimator_eq, jointMatrix_diagUniformTwo]
  norm_num

private lemma stopShort5_poly_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    4 + (4 * (a ^ 3 * d + a * d ^ 3 + b ^ 3 * c + b * c ^ 3) +
      6 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) +
      12 * (a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2 +
        a ^ 2 * b * d + a * b ^ 2 * d + a * b * d ^ 2 +
        a ^ 2 * c * d + a * c ^ 2 * d + a * c * d ^ 2 +
        b ^ 2 * c * d + b * c ^ 2 * d + b * c * d ^ 2)) ≤ 39 / 8 := by
  set p5 : ℝ :=
    4 * (a ^ 3 * d + a * d ^ 3 + b ^ 3 * c + b * c ^ 3) +
      6 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) +
      12 * (a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2 +
        a ^ 2 * b * d + a * b ^ 2 * d + a * b * d ^ 2 +
        a ^ 2 * c * d + a * c ^ 2 * d + a * c * d ^ 2 +
        b ^ 2 * c * d + b * c ^ 2 * d + b * c * d ^ 2)
  have hid :
      7 * (a + b + c + d) ^ 4 - 8 * p5 =
        (a - d) ^ 2 * (7 * a ^ 2 + 10 * a * d + 7 * d ^ 2) +
          (b - c) ^ 2 * (7 * b ^ 2 + 10 * b * c + 7 * c ^ 2) +
          4 * (b + c) * (a + d) * (5 * (a - d) ^ 2 + 2 * a ^ 2 + 2 * d ^ 2) +
          4 * (a + d) * (b + c) * (5 * (b - c) ^ 2 + 2 * b ^ 2 + 2 * c ^ 2) +
          6 * (a ^ 2 + d ^ 2) * (b - c) ^ 2 +
          6 * (b ^ 2 + c ^ 2) * (a - d) ^ 2 +
          30 * (a ^ 2 + d ^ 2) * (b ^ 2 + c ^ 2) +
          168 * a * b * c * d := by
    dsimp only [p5]
    ring
  have hnonneg : 0 ≤ 7 * (a + b + c + d) ^ 4 - 8 * p5 := by
    rw [hid]
    positivity
  rw [hsum] at hnonneg
  change 4 + p5 ≤ 39 / 8
  linarith only [hnonneg]

theorem exAnteExpectedSamples_stopShort5Estimator_le (F : PMF (Fin 2 × Fin 2)) :
    exAnteExpectedSamples stopShort5Estimator F ≤ 39 / 8 := by
  rw [exAnteExpectedSamples_stopShort5Estimator_eq]
  exact stopShort5_poly_le (jointMatrix_nonneg F 0 0) (jointMatrix_nonneg F 0 1)
    (jointMatrix_nonneg F 1 0) (jointMatrix_nonneg F 1 1)
    (by simpa [Fin.sum_univ_two, add_assoc] using sum_jointMatrix F)

end StopShortFourAndFive

/-! ### Section 4.1 Mixed Stop-Short Counterexamples and Sharp Repair -/

section StopShortMixture

/-- Two-branch mixture of `stopShort4Estimator` (probability `p`) and `stopShort5Estimator`
(probability `1 - p`). -/
def stopShortMixed (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : RandExAnteEstimator 2 2 Bool :=
  RandExAnteEstimator.mixBool p hp0 hp1 stopShort4Estimator stopShort5Estimator

private lemma stopShort4Estimator_stoppingTime_le (ω : ℕ → Fin 2 × Fin 2) :
    stopShort4Estimator.stoppingTime ω ≤ 4 :=
  makeStopShortEstimator_stoppingTime_le 3 (by decide) ω

private lemma stopShort5Estimator_stoppingTime_le (ω : ℕ → Fin 2 × Fin 2) :
    stopShort5Estimator.stoppingTime ω ≤ 5 :=
  makeStopShortEstimator_stoppingTime_le 4 (by decide) ω

private lemma integrable_sub_const_sq (E : ExAnteEstimator 2 2)
    (hN : ∀ ω, E.stoppingTime ω ≤ 5) (F : PMF (Fin 2 × Fin 2)) (c : ℝ) :
    Integrable (fun ω ↦ (E.eval ω - c) ^ 2) (iidStreamMeasure F) := by
  have heq : (fun ω ↦ (E.eval ω - c) ^ 2) =
      fun ω ↦ (E.eval ω) ^ 2 - 2 * c * E.eval ω + c ^ 2 := by
    ext ω; ring
  rw [heq]
  exact ((E.integrable_eval_sq_of_bounded hN F).sub
    ((E.integrable_eval_of_bounded hN F).const_mul (2 * c))).add (integrable_const _)

theorem randExAnteExpectedSamples_stopShortMixed (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : PMF (Fin 2 × Fin 2)) :
    randExAnteExpectedSamples (stopShortMixed p hp0 hp1) F =
      p * exAnteExpectedSamples stopShort4Estimator F +
        (1 - p) * exAnteExpectedSamples stopShort5Estimator F :=
  randExAnteExpectedSamples_mixBool p hp0 hp1 stopShort4Estimator stopShort5Estimator F
    (stopShort4Estimator.integrable_stoppingTime_of_bounded
      stopShort4Estimator_stoppingTime_le F)
    (stopShort5Estimator.integrable_stoppingTime_of_bounded
      stopShort5Estimator_stoppingTime_le F)

theorem randExAnteExpectation_stopShortMixed (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : PMF (Fin 2 × Fin 2)) :
    randExAnteExpectation (stopShortMixed p hp0 hp1) F = dmiNormalized F := by
  rw [stopShortMixed, randExAnteExpectation_mixBool p hp0 hp1 stopShort4Estimator
      stopShort5Estimator F
      (stopShort4Estimator.integrable_eval_of_bounded stopShort4Estimator_stoppingTime_le F)
      (stopShort5Estimator.integrable_eval_of_bounded stopShort5Estimator_stoppingTime_le F),
    exAnteExpectation_stopShort4Estimator, exAnteExpectation_stopShort5Estimator]
  ring

theorem randExAnteVariance_stopShortMixed (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : PMF (Fin 2 × Fin 2)) :
    randExAnteVariance (stopShortMixed p hp0 hp1) F =
      p * sampleVariance F (convexMinimalDMI 4) +
        (1 - p) * sampleVariance F (convexMinimalDMI 5) := by
  have he4 : Integrable stopShort4Estimator.eval (iidStreamMeasure F) :=
    stopShort4Estimator.integrable_eval_of_bounded stopShort4Estimator_stoppingTime_le F
  have he5 : Integrable stopShort5Estimator.eval (iidStreamMeasure F) :=
    stopShort5Estimator.integrable_eval_of_bounded stopShort5Estimator_stoppingTime_le F
  have hsq4 := integrable_sub_const_sq stopShort4Estimator
    (fun ω ↦ (stopShort4Estimator_stoppingTime_le ω).trans (by decide)) F
    (exAnteExpectation stopShort4Estimator F)
  have hsq5 := integrable_sub_const_sq stopShort5Estimator
    stopShort5Estimator_stoppingTime_le F (exAnteExpectation stopShort5Estimator F)
  rw [stopShortMixed, randExAnteVariance_mixBool_of_eq_mean p hp0 hp1 stopShort4Estimator
      stopShort5Estimator F he4 he5 hsq4 hsq5
      (by rw [exAnteExpectation_stopShort4Estimator, exAnteExpectation_stopShort5Estimator]),
    exAnteVariance_stopShort4Estimator, exAnteVariance_stopShort5Estimator]

theorem randExAnteExpectedSamples_stopShortMixed_diagUniformTwo (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    randExAnteExpectedSamples (stopShortMixed p hp0 hp1) diagUniformTwo =
      p * (15 / 4) + (1 - p) * (39 / 8) := by
  rw [randExAnteExpectedSamples_stopShortMixed,
    exAnteExpectedSamples_stopShort4Estimator_diagUniformTwo,
    exAnteExpectedSamples_stopShort5Estimator_diagUniformTwo]

theorem stopShortLiteral_expectedSamples_diagUniformTwo :
    randExAnteExpectedSamples
        (stopShortMixed (1 / 4) (by norm_num) (by norm_num)) diagUniformTwo = 147 / 32 := by
  rw [randExAnteExpectedSamples_stopShortMixed_diagUniformTwo]
  norm_num

theorem stopShortLiteral_not_exAnteBounded :
    ¬ IsRandExAnteBoundedUnbiased
        (stopShortMixed (1 / 4) (by norm_num) (by norm_num)) 4 dmiNormalized := by
  rw [isRandExAnteBoundedUnbiased_iff]
  intro h
  have hle := (h diagUniformTwo).2.2.2
  rw [stopShortLiteral_expectedSamples_diagUniformTwo] at hle
  norm_num at hle

theorem stopShortProofSwapped_expectedSamples_diagUniformTwo :
    randExAnteExpectedSamples
        (stopShortMixed (3 / 4) (by norm_num) (by norm_num)) diagUniformTwo = 129 / 32 := by
  rw [randExAnteExpectedSamples_stopShortMixed_diagUniformTwo]
  norm_num

theorem stopShortProofSwapped_not_exAnteBounded :
    ¬ IsRandExAnteBoundedUnbiased
        (stopShortMixed (3 / 4) (by norm_num) (by norm_num)) 4 dmiNormalized := by
  rw [isRandExAnteBoundedUnbiased_iff]
  intro h
  have hle := (h diagUniformTwo).2.2.2
  rw [stopShortProofSwapped_expectedSamples_diagUniformTwo] at hle
  norm_num at hle

theorem stopShortMixed_expectedSamples_diagUniformTwo_le_four_iff {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    randExAnteExpectedSamples (stopShortMixed p hp0 hp1) diagUniformTwo ≤ 4 ↔ 7 / 9 ≤ p := by
  rw [randExAnteExpectedSamples_stopShortMixed_diagUniformTwo]
  constructor <;> intro h <;> linarith

theorem stopShortMixed_expectedSamples_forall_le_four_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ F : PMF (Fin 2 × Fin 2), randExAnteExpectedSamples (stopShortMixed p hp0 hp1) F ≤ 4) ↔
      7 / 9 ≤ p := by
  refine ⟨fun h ↦ (stopShortMixed_expectedSamples_diagUniformTwo_le_four_iff hp0 hp1).mp
    (h diagUniformTwo), fun hp F ↦ ?_⟩
  rw [randExAnteExpectedSamples_stopShortMixed]
  linarith only [mul_le_mul_of_nonneg_left (exAnteExpectedSamples_stopShort4Estimator_le F) hp0,
    mul_le_mul_of_nonneg_left (exAnteExpectedSamples_stopShort5Estimator_le F)
      (sub_nonneg.mpr hp1), hp]

theorem randExAnteExpectedSamples_stopShortMixed_seven_ninths_diagUniformTwo :
    randExAnteExpectedSamples (stopShortMixed (7 / 9) (by norm_num) (by norm_num))
      diagUniformTwo = 4 := by
  rw [randExAnteExpectedSamples_stopShortMixed_diagUniformTwo]; norm_num

theorem sampleVariance_convexMinimalDMI_four_eq (F : PMF (Fin 2 × Fin 2)) :
    sampleVariance F (convexMinimalDMI 4) =
      (128 / 3) * ((jointMatrix F 0 0 * jointMatrix F 1 1) ^ 2 +
          (jointMatrix F 0 0 * jointMatrix F 1 1) * (jointMatrix F 0 1 * jointMatrix F 1 0) +
          (jointMatrix F 0 1 * jointMatrix F 1 0) ^ 2) -
        256 * (jointMatrix F 0 0 * jointMatrix F 1 1 -
          jointMatrix F 0 1 * jointMatrix F 1 0) ^ 4 := by
  rw [sampleVariance_eq_sub_sq]
  have hmean : sampleExpectation 4 F (convexMinimalDMI 4) = dmiNormalized F :=
    ((isUnbiasedEstimator_iff _ _).mp (isUnbiasedEstimator_convexMinimalDMI (le_refl 4)) F).symm
  have hsq :
      sampleExpectation 4 F (fun seq ↦ (convexMinimalDMI 4 seq) ^ 2) =
        (128 / 3) * ((jointMatrix F 0 0 * jointMatrix F 1 1) ^ 2 +
          (jointMatrix F 0 0 * jointMatrix F 1 1) * (jointMatrix F 0 1 * jointMatrix F 1 0) +
          (jointMatrix F 0 1 * jointMatrix F 1 0) ^ 2) := by
    let h : TallyMatrix 4 2 2 → ℝ := fun q ↦ (convexMinimalDMITally 4 q) ^ 2
    have hcomp : (fun seq : Fin 4 → Fin 2 × Fin 2 ↦ (convexMinimalDMI 4 seq) ^ 2) =
        h ∘ seqToTally := by
      ext seq
      simp [h, convexMinimalDMI_apply]
    rw [hcomp, sampleExpectation_comp_seqToTally]
    rw [tallyExpectation_eq_tallyTwoSum F h
      (fun a b c d ↦ ((16 * ((4 - 4).factorial : ℝ) / (Nat.factorial 4 : ℝ)) *
        (dmiNum4 a b c d : ℝ)) ^ 2)
      (fun q ↦ by dsimp only [h]; rw [convexMinimalDMI_tally_eq_num, convexMinimalDMINum])]
    rw [tallyTwoSum_four]
    norm_num [dmiNum4, Nat.factorial]
    ring
  rw [hsq, hmean, dmiNormalized_def, dmi_def, Matrix.det_fin_two]
  ring

theorem sampleVariance_convexMinimalDMI_four_diagUniformTwo :
    sampleVariance diagUniformTwo (convexMinimalDMI 4) = 5 / 3 := by
  rw [sampleVariance_convexMinimalDMI_four_eq, jointMatrix_diagUniformTwo]
  norm_num

private lemma dmi4_var_poly_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    (128 / 3) * ((a * d) ^ 2 + (a * d) * (b * c) + (b * c) ^ 2) -
      256 * (a * d - b * c) ^ 4 ≤ 5 / 3 := by
  set u := a * d
  set v := b * c
  have hu0 : 0 ≤ u := mul_nonneg ha hd
  have hv0 : 0 ≤ v := mul_nonneg hb hc
  have had_sq : (a - d) ^ 2 = (a + d) ^ 2 - 4 * u := by dsimp [u]; ring
  have hbc_sq : (b - c) ^ 2 = (b + c) ^ 2 - 4 * v := by dsimp [v]; ring
  have hu_le : 4 * u ≤ (a + d) ^ 2 := by linarith only [sq_nonneg (a - d), had_sq]
  have hv_le : 4 * v ≤ (b + c) ^ 2 := by linarith only [sq_nonneg (b - c), hbc_sq]
  have had_le1 : a + d ≤ 1 := by linarith only [hb, hc, hsum]
  have hbc_le1 : b + c ≤ 1 := by linarith only [ha, hd, hsum]
  have had_sq1 : (a + d) ^ 2 ≤ 1 := by nlinarith only [ha, hd, had_le1]
  have hbc_sq1 : (b + c) ^ 2 ≤ 1 := by nlinarith only [hb, hc, hbc_le1]
  have hu_q : u ≤ 1 / 4 := by linarith only [hu_le, had_sq1]
  have hv_q : v ≤ 1 / 4 := by linarith only [hv_le, hbc_sq1]
  have hlow : -(1 / 4 : ℝ) ≤ u - v := by linarith only [hu0, hv_q]
  have hhigh : u - v ≤ 1 / 4 := by linarith only [hv0, hu_q]
  have hx_sq : (u - v) ^ 2 ≤ 1 / 16 := by nlinarith only [hlow, hhigh]
  have hst : 0 ≤ 2 * (a + d) * (b + c) := by positivity
  have hsum_sq : (a + d) ^ 2 + (b + c) ^ 2 + 2 * (a + d) * (b + c) = 1 := by
    linear_combination (a + b + c + d + 1) * hsum
  have h1_4uv : 2 * (a + d) * (b + c) ≤ 1 - 4 * (u + v) := by
    linarith only [hu_le, hv_le, hsum_sq]
  have hlin : 0 ≤ 1 - 4 * (u + v) := by linarith only [hst, h1_4uv]
  have hsq1 : (2 * (a + d) * (b + c)) ^ 2 ≤ (1 - 4 * (u + v)) ^ 2 := by
    nlinarith only [hst, h1_4uv, hlin]
  have hsq2 : 64 * u * v ≤ (2 * (a + d) * (b + c)) ^ 2 := by
    have hid :
        (2 * (a + d) * (b + c)) ^ 2 - 64 * u * v =
          4 * ((a + d) ^ 2 * ((b + c) ^ 2 - 4 * v) + 4 * v * ((a + d) ^ 2 - 4 * u)) := by
      ring
    have hpos :
        0 ≤ 4 * ((a + d) ^ 2 * ((b + c) ^ 2 - 4 * v) + 4 * v * ((a + d) ^ 2 - 4 * u)) := by
      have h1 : 0 ≤ (b + c) ^ 2 - 4 * v := by linarith only [hv_le]
      have h2 : 0 ≤ (a + d) ^ 2 - 4 * u := by linarith only [hu_le]
      positivity
    linarith only [hid, hpos]
  have hid1 : (1 - 4 * (u + v)) ^ 2 - 64 * u * v = 1 - 8 * (u + v) + 16 * (u - v) ^ 2 := by
    ring
  have hy_bound : 8 * (u + v) ≤ 1 + 16 * (u - v) ^ 2 := by linarith only [hsq1, hsq2, hid1]
  have hy_sq : 64 * (u + v) ^ 2 ≤ (1 + 16 * (u - v) ^ 2) ^ 2 := by
    have hy0 : 0 ≤ 8 * (u + v) := by positivity
    nlinarith only [hy0, hy_bound]
  have hid2 :
      5 / 3 - ((128 / 3) * (u ^ 2 + u * v + v ^ 2) - 256 * (u - v) ^ 4) =
        (1 / 2 : ℝ) * ((1 + 16 * (u - v) ^ 2) ^ 2 - 64 * (u + v) ^ 2) +
          (1 / 6 : ℝ) * (1 - 16 * (u - v) ^ 2) * (7 - 48 * (u - v) ^ 2) := by
    ring
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * ((1 + 16 * (u - v) ^ 2) ^ 2 - 64 * (u + v) ^ 2) := by
    linarith only [hy_sq]
  have hterm2 : 0 ≤ (1 / 6 : ℝ) * (1 - 16 * (u - v) ^ 2) * (7 - 48 * (u - v) ^ 2) := by
    have ha1 : 0 ≤ 1 - 16 * (u - v) ^ 2 := by linarith only [hx_sq]
    have ha2 : 0 ≤ 7 - 48 * (u - v) ^ 2 := by linarith only [hx_sq]
    positivity
  linarith only [hid2, hterm1, hterm2]

theorem sampleVariance_convexMinimalDMI_four_le (F : PMF (Fin 2 × Fin 2)) :
    sampleVariance F (convexMinimalDMI 4) ≤ 5 / 3 := by
  rw [sampleVariance_convexMinimalDMI_four_eq]
  exact dmi4_var_poly_le (jointMatrix_nonneg F 0 0) (jointMatrix_nonneg F 0 1)
    (jointMatrix_nonneg F 1 0) (jointMatrix_nonneg F 1 1)
    (by simpa [Fin.sum_univ_two, add_assoc] using sum_jointMatrix F)

private lemma tallyTwoSum_five (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    tallyTwoSum 5 g =
      (g 0 0 0 5 + g 0 0 1 4 + g 0 0 2 3 + g 0 0 3 2 + g 0 0 4 1 + g 0 0 5 0 + g 0 1 0 4 +
       g 0 1 1 3 + g 0 1 2 2 + g 0 1 3 1 + g 0 1 4 0 + g 0 2 0 3 + g 0 2 1 2 + g 0 2 2 1 +
       g 0 2 3 0 + g 0 3 0 2 + g 0 3 1 1 + g 0 3 2 0 + g 0 4 0 1 + g 0 4 1 0 + g 0 5 0 0) +
      (g 1 0 0 4 + g 1 0 1 3 + g 1 0 2 2 + g 1 0 3 1 + g 1 0 4 0 + g 1 1 0 3 + g 1 1 1 2 +
       g 1 1 2 1 + g 1 1 3 0 + g 1 2 0 2 + g 1 2 1 1 + g 1 2 2 0 + g 1 3 0 1 + g 1 3 1 0 +
       g 1 4 0 0) +
      (g 2 0 0 3 + g 2 0 1 2 + g 2 0 2 1 + g 2 0 3 0 + g 2 1 0 2 + g 2 1 1 1 + g 2 1 2 0 +
       g 2 2 0 1 + g 2 2 1 0 + g 2 3 0 0) +
      (g 3 0 0 2 + g 3 0 1 1 + g 3 0 2 0 + g 3 1 0 1 + g 3 1 1 0 + g 3 2 0 0 +
       g 4 0 0 1 + g 4 0 1 0 + g 4 1 0 0 + g 5 0 0 0) := by
  simp only [tallyTwoSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

private lemma secondMoment_convexMinimalDMI_five (F : PMF (Fin 2 × Fin 2)) :
    sampleExpectation 5 F (fun seq ↦ (convexMinimalDMI 5 seq) ^ 2) =
      (128 / 15) * ((jointMatrix F 0 0 * jointMatrix F 1 1) ^ 2 *
          (1 + 2 * (jointMatrix F 0 0 + jointMatrix F 1 1)) +
        (jointMatrix F 0 1 * jointMatrix F 1 0) ^ 2 *
          (1 + 2 * (jointMatrix F 0 1 + jointMatrix F 1 0)) +
        2 * (jointMatrix F 0 0 * jointMatrix F 1 1) *
          (jointMatrix F 0 1 * jointMatrix F 1 0)) := by
  let h : TallyMatrix 5 2 2 → ℝ := fun q ↦ (convexMinimalDMITally 5 q) ^ 2
  have hcomp : (fun seq : Fin 5 → Fin 2 × Fin 2 ↦ (convexMinimalDMI 5 seq) ^ 2) =
      h ∘ seqToTally := by
    ext seq
    simp [h, convexMinimalDMI_apply]
  rw [hcomp, sampleExpectation_comp_seqToTally]
  rw [tallyExpectation_eq_tallyTwoSum F h
    (fun a b c d ↦ ((16 * ((5 - 4).factorial : ℝ) / (Nat.factorial 5 : ℝ)) *
      (dmiNum4 a b c d : ℝ)) ^ 2)
    (fun q ↦ by dsimp only [h]; rw [convexMinimalDMI_tally_eq_num, convexMinimalDMINum])]
  rw [tallyTwoSum_five]
  norm_num [dmiNum4, Nat.factorial]
  have hsum :
      (F (0, 0)).toReal + (F (0, 1)).toReal + (F (1, 0)).toReal + (F (1, 1)).toReal = 1 := by
    simpa [Fin.sum_univ_two, add_assoc] using sum_jointMatrix F
  linear_combination
    ((128 / 15) * (((F (0, 0)).toReal * (F (1, 1)).toReal) ^ 2 +
      ((F (0, 1)).toReal * (F (1, 0)).toReal) ^ 2 +
      2 * ((F (0, 0)).toReal * (F (1, 1)).toReal) *
        ((F (0, 1)).toReal * (F (1, 0)).toReal))) * hsum

private lemma sampleVariance_convexMinimalDMI_five_diagUniformTwo :
    sampleVariance diagUniformTwo (convexMinimalDMI 5) = 3 / 5 := by
  rw [sampleVariance_eq_sub_sq, secondMoment_convexMinimalDMI_five]
  have hmean : sampleExpectation 5 diagUniformTwo (convexMinimalDMI 5) = 1 := by
    rw [← (isUnbiasedEstimator_iff _ _).mp
      (isUnbiasedEstimator_convexMinimalDMI (by decide : 4 ≤ 5)) diagUniformTwo,
      dmiNormalized_diagUniformTwo]
  rw [hmean, jointMatrix_diagUniformTwo]
  norm_num

private lemma dmi5_var_poly_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    (128 / 15) * ((a * d) ^ 2 * (1 + 2 * (a + d)) + (b * c) ^ 2 * (1 + 2 * (b + c)) +
      2 * (a * d) * (b * c)) ≤ 8 / 5 := by
  set u := a * d
  set v := b * c
  have hu0 : 0 ≤ u := mul_nonneg ha hd
  have hv0 : 0 ≤ v := mul_nonneg hb hc
  have had_le1 : a + d ≤ 1 := by linarith only [hb, hc, hsum]
  have hbc_le1 : b + c ≤ 1 := by linarith only [ha, hd, hsum]
  have h1 : 1 + 2 * (a + d) ≤ 3 := by linarith only [had_le1]
  have h2 : 1 + 2 * (b + c) ≤ 3 := by linarith only [hbc_le1]
  have had_sq : (a - d) ^ 2 = (a + d) ^ 2 - 4 * u := by dsimp [u]; ring
  have hbc_sq : (b - c) ^ 2 = (b + c) ^ 2 - 4 * v := by dsimp [v]; ring
  have hu_le : 4 * u ≤ (a + d) ^ 2 := by linarith only [sq_nonneg (a - d), had_sq]
  have hv_le : 4 * v ≤ (b + c) ^ 2 := by linarith only [sq_nonneg (b - c), hbc_sq]
  have hst : 0 ≤ 2 * (a + d) * (b + c) := by positivity
  have hsum_sq : (a + d) ^ 2 + (b + c) ^ 2 + 2 * (a + d) * (b + c) = 1 := by
    linear_combination (a + b + c + d + 1) * hsum
  have huv_le : u + v ≤ 1 / 4 := by linarith only [hu_le, hv_le, hst, hsum_sq]
  have huv_sq : (u + v) ^ 2 ≤ 1 / 16 := by
    have huv0 : 0 ≤ u + v := add_nonneg hu0 hv0
    nlinarith only [huv0, huv_le]
  have hpoly : u ^ 2 * (1 + 2 * (a + d)) + v ^ 2 * (1 + 2 * (b + c)) + 2 * u * v ≤
      3 * (u + v) ^ 2 := by
    have hid :
        3 * (u + v) ^ 2 -
            (u ^ 2 * (1 + 2 * (a + d)) + v ^ 2 * (1 + 2 * (b + c)) + 2 * u * v) =
          u ^ 2 * (3 - (1 + 2 * (a + d))) + v ^ 2 * (3 - (1 + 2 * (b + c))) + 4 * u * v := by
      ring
    have hpos :
        0 ≤ u ^ 2 * (3 - (1 + 2 * (a + d))) + v ^ 2 * (3 - (1 + 2 * (b + c))) + 4 * u * v := by
      have ha1 : 0 ≤ 3 - (1 + 2 * (a + d)) := by linarith only [h1]
      have ha2 : 0 ≤ 3 - (1 + 2 * (b + c)) := by linarith only [h2]
      positivity
    linarith only [hid, hpos]
  linarith only [hpoly, huv_sq]

private lemma sampleVariance_convexMinimalDMI_five_le (F : PMF (Fin 2 × Fin 2)) :
    sampleVariance F (convexMinimalDMI 5) ≤ 8 / 5 := by
  rw [sampleVariance_eq_sub_sq, secondMoment_convexMinimalDMI_five]
  have hle := dmi5_var_poly_le (jointMatrix_nonneg F 0 0) (jointMatrix_nonneg F 0 1)
    (jointMatrix_nonneg F 1 0) (jointMatrix_nonneg F 1 1)
    (by simpa [Fin.sum_univ_two, add_assoc] using sum_jointMatrix F)
  have hmean_sq : 0 ≤ (sampleExpectation 5 F (convexMinimalDMI 5)) ^ 2 := sq_nonneg _
  linarith only [hle, hmean_sq]

/-- Sharp repaired Theorem: for any mixing probability
`p ∈ [7/9, 1)` on `stopShort4Estimator` (and `1 - p` on `stopShort5Estimator`), the mixed
estimator is a randomized ex-ante `4`-sample unbiased estimator of `dmiNormalized` whose variance
is pointwise bounded above by `sampleVariance F (convexMinimalDMI 4)`, strictly smaller at
`diagUniformTwo`, and strictly bounded below the worst-case variance `5 / 3` of
`convexMinimalDMI 4`. -/
theorem stopShortMixed_repaired (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_low : 7 / 9 ≤ p) (hp_lt : p < 1) :
    IsRandExAnteBoundedUnbiased (stopShortMixed p hp0 hp1) 4 dmiNormalized ∧
      ((∀ F : PMF (Fin 2 × Fin 2),
          randExAnteVariance (stopShortMixed p hp0 hp1) F ≤
            sampleVariance F (convexMinimalDMI 4)) ∧
        randExAnteVariance (stopShortMixed p hp0 hp1) diagUniformTwo <
          sampleVariance diagUniformTwo (convexMinimalDMI 4)) ∧
      ∃ M : ℝ,
        (∀ F : PMF (Fin 2 × Fin 2), randExAnteVariance (stopShortMixed p hp0 hp1) F ≤ M) ∧
        M < sampleVariance diagUniformTwo (convexMinimalDMI 4) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt
  refine ⟨?_, ⟨fun F ↦ ?_, ?_⟩, ⟨p * (5 / 3) + (1 - p) * (8 / 5), fun F ↦ ?_, ?_⟩⟩
  · rw [isRandExAnteBoundedUnbiased_iff]
    intro F
    refine ⟨?_, ?_, randExAnteExpectation_stopShortMixed p hp0 hp1 F, ?_⟩
    · exact integrable_eval_mixBool p hp0 hp1 stopShort4Estimator stopShort5Estimator F
        (stopShort4Estimator.integrable_eval_of_bounded stopShort4Estimator_stoppingTime_le F)
        (stopShort5Estimator.integrable_eval_of_bounded stopShort5Estimator_stoppingTime_le F)
    · exact integrable_stop_mixBool p hp0 hp1 stopShort4Estimator stopShort5Estimator F
        (stopShort4Estimator.integrable_stoppingTime_of_bounded
          stopShort4Estimator_stoppingTime_le F)
        (stopShort5Estimator.integrable_stoppingTime_of_bounded
          stopShort5Estimator_stoppingTime_le F)
    · rw [randExAnteExpectedSamples_stopShortMixed]
      have hs4 := mul_le_mul_of_nonneg_left (exAnteExpectedSamples_stopShort4Estimator_le F) hp0
      have hs5 := mul_le_mul_of_nonneg_left (exAnteExpectedSamples_stopShort5Estimator_le F) h1p
      linarith only [hs4, hs5, hp_low]
  · rw [randExAnteVariance_stopShortMixed]
    have hant := mul_le_mul_of_nonneg_left
      (sampleVariance_convexMinimalDMI_antitone (le_refl 4) (by decide : 4 ≤ 5) F) h1p
    linarith only [hant]
  · rw [randExAnteVariance_stopShortMixed, sampleVariance_convexMinimalDMI_four_diagUniformTwo,
      sampleVariance_convexMinimalDMI_five_diagUniformTwo]
    linarith only [h1p_pos]
  · rw [randExAnteVariance_stopShortMixed]
    have hv4 := mul_le_mul_of_nonneg_left (sampleVariance_convexMinimalDMI_four_le F) hp0
    have hv5 := mul_le_mul_of_nonneg_left (sampleVariance_convexMinimalDMI_five_le F) h1p
    linarith only [hv4, hv5]
  · rw [sampleVariance_convexMinimalDMI_four_diagUniformTwo]
    linarith only [h1p_pos]

/-- Sharp endpoint corollary (`p = 7 / 9`) of `Theorem 30` (`arxiv-main.tex:684-709`). -/
theorem stopShortRepaired_theorem :
    IsRandExAnteBoundedUnbiased
        (stopShortMixed (7 / 9) (by norm_num) (by norm_num)) 4 dmiNormalized ∧
      ((∀ F : PMF (Fin 2 × Fin 2),
          randExAnteVariance (stopShortMixed (7 / 9) (by norm_num) (by norm_num)) F ≤
            sampleVariance F (convexMinimalDMI 4)) ∧
        randExAnteVariance (stopShortMixed (7 / 9) (by norm_num) (by norm_num)) diagUniformTwo <
          sampleVariance diagUniformTwo (convexMinimalDMI 4)) ∧
      ∃ M : ℝ,
        (∀ F : PMF (Fin 2 × Fin 2),
          randExAnteVariance (stopShortMixed (7 / 9) (by norm_num) (by norm_num)) F ≤ M) ∧
        M < sampleVariance diagUniformTwo (convexMinimalDMI 4) :=
  stopShortMixed_repaired (7 / 9) (by norm_num) (by norm_num) (le_refl _) (by norm_num)

end StopShortMixture

/-! ### Section 4.4 and Appendix E.2: Arbitrary Sample-Count Scaling -/

section ScalingEstimators

private def zeroOneSampleEstimator (n m : ℕ) : ExAnteEstimator n m where
  stoppingTime := fun _ ↦ 1
  causal := by rw [isCausalStopping_iff]; intro _ _ _ _; rfl
  payoff := fun _ _ ↦ 0

private lemma zeroOneSampleEstimator_stoppingTime (n m : ℕ) :
    (zeroOneSampleEstimator n m).stoppingTime = fun _ ↦ 1 :=
  (rfl)

private lemma zeroOneSampleEstimator_eval (n m : ℕ) :
    (zeroOneSampleEstimator n m).eval = fun _ ↦ 0 := by
  ext ω
  rw [ExAnteEstimator.eval_apply]
  rfl

private lemma exAnteExpectedSamples_zeroOneSampleEstimator (n m : ℕ)
    (F : PMF (Fin n × Fin m)) :
    exAnteExpectedSamples (zeroOneSampleEstimator n m) F = 1 := by
  rw [exAnteExpectedSamples_def, zeroOneSampleEstimator_stoppingTime]
  simp

private lemma exAnteExpectation_zeroOneSampleEstimator (n m : ℕ) (F : PMF (Fin n × Fin m)) :
    exAnteExpectation (zeroOneSampleEstimator n m) F = 0 := by
  rw [exAnteExpectation_def, zeroOneSampleEstimator_eval]
  simp

private def scalePayoffEstimator {n m : ℕ} (c : ℝ) (E : ExAnteEstimator n m) :
    ExAnteEstimator n m where
  stoppingTime := E.stoppingTime
  causal := E.causal
  payoff := fun t seq ↦ c * E.payoff t seq

private lemma scalePayoffEstimator_stoppingTime {n m : ℕ} (c : ℝ) (E : ExAnteEstimator n m) :
    (scalePayoffEstimator c E).stoppingTime = E.stoppingTime :=
  (rfl)

private lemma scalePayoffEstimator_eval {n m : ℕ} (c : ℝ) (E : ExAnteEstimator n m) :
    (scalePayoffEstimator c E).eval = fun ω ↦ c * E.eval ω := by
  ext ω
  rw [ExAnteEstimator.eval_apply, ExAnteEstimator.eval_apply]
  rfl

private lemma exAnteExpectedSamples_scalePayoffEstimator {n m : ℕ} (c : ℝ)
    (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    exAnteExpectedSamples (scalePayoffEstimator c E) F = exAnteExpectedSamples E F := by
  rw [exAnteExpectedSamples_def, exAnteExpectedSamples_def, scalePayoffEstimator_stoppingTime]

private lemma exAnteExpectation_scalePayoffEstimator {n m : ℕ} (c : ℝ)
    (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    exAnteExpectation (scalePayoffEstimator c E) F = c * exAnteExpectation E F := by
  rw [exAnteExpectation_def, exAnteExpectation_def, scalePayoffEstimator_eval]
  exact integral_const_mul c E.eval

/-- Literal swapped `(α, k)`-scaled estimator from `arxiv-main.tex:846`: takes `1` sample and
outputs `0` with probability `α`, and runs
`E` scaled by `1 / α` with probability `1 - α`. -/
def scaledEstimatorLiteral {n m : ℕ} (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (E : ExAnteEstimator n m) : RandExAnteEstimator n m Bool :=
  RandExAnteEstimator.mixBool α hα0.le hα1
    (zeroOneSampleEstimator n m) (scalePayoffEstimator (1 / α) E)

theorem randExAnteExpectation_scaledEstimatorLiteral {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) (hint : Integrable E.eval (iidStreamMeasure F)) :
    randExAnteExpectation (scaledEstimatorLiteral α hα0 hα1 E) F =
      ((1 - α) / α) * exAnteExpectation E F := by
  rw [scaledEstimatorLiteral, randExAnteExpectation_mixBool α hα0.le hα1
      (zeroOneSampleEstimator n m) (scalePayoffEstimator (1 / α) E) F
      (by rw [zeroOneSampleEstimator_eval]; exact integrable_const 0)
      (by rw [scalePayoffEstimator_eval]; exact hint.const_mul (1 / α)),
    exAnteExpectation_zeroOneSampleEstimator, exAnteExpectation_scalePayoffEstimator]
  ring

/-- Counterexample refuting unbiasedness of `scaledEstimatorLiteral`: because `α` and `1 - α`
are swapped in `arxiv-main.tex:846`,
its expectation is `((1 - α) / α) * E[E]`, which fails to equal `G F` whenever `α ≠ 1 / 2` (for
example, at `α = 1 / 4`, `E = ExAnteEstimator.ofFixedSample 4 (convexMinimalDMI 4)`, and
`F = diagUniformTwo`, where the expectation is `3 ≠ 1`). -/
theorem scaledEstimatorLiteral_not_unbiased :
    ¬ ∀ (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1), ∀ E : ExAnteEstimator 2 2,
        ∀ G : PMF (Fin 2 × Fin 2) → ℝ,
      IsExAnteBoundedUnbiased E 4 G →
        ∀ F : PMF (Fin 2 × Fin 2),
          randExAnteExpectation (scaledEstimatorLiteral α hα0 hα1 E) F = G F := by
  intro hall
  let E4 : ExAnteEstimator 2 2 := ExAnteEstimator.ofFixedSample 4 (convexMinimalDMI 4)
  have hE4 : IsExAnteBoundedUnbiased E4 4 dmiNormalized :=
    isExAnteBoundedUnbiased_ofFixedSample (isUnbiasedEstimator_convexMinimalDMI (le_refl 4))
  have hexp := hall (1 / 4) (by norm_num) (by norm_num) E4 dmiNormalized hE4 diagUniformTwo
  rw [randExAnteExpectation_scaledEstimatorLiteral (1 / 4) (by norm_num) (by norm_num) E4
      diagUniformTwo (ExAnteEstimator.integrable_eval_ofFixedSample 4 _ diagUniformTwo),
    exAnteExpectation_ofFixedSample,
    ← (isUnbiasedEstimator_iff _ _).mp
      (isUnbiasedEstimator_convexMinimalDMI (le_refl 4)) diagUniformTwo,
    dmiNormalized_diagUniformTwo] at hexp
  norm_num at hexp

theorem scaledEstimatorLiteral_not_exAnteBounded :
    ¬ ∀ (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : ExAnteEstimator 2 2)
        (G : PMF (Fin 2 × Fin 2) → ℝ),
      IsExAnteBoundedUnbiased E 4 G →
        IsRandExAnteBoundedUnbiased
          (scaledEstimatorLiteral α hα0 hα1 E) (1 + α * (4 - 1)) G := by
  intro hall
  exact scaledEstimatorLiteral_not_unbiased fun α hα0 hα1 E G hE F ↦
    ((isRandExAnteBoundedUnbiased_iff _ _ _).mp (hall α hα0 hα1 E G hE) F).2.2.1

/-- Repaired `(α, k)`-scaled estimator (`Definition 43`, matching `arxiv-main.tex:849-851` and
`Proposition 44`): runs `E` scaled by `1 / α` with probability `α`, and takes `1` sample with
output `0` with probability `1 - α`. -/
def scaledEstimator {n m : ℕ} (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (E : ExAnteEstimator n m) : RandExAnteEstimator n m Bool :=
  RandExAnteEstimator.mixBool α hα0.le hα1
    (scalePayoffEstimator (1 / α) E) (zeroOneSampleEstimator n m)

theorem randExAnteExpectation_scaledEstimator {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) (hint : Integrable E.eval (iidStreamMeasure F)) :
    randExAnteExpectation (scaledEstimator α hα0 hα1 E) F = exAnteExpectation E F := by
  rw [scaledEstimator, randExAnteExpectation_mixBool α hα0.le hα1
      (scalePayoffEstimator (1 / α) E) (zeroOneSampleEstimator n m) F
      (by rw [scalePayoffEstimator_eval]; exact hint.const_mul (1 / α))
      (by rw [zeroOneSampleEstimator_eval]; exact integrable_const 0),
    exAnteExpectation_scalePayoffEstimator, exAnteExpectation_zeroOneSampleEstimator]
  have hα_ne : α ≠ 0 := hα0.ne'
  field_simp [hα_ne]
  ring

theorem randExAnteExpectedSamples_scaledEstimator {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F)) :
    randExAnteExpectedSamples (scaledEstimator α hα0 hα1 E) F =
      1 + α * (exAnteExpectedSamples E F - 1) := by
  rw [scaledEstimator, randExAnteExpectedSamples_mixBool α hα0.le hα1
      (scalePayoffEstimator (1 / α) E) (zeroOneSampleEstimator n m) F
      (by rw [scalePayoffEstimator_stoppingTime]; exact hint)
      (by rw [zeroOneSampleEstimator_stoppingTime]; exact integrable_const ((1 : ℕ) : ℝ)),
    exAnteExpectedSamples_scalePayoffEstimator, exAnteExpectedSamples_zeroOneSampleEstimator]
  ring

theorem isRandExAnteBoundedUnbiased_scaledEstimator {n m : ℕ}
    {α k : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {E : ExAnteEstimator n m}
    {G : PMF (Fin n × Fin m) → ℝ} (hE : IsExAnteBoundedUnbiased E k G) :
    IsRandExAnteBoundedUnbiased (scaledEstimator α hα0 hα1 E) (1 + α * (k - 1)) G := by
  rw [isRandExAnteBoundedUnbiased_iff]
  intro F
  rcases (isExAnteBoundedUnbiased_iff E k G).mp hE F with ⟨heval, hstop, hexp, hsamp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact integrable_eval_mixBool α hα0.le hα1
      (scalePayoffEstimator (1 / α) E) (zeroOneSampleEstimator n m) F
      (by rw [scalePayoffEstimator_eval]; exact heval.const_mul (1 / α))
      (by rw [zeroOneSampleEstimator_eval]; exact integrable_const 0)
  · exact integrable_stop_mixBool α hα0.le hα1
      (scalePayoffEstimator (1 / α) E) (zeroOneSampleEstimator n m) F
      (by rw [scalePayoffEstimator_stoppingTime]; exact hstop)
      (by rw [zeroOneSampleEstimator_stoppingTime]; exact integrable_const ((1 : ℕ) : ℝ))
  · rw [randExAnteExpectation_scaledEstimator α hα0 hα1 E F heval, hexp]
  · rw [randExAnteExpectedSamples_scaledEstimator α hα0 hα1 E F hstop]
    have hle : α * (exAnteExpectedSamples E F - 1) ≤ α * (k - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hsamp 1) hα0.le
    linarith only [hle]

theorem randExAnteExpectedSamples_scaledEstimator_eq_of_exact {n m : ℕ}
    {α k : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {E : ExAnteEstimator n m}
    {G : PMF (Fin n × Fin m) → ℝ} (hE : IsExactExAnteBoundedUnbiased E k G)
    (F : PMF (Fin n × Fin m)) :
    randExAnteExpectedSamples (scaledEstimator α hα0 hα1 E) F = 1 + α * (k - 1) := by
  rcases (isExactExAnteBoundedUnbiased_iff E k G).mp hE F with ⟨_, hstop, _, hsamp⟩
  rw [randExAnteExpectedSamples_scaledEstimator α hα0 hα1 E F hstop, hsamp]

/-- Proposition: scaling an unbiased estimator `E` by
`1 / α` with probability `α` (and outputting `0` after `1` sample with probability `1 - α`)
yields variance `((1 - α) / α) * E[E^2] + Var(E)`. -/
theorem randExAnteVariance_scaledEstimator {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h1 : Integrable E.eval (iidStreamMeasure F))
    (h2 : Integrable (fun ω ↦ (E.eval ω) ^ 2) (iidStreamMeasure F)) :
    randExAnteVariance (scaledEstimator α hα0 hα1 E) F =
      ((1 - α) / α) * (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) +
        exAnteVariance E F := by
  set μ : ℝ := exAnteExpectation E F
  have hμ : (∫ ω, E.eval ω ∂iidStreamMeasure F) = μ := (exAnteExpectation_def E F).symm
  have hmean :
      randExAnteExpectation (RandExAnteEstimator.mixBool α hα0.le hα1
        (scalePayoffEstimator (1 / α) E) (zeroOneSampleEstimator n m)) F = μ :=
    randExAnteExpectation_scaledEstimator α hα0 hα1 E F h1
  have hint1 :
      Integrable (fun ω ↦ ((scalePayoffEstimator (1 / α) E).eval ω - μ) ^ 2)
        (iidStreamMeasure F) := by
    have heq :
        (fun ω ↦ ((scalePayoffEstimator (1 / α) E).eval ω - μ) ^ 2) =
          fun ω ↦ (1 / α) ^ 2 * (E.eval ω) ^ 2 - 2 * (1 / α) * μ * E.eval ω + μ ^ 2 := by
      ext ω
      rw [scalePayoffEstimator_eval]
      ring
    rw [heq]
    exact ((h2.const_mul ((1 / α) ^ 2)).sub (h1.const_mul (2 * (1 / α) * μ))).add
      (integrable_const _)
  have hint2 :
      Integrable (fun ω ↦ ((zeroOneSampleEstimator n m).eval ω - μ) ^ 2)
        (iidStreamMeasure F) := by
    rw [zeroOneSampleEstimator_eval]
    exact integrable_const _
  rw [scaledEstimator, randExAnteVariance_mixBool α hα0.le hα1
      (scalePayoffEstimator (1 / α) E) (zeroOneSampleEstimator n m) F
      (by rwa [hmean]) (by rwa [hmean]), hmean]
  have hi1 :
      (∫ ω, ((scalePayoffEstimator (1 / α) E).eval ω - μ) ^ 2 ∂iidStreamMeasure F) =
        (1 / α) ^ 2 * (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) -
          2 * (1 / α) * μ ^ 2 + μ ^ 2 := by
    have heq :
        (fun ω ↦ ((scalePayoffEstimator (1 / α) E).eval ω - μ) ^ 2) =
          fun ω ↦ ((1 / α) ^ 2 * (E.eval ω) ^ 2 - 2 * (1 / α) * μ * E.eval ω) + μ ^ 2 := by
      ext ω
      rw [scalePayoffEstimator_eval]
      ring
    rw [heq,
      integral_add (f := fun ω ↦ (1 / α) ^ 2 * (E.eval ω) ^ 2 - 2 * (1 / α) * μ * E.eval ω)
        (g := fun _ ↦ μ ^ 2)
        ((h2.const_mul ((1 / α) ^ 2)).sub (h1.const_mul (2 * (1 / α) * μ)))
        (integrable_const _),
      integral_sub (f := fun ω ↦ (1 / α) ^ 2 * (E.eval ω) ^ 2)
        (g := fun ω ↦ 2 * (1 / α) * μ * E.eval ω)
        (h2.const_mul ((1 / α) ^ 2)) (h1.const_mul (2 * (1 / α) * μ)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hμ]
    ring
  have hi2 :
      (∫ ω, ((zeroOneSampleEstimator n m).eval ω - μ) ^ 2 ∂iidStreamMeasure F) = μ ^ 2 := by
    rw [zeroOneSampleEstimator_eval]
    simp
  rw [hi1, hi2, exAnteVariance_eq_sub_sq E F h1 h2]
  change α * ((1 / α) ^ 2 * (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) -
      2 * (1 / α) * μ ^ 2 + μ ^ 2) + (1 - α) * μ ^ 2 =
    ((1 - α) / α) * (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) +
      ((∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) - μ ^ 2)
  have hα_ne : α ≠ 0 := hα0.ne'
  field_simp [hα_ne]
  ring

end ScalingEstimators

end

end Papers.arxiv_2608_16838
