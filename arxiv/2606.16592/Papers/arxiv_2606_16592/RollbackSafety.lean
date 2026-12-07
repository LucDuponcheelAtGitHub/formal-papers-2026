module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Closure-Preserving
   Rate-Distortion for Reversible Logging", arXiv:2606.16592 (v2),
   https://arxiv.org/abs/2606.16592v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16592.SemanticRD

import PaperLib.InformationTheory.ChannelCapacity.Converse
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rollback Safety via Semantic Rate--Distortion

This module formalizes Section 4 of Jianfeng Xu's preprint
*"Closure-Preserving Rate--Distortion for Reversible Logging"* (`arXiv:2606.16592v2`) in Lean with
standard Lean axioms:

1. **Rollback safety induced by closure-preserving fidelity**:
   the single-symbol edited log `editedLog`, rollback and closure violation indicators
   `rbViolIndicator` and `closureViolIndicator`, exact expected-violation bridges, closure-to-
   rollback dominance (`rbViolIndicator_le_closureViolIndicator`,
   `expectedDist_rbViolIndicator_le_closureViolIndicator`), the cardinality-scaled closure
   distortion bound under admissibility (`closureViolIndicator_le_card_mul_semanticDist`,
   `expectedDist_closureViolIndicator_le_card_mul`), perfect rollback-observable preservation at
   zero semantic distortion (`perfect_rb_observable_from_Rsem`, `perfect_rb_judgments_of_adequate`),
   and the conservative approximate rollback-safety design rule (`approx_rb_safety_from_Rsem`).
2. **Rollback-task loss and rollback-task rate--distortion**:
   symmetric-difference rollback-task loss `rbTaskLoss`, boundedness and tight violation bridges
   (`rbTaskLoss_range`, `expectedDist_rbViolIndicator_le_rbTaskLoss`), the rollback-task
   rate--distortion function `rbRateDistortion`, invisibility of redundant facts under admissibility
   (`rbTaskLoss_redundant_eq_zero`), the core rollback-task rate--distortion function
   `rbCoreRateDistortion`, exact core factorization (`rbRateDistortion_factorization`), and the
   zero-rate threshold (`rbRateDistortion_eq_zero_of_mul_card_le`).
3. **Perfect rollback hypergraph law and comparison**:
   zero-loss reconstruction sets `rbZeroSet`, the rollback confusability hypergraph
   `rbConfusabilityHypergraph` and witness hyperedges `rbWitnessHyperedge`, the zero-loss
   hypergraph entropy law (`rbRateDistortion_zero`), hypergraph entropy monotonicity under
   arbitrary family enlargement (`rateDistortion_membershipDist_zero_le_of_subset`, specialized to
   independent sets as `hypergraphEntropy_le_of_indep_subset`), comparison against
   semantic rate--distortion (`rbRateDistortion_zero_le_semanticRateDistortion_zero`), and equality
   when rollback-equivalence matches full closure equivalence or `Qrb = Finset.univ`
   (`rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_equiv`,
   `rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_query_eq_univ`).
4. **Intended-domain non-vacuity witness (`RevAtom (Fin 2)`)**:
   strict separation `rbRateDistortion = 0 < 2 / 3 = semanticRateDistortion` under the strict
   query set `blockedQuerySet (Fin 2)`, contrasted with equality `2 / 3` when `Qrb = Finset.univ`
   (`rb_safety_witness_fin2`).

## Main declarations

- `Papers.arxiv_2606_16592.editedLog`, `Papers.arxiv_2606_16592.rbViolIndicator`,
  `Papers.arxiv_2606_16592.closureViolIndicator`,
  `Papers.arxiv_2606_16592.expectedDist_rbViolIndicator`,
  `Papers.arxiv_2606_16592.expectedDist_closureViolIndicator`
- `Papers.arxiv_2606_16592.rbViolIndicator_le_closureViolIndicator`,
  `Papers.arxiv_2606_16592.expectedDist_rbViolIndicator_le_closureViolIndicator`,
  `Papers.arxiv_2606_16592.closureViolIndicator_le_card_mul_semanticDist`,
  `Papers.arxiv_2606_16592.expectedDist_closureViolIndicator_le_card_mul`
- `Papers.arxiv_2606_16592.perfect_rb_observable_from_Rsem`,
  `Papers.arxiv_2606_16592.perfect_rb_judgments_of_adequate`,
  `Papers.arxiv_2606_16592.approx_rb_safety_from_Rsem`
- `Papers.arxiv_2606_16592.rbTaskLoss`, `Papers.arxiv_2606_16592.rbTaskLoss_range`,
  `Papers.arxiv_2606_16592.expectedDist_rbViolIndicator_le_rbTaskLoss`,
  `Papers.arxiv_2606_16592.rbRateDistortion`,
  `Papers.arxiv_2606_16592.rbTaskLoss_redundant_eq_zero`,
  `Papers.arxiv_2606_16592.rbCoreRateDistortion`,
  `Papers.arxiv_2606_16592.rbRateDistortion_factorization`,
  `Papers.arxiv_2606_16592.rbRateDistortion_eq_zero_of_mul_card_le`
- `Papers.arxiv_2606_16592.rbZeroSet`, `Papers.arxiv_2606_16592.rbConfusabilityHypergraph`,
  `Papers.arxiv_2606_16592.rbWitnessHyperedge`,
  `Papers.arxiv_2606_16592.rbRateDistortion_zero`,
  `Papers.arxiv_2606_16592.expectedDist_membershipDist_le_zero_iff_forall`,
  `Papers.arxiv_2606_16592.rateDistortion_membershipDist_zero_le_of_subset`,
  `Papers.arxiv_2606_16592.hypergraphEntropy_le_of_indep_subset`,
  `Papers.arxiv_2606_16592.rbRateDistortion_zero_le_semanticRateDistortion_zero`,
  `Papers.arxiv_2606_16592.rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_equiv`,
  `Papers.arxiv_2606_16592.rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_query_eq_univ`
- `Papers.arxiv_2606_16592.rb_safety_witness_fin2`

## Source correspondence

Corresponds to `main.tex`, Section `\label{sec:rb}`
(`arXiv:2606.16592v2`):

- `\label{def:viol-indic}`: `editedLog`, `rbViolIndicator`, `closureViolIndicator`,
  `expectedDist_rbViolIndicator`, `expectedDist_closureViolIndicator`
- `\label{lem:closure-implies-rb}`: `rbViolIndicator_le_closureViolIndicator`,
  `expectedDist_rbViolIndicator_le_closureViolIndicator`
- `\label{lem:dCn-to-violCn}`: `closureViolIndicator_le_card_mul_semanticDist`,
  `expectedDist_closureViolIndicator_le_card_mul`
- `\label{thm:perfect-rb-observable-from-Rsem}`: `perfect_rb_observable_from_Rsem`,
  `perfect_rb_judgments_of_adequate`
- `\label{cor:approx-rb-safety-from-Rsem}`: `approx_rb_safety_from_Rsem`
- `\label{def:rb-loss}`: `rbTaskLoss`
- `\label{lem:rb-loss-range}`: `rbTaskLoss_range`, `expectedDist_rbViolIndicator_le_rbTaskLoss`
- `\label{def:Rrb}`: `rbRateDistortion`
- `\label{lem:rb-loss-redundant}`: `rbTaskLoss_redundant_eq_zero`
- `\label{def:Rrb-core}`: `rbCoreRateDistortion`
- `\label{thm:Rrb-factorization}`: `rbRateDistortion_factorization`,
  `rbRateDistortion_eq_zero_of_mul_card_le`
- `\label{def:rb-zero-set}`: `rbZeroSet`
- `\label{def:gamma0-rb}`: `rbConfusabilityHypergraph`, `rbWitnessHyperedge`,
  `mem_indepFinsets_rbConfusabilityHypergraph_iff`
- `\label{thm:rb-zero-hypergraph}`: `rbRateDistortion_zero`
- `\label{lem:hypergraph-entropy-monotone}`: `rateDistortion_membershipDist_zero_le_of_subset`,
  `hypergraphEntropy_le_of_indep_subset`
- `\label{prop:rb-vs-sem-zero}`: `rbRateDistortion_zero_le_semanticRateDistortion_zero`,
  `rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_equiv`,
  `rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_query_eq_univ`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Hypergraph

namespace Papers.arxiv_2606_16592

/-! ### 1. Edited Logs, Violation Indicators, and Closure-to-Rollback Bounds -/

section IndicatorsAndBounds

variable {𝕊 : Type*} [DecidableEq 𝕊]

private lemma expectedDist_eq_zero_iff_of_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    {p : PMF X} {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {W : InformationTheory.DiscreteChannel X Y} :
    InformationTheory.expectedDistortion p W d = 0 ↔
      ∀ x y, p x ≠ 0 → W x y ≠ 0 → d x y = 0 := by
  have hnn (x : X) (y : Y) : 0 ≤ (p x).toReal * (W x y).toReal * d x y :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd x y)
  rw [InformationTheory.expectedDistortion_def,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn _ y]
  constructor
  · intro h x y hpx hwy
    have h0 := h x (Finset.mem_univ x) y (Finset.mem_univ y)
    exact (mul_eq_zero.mp h0).resolve_left
      (mul_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
        (ENNReal.toReal_pos hwy ((W x).apply_ne_top y))).ne'
  · intro h x _ y _
    by_cases hpx : p x = 0
    · simp [hpx]
    · by_cases hwy : W x y = 0
      · simp [hwy]
      · simp [h x y hpx hwy]

/-- Single-symbol edited log `(S₀ \ {s}) ∪ {s'}` produced by replacing `s : ↥S₀` with `s' : ↥hatS`.
-/
def editedLog (S₀ : Finset 𝕊) {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) : Finset 𝕊 :=
  editReplace S₀ s.1 s'.1

/-- Definitional unfolding of `editedLog`. -/
theorem editedLog_def (S₀ : Finset 𝕊) {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    editedLog S₀ s s' = editReplace S₀ s.1 s'.1 :=
  rfl

/-- Expansion of `editedLog` as `insert s'.1 (S₀.erase s.1)`. -/
@[simp]
theorem editedLog_eq (S₀ : Finset 𝕊) {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    editedLog S₀ s s' = insert s'.1 (S₀.erase s.1) :=
  rfl

/-- Membership characterization for `editedLog`. -/
theorem mem_editedLog_iff {S₀ hatS : Finset 𝕊} {s : ↥S₀} {s' : ↥hatS} {x : 𝕊} :
    x ∈ editedLog S₀ s s' ↔ x = s'.1 ∨ (x ≠ s.1 ∧ x ∈ S₀) :=
  mem_editReplace_iff

/-- Rollback violation indicator comparing `rbCapability cn Qrb (editedLog S₀ s s')` with
`rbCapability cn Qrb S₀`. -/
def rbViolIndicator (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) : ℝ :=
  if rbCapability cn Qrb (editedLog S₀ s s') = rbCapability cn Qrb S₀ then 0 else 1

/-- Definitional unfolding of `rbViolIndicator`. -/
theorem rbViolIndicator_def (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊)
    {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    rbViolIndicator cn Qrb S₀ s s' =
      if rbCapability cn Qrb (editedLog S₀ s s') = rbCapability cn Qrb S₀ then 0 else 1 :=
  rfl

/-- `rbViolIndicator` is nonnegative. -/
theorem rbViolIndicator_nonneg (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊)
    {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    0 ≤ rbViolIndicator cn Qrb S₀ s s' := by
  rw [rbViolIndicator_def]
  split_ifs <;> norm_num

/-- `rbViolIndicator` is bounded above by `1`. -/
theorem rbViolIndicator_le_one (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊)
    {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    rbViolIndicator cn Qrb S₀ s s' ≤ 1 := by
  rw [rbViolIndicator_def]
  split_ifs <;> norm_num

/-- `rbViolIndicator` vanishes iff the edited log preserves `rbCapability cn Qrb`. -/
theorem rbViolIndicator_eq_zero_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : ↥hatS} :
    rbViolIndicator cn Qrb S₀ s s' = 0 ↔
      rbCapability cn Qrb (editedLog S₀ s s') = rbCapability cn Qrb S₀ := by
  rw [rbViolIndicator_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

/-- `rbViolIndicator` vanishes iff the edited log is rollback-equivalent to `S₀`. -/
theorem rbViolIndicator_eq_zero_iff_rollbackEquiv {cn : ClosureOperator (Finset 𝕊)}
    {Qrb S₀ hatS : Finset 𝕊} {s : ↥S₀} {s' : ↥hatS} :
    rbViolIndicator cn Qrb S₀ s s' = 0 ↔ RollbackEquiv cn Qrb (editedLog S₀ s s') S₀ :=
  rbViolIndicator_eq_zero_iff.trans rollbackEquiv_iff.symm

/-- `rbViolIndicator` equals `1` iff the edited log alters `rbCapability cn Qrb`. -/
theorem rbViolIndicator_eq_one_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : ↥hatS} :
    rbViolIndicator cn Qrb S₀ s s' = 1 ↔
      rbCapability cn Qrb (editedLog S₀ s s') ≠ rbCapability cn Qrb S₀ := by
  rw [rbViolIndicator_def]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Expected rollback violation indicator equals the probability of a rollback capability mismatch
under `P₀ ⋉ W`. -/
theorem expectedDist_rbViolIndicator {S₀ hatS : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) =
      ∑ s : ↥S₀, ∑ s' : ↥hatS,
        if rbCapability cn Qrb (editedLog S₀ s s') ≠ rbCapability cn Qrb S₀ then
          (P₀ s).toReal * (W s s').toReal
        else 0 := by
  rw [InformationTheory.expectedDistortion_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [rbViolIndicator_def]
  by_cases h : rbCapability cn Qrb (editedLog S₀ s s') = rbCapability cn Qrb S₀
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, mul_zero]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, mul_one]

/-- Expected rollback violation vanishes iff every positive-probability edit is rollback-equivalent
to `S₀`. -/
theorem expectedDist_rbViolIndicator_eq_zero_iff {S₀ hatS : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) = 0 ↔
      ∀ s s', P₀ s ≠ 0 → W s s' ≠ 0 → RollbackEquiv cn Qrb (editedLog S₀ s s') S₀ := by
  rw [expectedDist_eq_zero_iff_of_nonneg (fun s s' ↦ rbViolIndicator_nonneg cn Qrb S₀ s s')]
  refine forall₄_congr fun s s' _ _ ↦ ?_
  exact rbViolIndicator_eq_zero_iff_rollbackEquiv

/-- Closure violation indicator `1[cn (editedLog S₀ s s') ≠ cn S₀]`. -/
def closureViolIndicator (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) : ℝ :=
  if cn (editedLog S₀ s s') = cn S₀ then 0 else 1

/-- Definitional unfolding of `closureViolIndicator`. -/
theorem closureViolIndicator_def (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊)
    {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    closureViolIndicator cn S₀ s s' = if cn (editedLog S₀ s s') = cn S₀ then 0 else 1 :=
  rfl

/-- `closureViolIndicator` is nonnegative. -/
theorem closureViolIndicator_nonneg (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊)
    {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    0 ≤ closureViolIndicator cn S₀ s s' := by
  rw [closureViolIndicator_def]
  split_ifs <;> norm_num

/-- `closureViolIndicator` is bounded above by `1`. -/
theorem closureViolIndicator_le_one (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊)
    {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    closureViolIndicator cn S₀ s s' ≤ 1 := by
  rw [closureViolIndicator_def]
  split_ifs <;> norm_num

/-- `closureViolIndicator` vanishes iff the edited log preserves the closure `cn S₀`. -/
theorem closureViolIndicator_eq_zero_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : ↥hatS} :
    closureViolIndicator cn S₀ s s' = 0 ↔ cn (editedLog S₀ s s') = cn S₀ := by
  rw [closureViolIndicator_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

/-- `closureViolIndicator` equals `1` iff the edited log alters the closure `cn S₀`. -/
theorem closureViolIndicator_eq_one_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : ↥hatS} :
    closureViolIndicator cn S₀ s s' = 1 ↔ cn (editedLog S₀ s s') ≠ cn S₀ := by
  rw [closureViolIndicator_def]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Expected closure violation indicator equals the probability of a closure mismatch under
`P₀ ⋉ W`. -/
theorem expectedDist_closureViolIndicator {S₀ hatS : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (closureViolIndicator cn S₀) =
      ∑ s : ↥S₀, ∑ s' : ↥hatS,
        if cn (editedLog S₀ s s') ≠ cn S₀ then (P₀ s).toReal * (W s s').toReal else 0 := by
  rw [InformationTheory.expectedDistortion_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [closureViolIndicator_def]
  by_cases h : cn (editedLog S₀ s s') = cn S₀
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, mul_zero]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, mul_one]

/-- Pointwise dominance: `rbViolIndicator` is bounded above by `closureViolIndicator`. -/
theorem rbViolIndicator_le_closureViolIndicator (cn : ClosureOperator (Finset 𝕊))
    (Qrb S₀ : Finset 𝕊) {hatS : Finset 𝕊} (s : ↥S₀) (s' : ↥hatS) :
    rbViolIndicator cn Qrb S₀ s s' ≤ closureViolIndicator cn S₀ s s' := by
  by_cases heq : cn (editedLog S₀ s s') = cn S₀
  · have hrb : rbCapability cn Qrb (editedLog S₀ s s') = rbCapability cn Qrb S₀ :=
      (rollbackEquiv_iff.mp (rollbackEquiv_of_closure_eq cn Qrb heq))
    rw [rbViolIndicator_eq_zero_iff.mpr hrb, closureViolIndicator_eq_zero_iff.mpr heq]
  · rw [closureViolIndicator_eq_one_iff.mpr heq]
    exact rbViolIndicator_le_one cn Qrb S₀ s s'

/-- Expected rollback violation probability is bounded above by expected closure violation
probability. -/
theorem expectedDist_rbViolIndicator_le_closureViolIndicator {S₀ hatS : Finset 𝕊}
    (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) ≤
      InformationTheory.expectedDistortion P₀ W (closureViolIndicator cn S₀) := by
  rw [InformationTheory.expectedDistortion_def, InformationTheory.expectedDistortion_def]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (rbViolIndicator_le_closureViolIndicator cn Qrb S₀ s s')
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Pointwise distortion-to-closure-violation bound under admissibility:
`closureViolIndicator cn S₀ s s' ≤ (cn S₀).card * semanticDist cn S₀ s s'`. -/
theorem closureViolIndicator_le_card_mul_semanticDist {cn : ClosureOperator (Finset 𝕊)}
    {S₀ hatS : Finset 𝕊} (hAdm : IsAdmissible cn S₀ hatS) (s : ↥S₀) (s' : ↥hatS) :
    closureViolIndicator cn S₀ s s' ≤ ((cn S₀).card : ℝ) * semanticDist cn S₀ s s' := by
  rw [closureViolIndicator_def, editedLog_def, semanticDist_def]
  have hsub : cn (editReplace S₀ s.1 s'.1) ⊆ cn S₀ :=
    cn.closure_min (Finset.insert_subset (hAdm.2 s'.2)
      ((Finset.erase_subset s.1 S₀).trans (cn.le_closure S₀))) (cn.isClosed_closure S₀)
  by_cases heq : cn (editReplace S₀ s.1 s'.1) = cn S₀
  · simp [heq, mul_nonneg, semanticDist_nonneg, ← semanticDist_def]
  · simp only [heq, ↓reduceIte, semanticFidelity_def]
    have hss : cn (editReplace S₀ s.1 s'.1) ⊂ cn S₀ := ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
    have hcardLt : (cn (editReplace S₀ s.1 s'.1)).card < (cn S₀).card := Finset.card_lt_card hss
    have hUnion : cn S₀ ∪ cn (editReplace S₀ s.1 s'.1) = cn S₀ := Finset.union_eq_left.mpr hsub
    have hInter : cn S₀ ∩ cn (editReplace S₀ s.1 s'.1) = cn (editReplace S₀ s.1 s'.1) :=
      Finset.inter_eq_right.mpr hsub
    have hSpos : (cn S₀).card ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hcardLt)
    rw [hUnion, hInter]; simp only [hSpos, ↓reduceIte]
    have hSposR : (0 : ℝ) < (cn S₀).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSpos)
    have hdiff : (1 : ℝ) ≤ ((cn S₀).card : ℝ) - ((cn (editReplace S₀ s.1 s'.1)).card : ℝ) := by
      have hcast : ((cn (editReplace S₀ s.1 s'.1)).card : ℝ) + 1 ≤ (cn S₀).card := by
        exact_mod_cast (hcardLt : (cn (editReplace S₀ s.1 s'.1)).card + 1 ≤ (cn S₀).card)
      linarith
    calc (1 : ℝ) ≤ ((cn S₀).card : ℝ) - ((cn (editReplace S₀ s.1 s'.1)).card : ℝ) := hdiff
      _ = ((cn S₀).card : ℝ) * (1 - ((cn (editReplace S₀ s.1 s'.1)).card : ℝ) / (cn S₀).card) := by
          field_simp [hSposR.ne']

/-- Expected closure violation probability is bounded above by `(cn S₀).card` times the expected
semantic distortion under admissibility. -/
theorem expectedDist_closureViolIndicator_le_card_mul {S₀ hatS : Finset 𝕊} (P₀ : PMF ↥S₀)
    {cn : ClosureOperator (Finset 𝕊)} (hAdm : IsAdmissible cn S₀ hatS)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (closureViolIndicator cn S₀) ≤
      ((cn S₀).card : ℝ) * InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) := by
  rw [InformationTheory.expectedDistortion_def, InformationTheory.expectedDistortion_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s' _ ↦ ?_
  calc
    (P₀ s).toReal * (W s s').toReal * closureViolIndicator cn S₀ s s'
      ≤ (P₀ s).toReal * (W s s').toReal * (((cn S₀).card : ℝ) * semanticDist cn S₀ s s') :=
        mul_le_mul_of_nonneg_left (closureViolIndicator_le_card_mul_semanticDist hAdm s s')
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = ((cn S₀).card : ℝ) * ((P₀ s).toReal * (W s s').toReal * semanticDist cn S₀ s s') := by
        ring

/-- Expected rollback violation probability is bounded above by `(cn S₀).card` times the expected
semantic distortion under admissibility. -/
theorem expectedDist_rbViolIndicator_le_card_mul {S₀ hatS : Finset 𝕊} (P₀ : PMF ↥S₀)
    {cn : ClosureOperator (Finset 𝕊)} (Qrb : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) ≤
      ((cn S₀).card : ℝ) * InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) :=
  (expectedDist_rbViolIndicator_le_closureViolIndicator P₀ cn Qrb W).trans
    (expectedDist_closureViolIndicator_le_card_mul P₀ hAdm W)

/-- Under rollback adequacy, zero expected semantic distortion guarantees almost-sure preservation
of target rollback judgments. -/
theorem perfect_rb_judgments_of_adequate {S₀ hatS : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS)
    (hW : InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) = 0)
    {J : Type*} {judgments : Finset 𝕊 → J} (hAdeq : IsRbAdequate cn Qrb judgments)
    {s : ↥S₀} {s' : ↥hatS} (hs : P₀ s ≠ 0) (hs' : W s s' ≠ 0) :
    judgments (editedLog S₀ s s') = judgments S₀ := by
  have hd0 : semanticDist cn S₀ s s' = 0 :=
    (expectedDist_eq_zero_iff_of_nonneg (fun a b ↦ semanticDist_nonneg cn S₀ a b)).mp hW
      s s' hs hs'
  have hcl : cn (editedLog S₀ s s') = cn S₀ := by
    rw [editedLog_def]
    exact (semanticDist_eq_zero_iff.mp hd0).symm
  exact hAdeq.eq_of_rollbackEquiv (rollbackEquiv_of_closure_eq cn Qrb hcl)

end IndicatorsAndBounds

/-! ### 2. Rollback-Safety Guarantees from Semantic Rate--Distortion -/

section RollbackSafetyGuarantees

variable {𝕊 : Type*} [LinearOrder 𝕊]

/-- **Perfect rollback-observable preservation via zero semantic distortion**: under
`IsAdmissible cn S₀ hatS`, any channel achieving zero expected semantic distortion achieves zero
expected rollback violation and almost-sure rollback-equivalence (and hence preserves every
`Qrb`-adequate judgment map almost surely), while the optimal zero-distortion rate equals
`semanticRateDistortion P₀ cn hatS 0` given by the hypergraph entropy law. -/
theorem perfect_rb_observable_from_Rsem {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS) :
    (∀ W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS,
      InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) = 0 →
      InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) = 0 ∧
        (∀ s s', P₀ s ≠ 0 → W s s' ≠ 0 → RollbackEquiv cn Qrb (editedLog S₀ s s') S₀) ∧
        (∀ {J : Type*} {judgments : Finset 𝕊 → J}, IsRbAdequate cn Qrb judgments →
          ∀ s s', P₀ s ≠ 0 → W s s' ≠ 0 → judgments (editedLog S₀ s s') = judgments S₀)) ∧
      semanticRateDistortion P₀ cn hatS 0 =
        if hPA : coreMass P₀ cn = 0 then 0
        else coreMass P₀ cn *
          InformationTheory.hypergraphEntropy (semanticConfusabilityHypergraph cn S₀ hatS)
            (coreDist P₀ cn hPA) := by
  refine ⟨fun W hW ↦ ?_, semanticRateDistortion_zero P₀ cn hatS hAdm⟩
  have hrb0 : InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) = 0 := by
    refine le_antisymm ?_
      (InformationTheory.expectedDistortion_nonneg P₀ W
        (fun s s' ↦ rbViolIndicator_nonneg cn Qrb S₀ s s'))
    calc
      InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀)
        ≤ ((cn S₀).card : ℝ) * InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) :=
          expectedDist_rbViolIndicator_le_card_mul P₀ Qrb hAdm W
      _ = 0 := by rw [hW, mul_zero]
  have hEq : ∀ s s', P₀ s ≠ 0 → W s s' ≠ 0 → RollbackEquiv cn Qrb (editedLog S₀ s s') S₀ :=
    (expectedDist_rbViolIndicator_eq_zero_iff P₀ cn Qrb W).mp hrb0
  refine ⟨hrb0, hEq, fun hAdeq s s' hs hs' ↦ hAdeq.eq_of_rollbackEquiv (hEq s s' hs hs')⟩

/-- **Conservative approximate rollback-safety design rule**: under `IsAdmissible cn S₀ hatS`,
expected semantic distortion `≤ D` bounds expected rollback violation by `(cn S₀).card * D`; for
any budget `ε ≥ 0`, imposing `D ≤ ε / (cn S₀).card` ensures expected rollback violation `≤ ε` and
gives the core-factored semantic rate lower bound `semanticRateDistortion P₀ cn hatS
(ε / (cn S₀).card) ≤ ENNReal.ofReal (channelMutualInfo P₀ W)`. -/
theorem approx_rb_safety_from_Rsem {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS) :
    (∀ (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) (D : ℝ),
      InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) ≤ D →
      InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) ≤
        ((cn S₀).card : ℝ) * D) ∧
    (∀ (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) {D ε : ℝ},
      0 ≤ ε →
      InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) ≤ D →
      D ≤ ε / ((cn S₀).card : ℝ) →
      InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) ≤ ε ∧
        semanticRateDistortion P₀ cn hatS (ε / ((cn S₀).card : ℝ)) ≤
          ENNReal.ofReal (InformationTheory.channelMutualInfo P₀ W) ∧
        semanticRateDistortion P₀ cn hatS (ε / ((cn S₀).card : ℝ)) =
          if hPA : coreMass P₀ cn = 0 then 0
          else coreMass P₀ cn *
            semanticCoreRateDistortion P₀ cn hatS hPA
              (min ((ε / ((cn S₀).card : ℝ)) / (coreMass P₀ cn).toReal) 1)) := by
  have hpart1 : ∀ (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) (D : ℝ),
      InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) ≤ D →
      InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) ≤
        ((cn S₀).card : ℝ) * D := fun W D hWD ↦
    (expectedDist_rbViolIndicator_le_card_mul P₀ Qrb hAdm W).trans
      (mul_le_mul_of_nonneg_left hWD (Nat.cast_nonneg _))
  refine ⟨hpart1, fun W D ε hε hWD hDε ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := hAdm.1
  have hcardPos : (0 : ℝ) < ((cn S₀).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨s₀, hAdm.2 hs₀⟩)
  have hviol : InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) ≤ ε := by
    calc
      InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀)
        ≤ ((cn S₀).card : ℝ) * D := hpart1 W D hWD
      _ ≤ ((cn S₀).card : ℝ) * (ε / ((cn S₀).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hDε hcardPos.le
      _ = ε := mul_div_cancel₀ ε hcardPos.ne'
  have hrate : semanticRateDistortion P₀ cn hatS (ε / ((cn S₀).card : ℝ)) ≤
      ENNReal.ofReal (InformationTheory.channelMutualInfo P₀ W) :=
    InformationTheory.erateDistortion_le_of_mem_rdFeasibleChannels (hWD.trans hDε)
  have hfac := semanticRateDistortion_factorization P₀ cn hatS hAdm (div_nonneg hε hcardPos.le)
  exact ⟨hviol, hrate, hfac⟩

end RollbackSafetyGuarantees

/-! ### 3. Rollback-Task Loss and Rollback-Task Rate--Distortion -/

section RollbackTaskLoss

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- Rollback-task loss counting how many rollback-relevant query atoms differ between the edited log
and the original log: `|(rbCapability cn Qrb (editedLog S₀ s s')) ∆ (rbCapability cn Qrb S₀)|`. -/
def rbTaskLoss (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) : ℝ :=
  ((symmDiff (rbCapability cn Qrb (editedLog S₀ s s')) (rbCapability cn Qrb S₀)).card : ℝ)

/-- Definitional unfolding of `rbTaskLoss`. -/
theorem rbTaskLoss_def (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) :
    rbTaskLoss cn Qrb S₀ s s' =
      ((symmDiff (rbCapability cn Qrb (editedLog S₀ s s')) (rbCapability cn Qrb S₀)).card : ℝ) :=
  rfl

/-- `rbTaskLoss` is nonnegative. -/
theorem rbTaskLoss_nonneg (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) :
    0 ≤ rbTaskLoss cn Qrb S₀ s s' :=
  Nat.cast_nonneg _

/-- `rbTaskLoss` is bounded above by `Qrb.card`. -/
theorem rbTaskLoss_le_card (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) :
    rbTaskLoss cn Qrb S₀ s s' ≤ (Qrb.card : ℝ) := by
  rw [rbTaskLoss_def]
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.symmDiff_subset_union.trans
    (Finset.union_subset (rbCapability_subset_query _ _ _) (rbCapability_subset_query _ _ _))))

/-- `rbTaskLoss` vanishes iff the edited log is rollback-equivalent to `S₀`. -/
theorem rbTaskLoss_eq_zero_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : ↥hatS} :
    rbTaskLoss cn Qrb S₀ s s' = 0 ↔ RollbackEquiv cn Qrb (editedLog S₀ s s') S₀ := by
  rw [rbTaskLoss_def, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.symmDiff_eq_empty,
    rollbackEquiv_iff]

/-- Replacing `s ∈ S₀` by itself (when `s.1 ∈ hatS`) incurs zero rollback-task loss. -/
theorem rbTaskLoss_self (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (hs : s.1 ∈ hatS) :
    rbTaskLoss cn Qrb S₀ s ⟨s.1, hs⟩ = 0 := by
  rw [rbTaskLoss_eq_zero_iff, rollbackEquiv_iff, editedLog_def, editReplace_def,
    Finset.insert_erase s.2]

/-- Range bounds and tight indicator bridge for `rbTaskLoss`:
`0 ≤ rbTaskLoss ≤ Qrb.card` and `rbViolIndicator ≤ 1[1 ≤ rbTaskLoss] ≤ rbTaskLoss`. -/
theorem rbTaskLoss_range (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊) {hatS : Finset 𝕊}
    (s : ↥S₀) (s' : ↥hatS) :
    0 ≤ rbTaskLoss cn Qrb S₀ s s' ∧
      rbTaskLoss cn Qrb S₀ s s' ≤ (Qrb.card : ℝ) ∧
      rbViolIndicator cn Qrb S₀ s s' ≤
        (if 1 ≤ rbTaskLoss cn Qrb S₀ s s' then (1 : ℝ) else 0) ∧
      (if 1 ≤ rbTaskLoss cn Qrb S₀ s s' then (1 : ℝ) else 0) ≤ rbTaskLoss cn Qrb S₀ s s' := by
  have h0 := rbTaskLoss_nonneg cn Qrb S₀ s s'
  have hle := rbTaskLoss_le_card cn Qrb S₀ s s'
  have hviol : rbViolIndicator cn Qrb S₀ s s' ≤
      (if 1 ≤ rbTaskLoss cn Qrb S₀ s s' then (1 : ℝ) else 0) := by
    by_cases heq : rbCapability cn Qrb (editedLog S₀ s s') = rbCapability cn Qrb S₀
    · rw [rbViolIndicator_eq_zero_iff.mpr heq]
      split_ifs <;> norm_num
    · have hne : (symmDiff (rbCapability cn Qrb (editedLog S₀ s s'))
          (rbCapability cn Qrb S₀)).Nonempty := Finset.symmDiff_nonempty.mpr heq
      have hge1 : 1 ≤ rbTaskLoss cn Qrb S₀ s s' := by
        rw [rbTaskLoss_def]
        exact_mod_cast hne.card_pos
      rw [rbViolIndicator_eq_one_iff.mpr heq]
      simp [hge1]
  have hind : (if 1 ≤ rbTaskLoss cn Qrb S₀ s s' then (1 : ℝ) else 0) ≤
      rbTaskLoss cn Qrb S₀ s s' := by
    split_ifs with h1
    · exact h1
    · exact h0
  exact ⟨h0, hle, hviol, hind⟩

/-- Expected rollback violation probability is bounded above by expected rollback-task loss. -/
theorem expectedDist_rbViolIndicator_le_rbTaskLoss {S₀ hatS : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (rbViolIndicator cn Qrb S₀) ≤
      InformationTheory.expectedDistortion P₀ W (rbTaskLoss cn Qrb S₀) := by
  rw [InformationTheory.expectedDistortion_def, InformationTheory.expectedDistortion_def]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
  have hr := rbTaskLoss_range cn Qrb S₀ s s'
  exact mul_le_mul_of_nonneg_left (hr.2.2.1.trans hr.2.2.2)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Rollback-task rate--distortion function `R_rb(L)` for source `P₀ : PMF ↥S₀` under `rbTaskLoss`.
-/
def rbRateDistortion {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (Qrb hatS : Finset 𝕊) (L : ℝ) : ℝ≥0∞ :=
  InformationTheory.erateDistortion P₀ (rbTaskLoss cn Qrb S₀ (hatS := hatS)) L

/-- Definitional unfolding of `rbRateDistortion`. -/
theorem rbRateDistortion_def {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (Qrb hatS : Finset 𝕊) (L : ℝ) :
    rbRateDistortion P₀ cn Qrb hatS L =
      InformationTheory.erateDistortion P₀ (rbTaskLoss cn Qrb S₀ (hatS := hatS)) L :=
  rfl

/-- `rbRateDistortion P₀ cn Qrb hatS` is antitone in the loss threshold `L`. -/
theorem rbRateDistortion_antitone {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) :
    Antitone (rbRateDistortion P₀ cn Qrb hatS) :=
  InformationTheory.erateDistortion_antitone P₀ (rbTaskLoss cn Qrb S₀ (hatS := hatS))

end RollbackTaskLoss

section RollbackCoreFactorization

variable {𝕊 : Type*} [LinearOrder 𝕊]

/-- **Redundant facts are rollback-task invisible under admissibility**: if
`IsAdmissible cn S₀ hatS`, `j.1 ∈ semanticRemainder cn S₀`, and `s' : ↥hatS`, then
`rbTaskLoss cn Qrb S₀ j s' = 0`. -/
theorem rbTaskLoss_redundant_eq_zero {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS : Finset 𝕊}
    (hAdm : IsAdmissible cn S₀ hatS) (j : ↥S₀) (hj : j.1 ∈ semanticRemainder cn S₀)
    (s' : ↥hatS) :
    rbTaskLoss cn Qrb S₀ j s' = 0 := by
  have hd0 : semanticDist cn S₀ j s' = 0 := semanticDist_redundant_eq_zero hAdm j hj s'
  have hcl : cn (editedLog S₀ j s') = cn S₀ := by
    rw [editedLog_def]
    exact (semanticDist_eq_zero_iff.mp hd0).symm
  exact rbTaskLoss_eq_zero_iff.mpr (rollbackEquiv_of_closure_eq cn Qrb hcl)

/-- Core rollback-task rate--distortion function `R_{rb, A}(λ)` for `coreDist P₀ cn hPA` evaluated
against the same reference log `S₀`. -/
def rbCoreRateDistortion {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (Qrb hatS : Finset 𝕊) (hPA : coreMass P₀ cn ≠ 0) (lam : ℝ) : ℝ≥0∞ :=
  InformationTheory.erateDistortion (coreDist P₀ cn hPA)
    (fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
      rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s')
    lam

/-- Definitional unfolding of `rbCoreRateDistortion`. -/
theorem rbCoreRateDistortion_def {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hPA : coreMass P₀ cn ≠ 0)
    (lam : ℝ) :
    rbCoreRateDistortion P₀ cn Qrb hatS hPA lam =
      InformationTheory.erateDistortion (coreDist P₀ cn hPA)
        (fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
          rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s')
        lam :=
  rfl

/-- `rbCoreRateDistortion P₀ cn Qrb hatS hPA` is antitone in the loss threshold `λ`. -/
theorem rbCoreRateDistortion_antitone {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hPA : coreMass P₀ cn ≠ 0) :
    Antitone (rbCoreRateDistortion P₀ cn Qrb hatS hPA) :=
  InformationTheory.erateDistortion_antitone (coreDist P₀ cn hPA)
    (fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
      rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s')

/-- Under admissibility, the expected rollback-task loss of any test channel is bounded above by
`(coreMass P₀ cn).toReal * (Qrb.card : ℝ)`. -/
theorem expectedDist_rbTaskLoss_le_coreMass_mul_card {S₀ hatS : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (rbTaskLoss cn Qrb S₀ (hatS := hatS)) ≤
      (coreMass P₀ cn).toReal * (Qrb.card : ℝ) := by
  rw [InformationTheory.expectedDistortion_def, toReal_coreMass,
    ← Finset.sum_sdiff (Finset.subset_univ (coreSubset cn S₀)), Finset.sum_mul]
  have hrem : ∑ s ∈ Finset.univ \ coreSubset cn S₀, ∑ s' : ↥hatS,
      (P₀ s).toReal * (W s s').toReal * rbTaskLoss cn Qrb S₀ s s' = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    have hsRem : s.1 ∈ semanticRemainder cn S₀ :=
      notMem_coreSubset_iff_mem_remainder.mp (Finset.mem_sdiff.mp hs).2
    rw [rbTaskLoss_redundant_eq_zero hAdm s hsRem s', mul_zero]
  rw [hrem, zero_add]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  calc
    ∑ s' : ↥hatS, (P₀ s).toReal * (W s s').toReal * rbTaskLoss cn Qrb S₀ s s'
      ≤ ∑ s' : ↥hatS, (P₀ s).toReal * (W s s').toReal * (Qrb.card : ℝ) := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (rbTaskLoss_le_card cn Qrb S₀ s s')
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = (P₀ s).toReal * (∑ s' : ↥hatS, (W s s').toReal) * (Qrb.card : ℝ) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (P₀ s).toReal * (Qrb.card : ℝ) := by
        rw [PMF.sum_toReal_eq_one (W s), mul_one]

/-- **Core-only factorization of `rbRateDistortion`**: under `IsAdmissible cn S₀ hatS`, for all
`L ≥ 0`, `rbRateDistortion P₀ cn Qrb hatS L` vanishes when `coreMass P₀ cn = 0` and equals
`coreMass P₀ cn * rbCoreRateDistortion P₀ cn Qrb hatS hPA (min (L / (coreMass P₀ cn).toReal)
Qrb.card)` when `coreMass P₀ cn ≠ 0`. -/
theorem rbRateDistortion_factorization {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    {L : ℝ} (hL : 0 ≤ L) :
    rbRateDistortion P₀ cn Qrb hatS L =
      if hPA : coreMass P₀ cn = 0 then 0
      else coreMass P₀ cn *
        rbCoreRateDistortion P₀ cn Qrb hatS hPA
          (min (L / (coreMass P₀ cn).toReal) (Qrb.card : ℝ)) := by
  rw [rbRateDistortion_def]
  split_ifs with hPA
  · obtain ⟨s₀, hs₀⟩ := hAdm.1
    have : Nonempty ↥hatS := ⟨⟨s₀, hs₀⟩⟩
    exact activeCore_erateDistortion_eq_zero P₀
      (coreSubset cn S₀) (rbTaskLoss cn Qrb S₀ (hatS := hatS)) L hL
      (fun s hs ↦ rbTaskLoss_redundant_eq_zero hAdm s (notMem_coreSubset_iff_mem_remainder.mp hs))
      hPA
  · have hPA' : ∑ a ∈ coreSubset cn S₀, P₀ a ≠ 0 := hPA
    rw [activeCore_erateDistortion_eq_mul P₀ (coreSubset cn S₀)
      (rbTaskLoss cn Qrb S₀ (hatS := hatS)) L (Qrb.card : ℝ)
      (fun s s' ↦ rbTaskLoss_le_card cn Qrb S₀ s s')
      (fun s hs ↦ rbTaskLoss_redundant_eq_zero hAdm s (notMem_coreSubset_iff_mem_remainder.mp hs))
      hPA']
    have hmass : ENNReal.ofReal (∑ x ∈ coreSubset cn S₀, (P₀ x).toReal) = coreMass P₀ cn := by
      rw [← toReal_coreMass P₀ cn, ENNReal.ofReal_toReal (coreMass_ne_top P₀ cn)]
    have hsum : ∑ x ∈ coreSubset cn S₀, (P₀ x).toReal = (coreMass P₀ cn).toReal :=
      (toReal_coreMass P₀ cn).symm
    rw [hmass, hsum, rbCoreRateDistortion_def, coreDist_def]
    congr 1
    exact (rateDistortion_map_equiv (coreSubsetEquiv cn S₀)
      (InformationTheory.condFinsetPMF P₀ (coreSubset cn S₀) hPA')
      (fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
        rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s')
      (min (L / (coreMass P₀ cn).toReal) (Qrb.card : ℝ))).symm

/-- Under admissibility, `rbRateDistortion P₀ cn Qrb hatS L = 0` whenever
`(coreMass P₀ cn).toReal * (Qrb.card : ℝ) ≤ L`. -/
theorem rbRateDistortion_eq_zero_of_mul_card_le {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    {L : ℝ} (hL : (coreMass P₀ cn).toReal * (Qrb.card : ℝ) ≤ L) :
    rbRateDistortion P₀ cn Qrb hatS L = 0 := by
  obtain ⟨s₀, hs₀⟩ := hAdm.1
  rw [rbRateDistortion_def]
  exact InformationTheory.erateDistortion_eq_zero_of_const_le
    ⟨⟨s₀, hs₀⟩, (expectedDist_rbTaskLoss_le_coreMass_mul_card P₀ cn Qrb hAdm _).trans hL⟩

end RollbackCoreFactorization

/-! ### 4. Perfect Rollback Hypergraph Entropy Law and Comparison -/

section RollbackZeroSet

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- Zero-loss rollback reconstruction set
`R_0^rb(s) := {s' ∈ hatS : rbTaskLoss cn Qrb S₀ s s' = 0}`. -/
def rbZeroSet (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS : Finset 𝕊) (s : ↥S₀) :
    Finset 𝕊 := by
  classical
  exact hatS.filter fun s' ↦
    ((symmDiff (rbCapability cn Qrb (editReplace S₀ s.1 s'))
      (rbCapability cn Qrb S₀)).card : ℝ) = 0

/-- Definitional unfolding of `rbZeroSet`. -/
theorem rbZeroSet_def (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS : Finset 𝕊) (s : ↥S₀)
    [DecidablePred fun s' : 𝕊 ↦
      ((symmDiff (rbCapability cn Qrb (editReplace S₀ s.1 s'))
        (rbCapability cn Qrb S₀)).card : ℝ) = 0] :
    rbZeroSet cn Qrb S₀ hatS s =
      hatS.filter fun s' ↦
        ((symmDiff (rbCapability cn Qrb (editReplace S₀ s.1 s'))
          (rbCapability cn Qrb S₀)).card : ℝ) = 0 := by
  classical
  ext s'
  simp [rbZeroSet]

/-- Membership characterization for `rbZeroSet`. -/
@[simp, grind =]
theorem mem_rbZeroSet_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS : Finset 𝕊} {s : ↥S₀}
    {s' : 𝕊} :
    s' ∈ rbZeroSet cn Qrb S₀ hatS s ↔
      s' ∈ hatS ∧
        ((symmDiff (rbCapability cn Qrb (editReplace S₀ s.1 s'))
          (rbCapability cn Qrb S₀)).card : ℝ) = 0 := by
  classical
  simp [rbZeroSet]

/-- Membership in `rbZeroSet` is equivalent to `s' ∈ hatS` and rollback-equivalence under
single-symbol replacement. -/
theorem mem_rbZeroSet_iff_rollbackEquiv {cn : ClosureOperator (Finset 𝕊)}
    {Qrb S₀ hatS : Finset 𝕊} {s : ↥S₀} {s' : 𝕊} :
    s' ∈ rbZeroSet cn Qrb S₀ hatS s ↔
      s' ∈ hatS ∧ RollbackEquiv cn Qrb (editReplace S₀ s.1 s') S₀ := by
  rw [mem_rbZeroSet_iff, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.symmDiff_eq_empty,
    rollbackEquiv_iff]

/-- `rbZeroSet cn Qrb S₀ hatS s` is a subset of `hatS`. -/
theorem rbZeroSet_subset (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS : Finset 𝕊) (s : ↥S₀) :
    rbZeroSet cn Qrb S₀ hatS s ⊆ hatS := by
  intro s' hs'
  exact (mem_rbZeroSet_iff.mp hs').1

/-- For `s' : ↥hatS`, `s'.1 ∈ rbZeroSet cn Qrb S₀ hatS s` iff `rbTaskLoss cn Qrb S₀ s s' = 0`. -/
theorem coe_mem_rbZeroSet_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : ↥hatS} :
    s'.1 ∈ rbZeroSet cn Qrb S₀ hatS s ↔ rbTaskLoss cn Qrb S₀ s s' = 0 := by
  rw [mem_rbZeroSet_iff, rbTaskLoss_def, editedLog_def]
  exact and_iff_right s'.2

/-- Every zero-distortion reconstruction lies in the zero-loss rollback reconstruction set:
`zeroDistSet cn S₀ hatS s ⊆ rbZeroSet cn Qrb S₀ hatS s`. -/
theorem zeroDistSet_subset_rbZeroSet (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS : Finset 𝕊)
    (s : ↥S₀) :
    zeroDistSet cn S₀ hatS s ⊆ rbZeroSet cn Qrb S₀ hatS s := by
  intro s' hs'
  obtain ⟨hs'_mem, hd0⟩ := mem_zeroDistSet_iff.mp hs'
  have hcl : cn (editReplace S₀ s.1 s') = cn S₀ :=
    (semanticFidelity_eq_one_iff.mp (sub_eq_zero.mp hd0).symm).symm
  exact mem_rbZeroSet_iff_rollbackEquiv.mpr ⟨hs'_mem, rollbackEquiv_of_closure_eq cn Qrb hcl⟩

end RollbackZeroSet

section HypergraphMonotone

/-- Zero expected `membershipDist F` holds iff every symbol `x ∈ supp(p)` belongs to every
family member `S : ↥F` assigned positive conditional probability by `W`. -/
theorem expectedDist_membershipDist_le_zero_iff_forall {X : Type*} [Fintype X]
    {F : Finset (Finset X)} {p : PMF X} {W : InformationTheory.DiscreteChannel X ↥F} :
    InformationTheory.expectedDistortion p W (InformationTheory.membershipDist F) ≤ 0 ↔
      ∀ x S, p x ≠ 0 → W x S ≠ 0 → x ∈ S.1 := by
  have hnn (x : X) (S : ↥F) :
      0 ≤ (p x).toReal * (W x S).toReal * InformationTheory.membershipDist F x S :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (InformationTheory.membershipDist_nonneg F x S)
  have heq :
      InformationTheory.expectedDistortion p W (InformationTheory.membershipDist F) ≤ 0 ↔
        InformationTheory.expectedDistortion p W (InformationTheory.membershipDist F) = 0 :=
    ⟨fun h ↦ le_antisymm h
      (InformationTheory.expectedDistortion_nonneg p W (InformationTheory.membershipDist_nonneg F)),
      fun h ↦ h.le⟩
  rw [heq, InformationTheory.expectedDistortion_def,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun S _ ↦ hnn x S]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦ hnn _ S]
  constructor
  · intro h x S hpx hwxS
    have hterm := h x (Finset.mem_univ x) S (Finset.mem_univ S)
    have hd0 : InformationTheory.membershipDist F x S = 0 := (mul_eq_zero.mp hterm).resolve_left
      (mul_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
        (ENNReal.toReal_pos hwxS ((W x).apply_ne_top S))).ne'
    by_contra hxS
    rw [InformationTheory.membershipDist_of_notMem hxS] at hd0
    norm_num at hd0
  · intro h x _ S _
    by_cases hpx : p x = 0
    · simp [hpx]
    by_cases hwxS : W x S = 0
    · simp [hwxS]
    simp [InformationTheory.membershipDist_of_mem (h x S hpx hwxS)]

/-- **Monotonicity of hypergraph entropy under family enlargement**: for any two families
`Γ ⊆ Γ'` of subsets of `X` (without assuming downward closure or nonemptiness), enlarging `Γ` to
`Γ'` enlarges the feasible channel set and therefore cannot increase the zero-distortion
membership rate `erateDistortion p (membershipDist _) 0`. -/
theorem rateDistortion_membershipDist_zero_le_of_subset {X : Type*} [Fintype X]
    {Γ Γ' : Finset (Finset X)} (hsub : Γ ⊆ Γ') (p : PMF X) :
    InformationTheory.erateDistortion p (InformationTheory.membershipDist Γ') 0 ≤
      InformationTheory.erateDistortion p (InformationTheory.membershipDist Γ) 0 := by
  refine InformationTheory.le_erateDistortion fun W hW ↦ ?_
  rw [InformationTheory.mem_rdFeasibleChannels_iff,
    expectedDist_membershipDist_le_zero_iff_forall] at hW
  let ι : ↥Γ → ↥Γ' := fun S ↦ ⟨S.1, hsub S.2⟩
  have hW' :
      (fun x ↦ (W x).map ι) ∈
        InformationTheory.rdFeasibleChannels p (InformationTheory.membershipDist Γ') 0 := by
    rw [InformationTheory.mem_rdFeasibleChannels_iff,
      expectedDist_membershipDist_le_zero_iff_forall]
    intro x T hpx hT
    have hsupp : T ∈ ((W x).map ι).support := ((W x).map ι).mem_support_iff T |>.mpr hT
    obtain ⟨S, hS, rfl⟩ := (PMF.mem_support_map_iff ι (W x) T).mp hsupp
    exact hW x S hpx (((W x).mem_support_iff S).mp hS)
  exact (InformationTheory.erateDistortion_le_of_mem_rdFeasibleChannels hW').trans
    (ENNReal.ofReal_le_ofReal (InformationTheory.channelMutualInfo_map_le p W ι))

/-- **Monotonicity of hypergraph entropy under independent-family enlargement**: specialization of
`rateDistortion_membershipDist_zero_le_of_subset` to `Hypergraph X` independent families. -/
theorem hypergraphEntropy_le_of_indep_subset {X : Type*} [Fintype X] {H H' : Hypergraph X}
    (hsub : ∀ S, S ∈ InformationTheory.indepFinsets H → S ∈ InformationTheory.indepFinsets H')
    (p : PMF X) :
    InformationTheory.hypergraphEntropy H' p ≤ InformationTheory.hypergraphEntropy H p := by
  rw [← InformationTheory.erateDistortion_membershipDist_zero_eq_hypergraphEntropy H p,
    ← InformationTheory.erateDistortion_membershipDist_zero_eq_hypergraphEntropy H' p]
  exact rateDistortion_membershipDist_zero_le_of_subset hsub p

end HypergraphMonotone

section RollbackHypergraphAndComparison

variable {𝕊 : Type*} [LinearOrder 𝕊]

/-- Rollback confusability hypergraph `Γ_0^rb` on vertex set `↥(semanticCore cn S₀)`. -/
def rbConfusabilityHypergraph (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS : Finset 𝕊) :
    Hypergraph ↥(semanticCore cn S₀) :=
  zeroDistHypergraph fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
    rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s'

/-- Definitional unfolding of `rbConfusabilityHypergraph`. -/
theorem rbConfusabilityHypergraph_def (cn : ClosureOperator (Finset 𝕊))
    (Qrb S₀ hatS : Finset 𝕊) :
    rbConfusabilityHypergraph cn Qrb S₀ hatS =
      zeroDistHypergraph fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
        rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' :=
  rfl

/-- Witness hyperedge `W_{s'}^rb := {a ∈ A : s' ∈ R_0^rb(a)}` induced by `s' : ↥hatS`. -/
def rbWitnessHyperedge (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS : Finset 𝕊) (s' : ↥hatS) :
    Finset ↥(semanticCore cn S₀) := by
  classical
  exact Finset.univ.filter fun a : ↥(semanticCore cn S₀) ↦
    rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0

/-- Definitional unfolding of `rbWitnessHyperedge`. -/
theorem rbWitnessHyperedge_def (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS : Finset 𝕊)
    (s' : ↥hatS)
    [DecidablePred fun a : ↥(semanticCore cn S₀) ↦
      rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0] :
    rbWitnessHyperedge cn Qrb S₀ hatS s' =
      Finset.univ.filter fun a : ↥(semanticCore cn S₀) ↦
        rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0 := by
  classical
  ext a
  simp [rbWitnessHyperedge]

/-- Membership characterization for `rbWitnessHyperedge`. -/
@[simp, grind =]
theorem mem_rbWitnessHyperedge_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS : Finset 𝕊}
    {s' : ↥hatS} {a : ↥(semanticCore cn S₀)} :
    a ∈ rbWitnessHyperedge cn Qrb S₀ hatS s' ↔
      rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0 := by
  classical
  simp [rbWitnessHyperedge]

/-- Membership in `rbWitnessHyperedge cn Qrb S₀ hatS s'` is equivalent to `s'.1 ∈ R_0^rb(a)`. -/
theorem mem_rbWitnessHyperedge_iff_mem_rbZeroSet {cn : ClosureOperator (Finset 𝕊)}
    {Qrb S₀ hatS : Finset 𝕊} {s' : ↥hatS} {a : ↥(semanticCore cn S₀)} :
    a ∈ rbWitnessHyperedge cn Qrb S₀ hatS s' ↔
      s'.1 ∈ rbZeroSet cn Qrb S₀ hatS ⟨a.1, semanticCore_subset cn S₀ a.2⟩ :=
  mem_rbWitnessHyperedge_iff.trans coe_mem_rbZeroSet_iff.symm

/-- Every nonempty `rbWitnessHyperedge` is independent in `rbConfusabilityHypergraph`. -/
theorem rbWitnessHyperedge_mem_indepFinsets {cn : ClosureOperator (Finset 𝕊)}
    {Qrb S₀ hatS : Finset 𝕊} {s' : ↥hatS}
    (hne : (rbWitnessHyperedge cn Qrb S₀ hatS s').Nonempty) :
    rbWitnessHyperedge cn Qrb S₀ hatS s' ∈
      InformationTheory.indepFinsets (rbConfusabilityHypergraph cn Qrb S₀ hatS) := by
  rw [rbConfusabilityHypergraph_def, mem_indepFinsets_zeroDistHypergraph_iff]
  exact ⟨hne, s', fun _ ha ↦ mem_rbWitnessHyperedge_iff.mp ha⟩

/-- Independent subsets of `rbConfusabilityHypergraph` are precisely nonempty subsets contained in
some `rbWitnessHyperedge`. -/
theorem mem_indepFinsets_rbConfusabilityHypergraph_iff {cn : ClosureOperator (Finset 𝕊)}
    {Qrb S₀ hatS : Finset 𝕊} {W : Finset ↥(semanticCore cn S₀)} :
    W ∈ InformationTheory.indepFinsets (rbConfusabilityHypergraph cn Qrb S₀ hatS) ↔
      W.Nonempty ∧ ∃ s' : ↥hatS, W ⊆ rbWitnessHyperedge cn Qrb S₀ hatS s' := by
  rw [rbConfusabilityHypergraph_def, mem_indepFinsets_zeroDistHypergraph_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨s', hs'⟩ ↦ ⟨s', fun a ha ↦ ?_⟩, fun ⟨s', hs'⟩ ↦ ⟨s', fun a ha ↦ ?_⟩⟩
  · exact mem_rbWitnessHyperedge_iff.mpr (hs' a ha)
  · exact mem_rbWitnessHyperedge_iff.mp (hs' ha)

/-- Independent subsets of `rbConfusabilityHypergraph` are precisely nonempty subsets `W` whose
zero-loss rollback reconstruction sets `R_0^rb(a)` have nonempty common intersection. -/
theorem mem_indepFinsets_rbConfusabilityHypergraph_iff_inter {cn : ClosureOperator (Finset 𝕊)}
    {Qrb S₀ hatS : Finset 𝕊} {W : Finset ↥(semanticCore cn S₀)} :
    W ∈ InformationTheory.indepFinsets (rbConfusabilityHypergraph cn Qrb S₀ hatS) ↔
      W.Nonempty ∧
        ∃ s' ∈ hatS, ∀ a ∈ W,
          s' ∈ rbZeroSet cn Qrb S₀ hatS ⟨a.1, semanticCore_subset cn S₀ a.2⟩ := by
  rw [mem_indepFinsets_rbConfusabilityHypergraph_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨s', hs'⟩ ↦ ⟨s'.1, s'.2, fun a ha ↦ ?_⟩,
    fun ⟨s', hs', hmem⟩ ↦ ⟨⟨s', hs'⟩, fun a ha ↦ ?_⟩⟩
  · exact mem_rbWitnessHyperedge_iff_mem_rbZeroSet.mp (hs' ha)
  · exact mem_rbWitnessHyperedge_iff_mem_rbZeroSet.mpr (hmem a ha)

/-- `rbConfusabilityHypergraph` is downward closed on nonempty subsets. -/
theorem rbConfusabilityHypergraph_indep_downward {cn : ClosureOperator (Finset 𝕊)}
    {Qrb S₀ hatS : Finset 𝕊} {W₁ W₂ : Finset ↥(semanticCore cn S₀)}
    (hW₂ : W₂ ∈ InformationTheory.indepFinsets (rbConfusabilityHypergraph cn Qrb S₀ hatS))
    (hW₁ne : W₁.Nonempty) (hsub : W₁ ⊆ W₂) :
    W₁ ∈ InformationTheory.indepFinsets (rbConfusabilityHypergraph cn Qrb S₀ hatS) := by
  obtain ⟨_, s', hs'⟩ := mem_indepFinsets_rbConfusabilityHypergraph_iff.mp hW₂
  exact mem_indepFinsets_rbConfusabilityHypergraph_iff.mpr ⟨hW₁ne, s', hsub.trans hs'⟩

/-- Finiteness characterization of `hypergraphEntropy (rbConfusabilityHypergraph cn Qrb S₀ hatS)
(coreDist P₀ cn hPA)`. -/
theorem hypergraphEntropy_rbConfusabilityHypergraph_lt_top_iff {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hPA : coreMass P₀ cn ≠ 0) :
    InformationTheory.hypergraphEntropy (rbConfusabilityHypergraph cn Qrb S₀ hatS)
        (coreDist P₀ cn hPA) < ⊤ ↔
      hatS.Nonempty ∧
        ∀ a : ↥(semanticCore cn S₀), coreDist P₀ cn hPA a ≠ 0 →
          (rbZeroSet cn Qrb S₀ hatS ⟨a.1, semanticCore_subset cn S₀ a.2⟩).Nonempty := by
  rw [InformationTheory.hypergraphEntropy_lt_top_iff, rbConfusabilityHypergraph_def]
  simp only [mem_zeroDistHypergraph_edgeSet_iff, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.mem_singleton_iff, forall_eq, not_not]
  refine and_congr ?_ (forall₂_congr fun a _ ↦ ?_)
  · exact ⟨fun ⟨s', _⟩ ↦ ⟨s'.1, s'.2⟩, fun ⟨s', hs'⟩ ↦ ⟨⟨s', hs'⟩, trivial⟩⟩
  · constructor
    · rintro ⟨s', hs'⟩
      exact ⟨s'.1, coe_mem_rbZeroSet_iff.mpr hs'⟩
    · rintro ⟨s', hs'⟩
      have hs'_mem := (mem_rbZeroSet_iff.mp hs').1
      exact ⟨⟨s', hs'_mem⟩, coe_mem_rbZeroSet_iff.mp hs'⟩

/-- **Perfect-rollback hypergraph entropy law**: under `IsAdmissible cn S₀ hatS`,
`rbRateDistortion P₀ cn Qrb hatS 0` equals `0` when `coreMass P₀ cn = 0`, and
`coreMass P₀ cn * hypergraphEntropy (rbConfusabilityHypergraph cn Qrb S₀ hatS)
(coreDist P₀ cn hPA)` otherwise (including `+∞` when no zero-loss channel exists). -/
theorem rbRateDistortion_zero {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (Qrb hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS) :
    rbRateDistortion P₀ cn Qrb hatS 0 =
      if hPA : coreMass P₀ cn = 0 then 0
      else coreMass P₀ cn *
        InformationTheory.hypergraphEntropy (rbConfusabilityHypergraph cn Qrb S₀ hatS)
          (coreDist P₀ cn hPA) := by
  rw [rbRateDistortion_def]
  split_ifs with hPA
  · obtain ⟨s₀, hs₀⟩ := hAdm.1
    have : Nonempty ↥hatS := ⟨⟨s₀, hs₀⟩⟩
    exact activeCore_erateDistortion_eq_zero P₀
      (coreSubset cn S₀) (rbTaskLoss cn Qrb S₀ (hatS := hatS)) 0 le_rfl
      (fun s hs ↦ rbTaskLoss_redundant_eq_zero hAdm s (notMem_coreSubset_iff_mem_remainder.mp hs))
      hPA
  · have hPA' : ∑ a ∈ coreSubset cn S₀, P₀ a ≠ 0 := hPA
    rw [activeCore_erateDistortion_eq_mul P₀ (coreSubset cn S₀)
      (rbTaskLoss cn Qrb S₀ (hatS := hatS)) 0 (Qrb.card : ℝ)
      (fun s s' ↦ rbTaskLoss_le_card cn Qrb S₀ s s')
      (fun s hs ↦ rbTaskLoss_redundant_eq_zero hAdm s (notMem_coreSubset_iff_mem_remainder.mp hs))
      hPA']
    have hmass : ENNReal.ofReal (∑ x ∈ coreSubset cn S₀, (P₀ x).toReal) = coreMass P₀ cn := by
      rw [← toReal_coreMass P₀ cn, ENNReal.ofReal_toReal (coreMass_ne_top P₀ cn)]
    have hmin : min (0 / ∑ x ∈ coreSubset cn S₀, (P₀ x).toReal) (Qrb.card : ℝ) = 0 := by
      rw [zero_div, min_eq_left (Nat.cast_nonneg _)]
    let pC : PMF ↥(coreSubset cn S₀) :=
      InformationTheory.condFinsetPMF P₀ (coreSubset cn S₀) hPA'
    let dC : ↥(coreSubset cn S₀) → ↥hatS → ℝ := fun a s' ↦ rbTaskLoss cn Qrb S₀ a.1 s'
    have hzeroEnt :
        InformationTheory.erateDistortion pC dC 0 =
          InformationTheory.hypergraphEntropy (zeroDistHypergraph dC) pC :=
      erateDistortion_zero_eq_hypergraphEntropy pC dC
        (fun a s' ↦ rbTaskLoss_nonneg cn Qrb S₀ a.1 s')
    have hpull :
        zeroDistHypergraph dC =
          Hypergraph.pullbackHypergraph (coreSubsetEquiv cn S₀)
            (rbConfusabilityHypergraph cn Qrb S₀ hatS) := by
      ext v
      · simp
      · simp only [mem_zeroDistHypergraph_edgeSet_iff,
          Hypergraph.mem_pullbackHypergraph_edgeSet_iff, rbConfusabilityHypergraph_def,
          Set.mem_image]
        refine not_congr (exists_congr fun s' ↦ ⟨?_, ?_⟩)
        · rintro h a ⟨a₁, ha₁, rfl⟩
          exact h a₁ ha₁
        · intro h a₁ ha₁
          exact h (coreSubsetEquiv cn S₀ a₁) ⟨a₁, ha₁, rfl⟩
    rw [hmass, hmin]
    change coreMass P₀ cn * InformationTheory.erateDistortion pC dC 0 = _
    rw [hzeroEnt, hpull, InformationTheory.hypergraphEntropy_pullbackHypergraph]
    rfl

/-- **Perfect rollback is no harder than perfect closure preservation**: under
`IsAdmissible cn S₀ hatS`,
`rbRateDistortion P₀ cn Qrb hatS 0 ≤ semanticRateDistortion P₀ cn hatS 0`. -/
theorem rbRateDistortion_zero_le_semanticRateDistortion_zero {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS) :
    rbRateDistortion P₀ cn Qrb hatS 0 ≤ semanticRateDistortion P₀ cn hatS 0 := by
  rw [rbRateDistortion_zero P₀ cn Qrb hatS hAdm, semanticRateDistortion_zero P₀ cn hatS hAdm]
  split_ifs with hPA
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (hypergraphEntropy_le_of_indep_subset ?_ _) bot_le
    intro W hW
    rw [mem_indepFinsets_semanticConfusabilityHypergraph_iff_inter] at hW
    rw [mem_indepFinsets_rbConfusabilityHypergraph_iff_inter]
    refine ⟨hW.1, ?_⟩
    obtain ⟨s', hs', hmem⟩ := hW.2
    exact ⟨s', hs', fun a ha ↦ zeroDistSet_subset_rbZeroSet cn Qrb S₀ hatS _ (hmem a ha)⟩

/-- Equality `rbRateDistortion P₀ cn Qrb hatS 0 = semanticRateDistortion P₀ cn hatS 0` when
rollback-equivalence coincides with full closure equality on admissible core edits. -/
theorem rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_equiv {S₀ : Finset 𝕊}
    (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊)
    (hAdm : IsAdmissible cn S₀ hatS)
    (hEquiv : ∀ (a : ↥(semanticCore cn S₀)) (s' : ↥hatS),
      RollbackEquiv cn Qrb (editedLog S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s') S₀ ↔
        cn (editedLog S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s') = cn S₀) :
    rbRateDistortion P₀ cn Qrb hatS 0 = semanticRateDistortion P₀ cn hatS 0 := by
  refine le_antisymm
    (rbRateDistortion_zero_le_semanticRateDistortion_zero P₀ cn Qrb hatS hAdm) ?_
  rw [rbRateDistortion_zero P₀ cn Qrb hatS hAdm, semanticRateDistortion_zero P₀ cn hatS hAdm]
  split_ifs with hPA
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (hypergraphEntropy_le_of_indep_subset ?_ _) bot_le
    intro W hW
    rw [mem_indepFinsets_rbConfusabilityHypergraph_iff] at hW
    rw [mem_indepFinsets_semanticConfusabilityHypergraph_iff]
    refine ⟨hW.1, ?_⟩
    obtain ⟨s', hs'⟩ := hW.2
    refine ⟨s', fun a ha ↦ ?_⟩
    have hloss0 : rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0 :=
      mem_rbWitnessHyperedge_iff.mp (hs' ha)
    have hcl : cn (editedLog S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s') = cn S₀ :=
      (hEquiv a s').mp (rbTaskLoss_eq_zero_iff.mp hloss0)
    exact mem_witnessHyperedge_iff.mpr (semanticDist_eq_zero_iff.mpr hcl.symm)

/-- Equality `rbRateDistortion P₀ cn Qrb hatS 0 = semanticRateDistortion P₀ cn hatS 0` when the
rollback query vocabulary covers the whole universe (`Qrb = Finset.univ`). -/
theorem rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_query_eq_univ [Fintype 𝕊]
    {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊)
    (hAdm : IsAdmissible cn S₀ hatS) (hQ : Qrb = Finset.univ) :
    rbRateDistortion P₀ cn Qrb hatS 0 = semanticRateDistortion P₀ cn hatS 0 :=
  rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_equiv P₀ cn Qrb hatS hAdm
    fun _ _ ↦ rollbackEquiv_iff_closure_eq_of_eq_univ cn hQ _ _

end RollbackHypergraphAndComparison

/-! ### 5. Intended-Domain Non-Vacuity Witness on `RevAtom (Fin 2)` -/

section Witnesses

private lemma mem_witnessLogFin2_iff {x : RevAtom (Fin 2)} :
    x ∈ witnessLogFin2 ↔
      x = RevAtom.occurs 0 ∨ x = RevAtom.prevent 0 1 ∨ x = RevAtom.blocked 1 := by
  change x ∈ ({RevAtom.occurs 0, RevAtom.prevent 0 1, RevAtom.blocked 1} :
    Finset (RevAtom (Fin 2))) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma mem_blockedQuerySet_iff {x : RevAtom (Fin 2)} :
    x ∈ blockedQuerySet (Fin 2) ↔ ∃ u : Fin 2, RevAtom.blocked u = x := by
  change x ∈ (Finset.univ.image RevAtom.blocked : Finset (RevAtom (Fin 2))) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

private lemma witnessClosure_eq_self_of (T : Finset (RevAtom (Fin 2)))
    (h : ∀ e u : Fin 2, RevAtom.occurs e ∈ T → RevAtom.prevent e u ∈ T → RevAtom.blocked u ∈ T) :
    hornClosure (preventBlockingRules (Fin 2)) T = T := by
  refine (hornClosure (preventBlockingRules (Fin 2))).isClosed_iff.mp ?_
  rw [isClosed_hornClosure_iff]
  intro r hr hprem
  rcases Finset.mem_image.mp hr with ⟨⟨e, u⟩, _, rfl⟩
  have h1 : RevAtom.occurs e ∈ (preventBlockingRule (Fin 2) e u).premises := by
    change RevAtom.occurs e ∈ ({RevAtom.occurs e, RevAtom.prevent e u} :
      Finset (RevAtom (Fin 2)))
    simp
  have h2 : RevAtom.prevent e u ∈ (preventBlockingRule (Fin 2) e u).premises := by
    change RevAtom.prevent e u ∈ ({RevAtom.occurs e, RevAtom.prevent e u} :
      Finset (RevAtom (Fin 2)))
    simp
  exact h e u (hprem h1) (hprem h2)

private lemma witnessClosure_witnessLogFin2 :
    hornClosure (preventBlockingRules (Fin 2)) witnessLogFin2 = witnessLogFin2 := by
  refine witnessClosure_eq_self_of witnessLogFin2 fun e u he hpu ↦ ?_
  rw [mem_witnessLogFin2_iff] at he hpu
  simp only [RevAtom.occurs.injEq, RevAtom.prevent.injEq, reduceCtorEq, or_false,
    false_or] at he hpu
  rcases he with rfl
  rcases hpu with ⟨_, rfl⟩
  exact mem_witnessLogFin2_iff.mpr (Or.inr (Or.inr rfl))

private lemma witnessClosure_prevent_blocked :
    hornClosure (preventBlockingRules (Fin 2))
        ({RevAtom.prevent 0 1, RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) =
      {RevAtom.prevent 0 1, RevAtom.blocked 1} := by
  refine witnessClosure_eq_self_of _ fun e u he _ ↦ ?_
  simp at he

private lemma witnessClosure_occurs_prevent :
    hornClosure (preventBlockingRules (Fin 2))
        ({RevAtom.occurs 0, RevAtom.prevent 0 1} : Finset (RevAtom (Fin 2))) =
      witnessLogFin2 := by
  let rules := preventBlockingRules (Fin 2)
  let S : Finset (RevAtom (Fin 2)) := {RevAtom.occurs 0, RevAtom.prevent 0 1}
  have hsub : hornClosure rules S ⊆ witnessLogFin2 :=
    (hornClosure rules).closure_min (by decide)
      ((hornClosure rules).isClosed_iff.mpr witnessClosure_witnessLogFin2)
  have hsup : witnessLogFin2 ⊆ hornClosure rules S := by
    intro x hx
    rw [mem_witnessLogFin2_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hornClosure rules).le_closure S (by simp [S])
    · exact (hornClosure rules).le_closure S (by simp [S])
    · have hclosed :=
        (isClosed_hornClosure_iff rules (hornClosure rules S)).mp
          ((hornClosure rules).isClosed_closure S)
      have hconcl := hclosed (preventBlockingRule (Fin 2) 0 1)
        (Finset.mem_image_of_mem _ (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
      refine hconcl fun p hp ↦ ?_
      change p ∈ ({RevAtom.occurs 0, RevAtom.prevent 0 1} : Finset (RevAtom (Fin 2))) at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact (hornClosure rules).le_closure S (by simp [S])
      · exact (hornClosure rules).le_closure S (by simp [S])
  exact Finset.Subset.antisymm hsub hsup

private lemma rbCapability_blockedQuerySet_witnessLog :
    rbCapability (hornClosure (preventBlockingRules (Fin 2))) (blockedQuerySet (Fin 2))
        witnessLogFin2 =
      ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
  ext x
  rw [mem_rbCapability_iff, witnessClosure_witnessLogFin2, mem_witnessLogFin2_iff,
    mem_blockedQuerySet_iff]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, ⟨u, hu⟩⟩
    · cases hu
    · cases hu
    · rfl
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), 1, rfl⟩

private lemma rbCapability_blockedQuerySet_prevent_blocked :
    rbCapability (hornClosure (preventBlockingRules (Fin 2))) (blockedQuerySet (Fin 2))
        ({RevAtom.prevent 0 1, RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) =
      ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
  ext x
  rw [mem_rbCapability_iff, witnessClosure_prevent_blocked, mem_blockedQuerySet_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, ⟨u, hu⟩⟩
    · cases hu
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, 1, rfl⟩

private lemma rbCapability_blockedQuerySet_occurs_prevent :
    rbCapability (hornClosure (preventBlockingRules (Fin 2))) (blockedQuerySet (Fin 2))
        ({RevAtom.occurs 0, RevAtom.prevent 0 1} : Finset (RevAtom (Fin 2))) =
      ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
  rw [rbCapability_def, witnessClosure_occurs_prevent, ← witnessClosure_witnessLogFin2,
    ← rbCapability_def, rbCapability_blockedQuerySet_witnessLog]

/-- **Intended-domain non-vacuity witness on `RevAtom (Fin 2)`**: under `hornClosure
(preventBlockingRules (Fin 2))` and `witnessSourcePMF` on `witnessLogFin2 =
{Occurs(0), Prevent(0, 1), Blocked(1)}` with `hatS = witnessLogFin2`:
1. `IsAdmissible` holds and `blockedQuerySet (Fin 2) ⊂ Finset.univ`.
2. Replacing any atom of `witnessLogFin2` (including both core atoms `Occurs(0)` and
   `Prevent(0, 1)`) by `Prevent(0, 1)` incurs zero `rbTaskLoss` under `blockedQuerySet (Fin 2)`.
3. Consequently `rbRateDistortion P₀ cn (blockedQuerySet (Fin 2)) witnessLogFin2 0 = 0 < 2 / 3 =
   semanticRateDistortion P₀ cn witnessLogFin2 0` (strict separation).
4. Under the full query vocabulary `Finset.univ`, equality holds:
   `rbRateDistortion P₀ cn Finset.univ witnessLogFin2 0 = 2 / 3`. -/
theorem rb_safety_witness_fin2 :
    let cn := hornClosure (preventBlockingRules (Fin 2))
    let S₀ := witnessLogFin2
    let P₀ := witnessSourcePMF
    let Qrb := blockedQuerySet (Fin 2)
    IsAdmissible cn S₀ S₀ ∧
      Qrb ⊂ Finset.univ ∧
      (∀ s : ↥S₀,
        rbTaskLoss cn Qrb S₀ (hatS := S₀) s
          ⟨RevAtom.prevent 0 1, by dsimp only [S₀]; decide⟩ = 0) ∧
      rbRateDistortion P₀ cn Qrb S₀ 0 = 0 ∧
      semanticRateDistortion P₀ cn S₀ 0 = 2 / 3 ∧
      rbRateDistortion P₀ cn Qrb S₀ 0 < semanticRateDistortion P₀ cn S₀ 0 ∧
      rbRateDistortion P₀ cn Finset.univ S₀ 0 = 2 / 3 := by
  dsimp only
  let cn := hornClosure (preventBlockingRules (Fin 2))
  let S₀ := witnessLogFin2
  let P₀ := witnessSourcePMF
  let Qrb := blockedQuerySet (Fin 2)
  have hsem := semantic_rd_witness_fin2
  have hAdm : IsAdmissible cn S₀ S₀ := hsem.1
  have hQsub : Qrb ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩
    have hmem : RevAtom.occurs (0 : Fin 2) ∈ Qrb := by
      rw [hEq]
      exact Finset.mem_univ _
    rcases mem_blockedQuerySet_iff.mp hmem with ⟨u, hu⟩
    cases hu
  let p01 : ↥S₀ := ⟨RevAtom.prevent 0 1, mem_witnessLogFin2_iff.mpr (Or.inr (Or.inl rfl))⟩
  have hloss0 : ∀ s : ↥S₀, rbTaskLoss cn Qrb S₀ s p01 = 0 := by
    intro s
    rw [rbTaskLoss_eq_zero_iff, rollbackEquiv_iff, editedLog_eq]
    have hs := mem_witnessLogFin2_iff.mp s.2
    rcases hs with h1 | h2 | h3
    · have hed : insert (RevAtom.prevent (0 : Fin 2) 1) (witnessLogFin2.erase s.1) =
          {RevAtom.prevent 0 1, RevAtom.blocked 1} := by
        rw [h1]
        decide
      rw [hed, rbCapability_blockedQuerySet_prevent_blocked,
        rbCapability_blockedQuerySet_witnessLog]
    · have hed : insert (RevAtom.prevent (0 : Fin 2) 1) (witnessLogFin2.erase s.1) =
          witnessLogFin2 := by
        rw [h2]
        decide
      rw [hed]
    · have hed : insert (RevAtom.prevent (0 : Fin 2) 1) (witnessLogFin2.erase s.1) =
          {RevAtom.occurs 0, RevAtom.prevent 0 1} := by
        rw [h3]
        decide
      rw [hed, rbCapability_blockedQuerySet_occurs_prevent,
        rbCapability_blockedQuerySet_witnessLog]
  have hRrb0 : rbRateDistortion P₀ cn Qrb S₀ 0 = 0 := by
    rw [rbRateDistortion_def]
    refine InformationTheory.erateDistortion_eq_zero_of_const_le ⟨p01, ?_⟩
    rw [InformationTheory.expectedDistortion_def]
    refine le_of_eq (Finset.sum_eq_zero fun s _ ↦ ?_)
    rw [Finset.sum_eq_single p01]
    · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one]
      exact mul_eq_zero_of_right _ (hloss0 s)
    · intro s' _ hne; simp [PMF.pure_apply, hne]
    · intro h; exact False.elim (h (Finset.mem_univ p01))
  have hRsem : semanticRateDistortion P₀ cn S₀ 0 = 2 / 3 := hsem.2.2.2.2.2.2.2.1
  have hSep : rbRateDistortion P₀ cn Qrb S₀ 0 < semanticRateDistortion P₀ cn S₀ 0 := by
    rw [hRrb0, hRsem]
    norm_num
  have hUniv : rbRateDistortion P₀ cn Finset.univ S₀ 0 = 2 / 3 := by
    rw [rbRateDistortion_zero_eq_semanticRateDistortion_zero_of_query_eq_univ
      P₀ cn Finset.univ S₀ hAdm rfl, hRsem]
  exact ⟨hAdm, hQsub, hloss0, hRrb0, hRsem, hSep, hUniv⟩

end Witnesses

end Papers.arxiv_2606_16592
