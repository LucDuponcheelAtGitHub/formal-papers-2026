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

public import Papers.arxiv_2606_16592.RollbackSafety

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.NormNum

/-!
# Log-Level Metrics, Baseline Channels, and Set-Valued Lifting

This module formalizes the formal setup, baseline channels, and set-valued lifting results of
Section 6 of
Jianfeng Xu's preprint *"Closure-Preserving Rate--Distortion for Reversible Logging"*
(`arXiv:2606.16592v2`) in Lean with standard Lean axioms:

1. **Log-level rollback-task metrics**:
   end-to-end log-level task loss `logTaskLoss` and violation indicator `logViolIndicator`,
   together with range bounds and tight violation dominance (`logTaskLoss_range`).
2. **Baseline test channels and set-valued lifting**:
   the full-logging, core-only, and random-dropping single-letter channels (`fullLoggingChannel`,
   `coreOnlyChannel`, `randomDropChannel`), independent-draw set-union lifting `liftSetLogPMF`
   (`liftSetLogPMF_subset`), and exact rate, distortion, closure-preservation, and rollback-safety
   guarantees for full logging and core-only logging (`fullLoggingChannel_properties`,
   `coreOnlyChannel_properties`, `randomDropChannel_zero`, `randomDropChannel_one`).

Note: Section 6.3 reports synthetic random layered-DAG Monte Carlo
evaluations (`Tables A, B1, B2, C`) outside the formal theorem-proving scope, while all formal
Section 6 definitions, baseline channels, set-valued lifting, and channel properties are verified
here with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_16592.logTaskLoss`, `Papers.arxiv_2606_16592.logViolIndicator`,
  `Papers.arxiv_2606_16592.logTaskLoss_range`
- `Papers.arxiv_2606_16592.liftSetLogPMF`, `Papers.arxiv_2606_16592.liftSetLogPMF_subset`
- `Papers.arxiv_2606_16592.fullLoggingChannel`,
  `Papers.arxiv_2606_16592.fullLoggingChannel_properties`
- `Papers.arxiv_2606_16592.coreOnlyChannel`,
  `Papers.arxiv_2606_16592.coreOnlyChannel_properties`
- `Papers.arxiv_2606_16592.randomDropChannel`,
  `Papers.arxiv_2606_16592.randomDropChannel_zero`,
  `Papers.arxiv_2606_16592.randomDropChannel_one`

## Source correspondence

Corresponds to `main.tex`, Section `\label{sec:rcn-exp}`
(`arXiv:2606.16592v2`):

- `\label{sec:exp61-setup}`: `logTaskLoss`, `logViolIndicator`, `logTaskLoss_range`,
  `liftSetLogPMF`, `liftSetLogPMF_subset`
- `\label{sec:methods-compared}`: `fullLoggingChannel`, `fullLoggingChannel_properties`,
  `coreOnlyChannel`, `coreOnlyChannel_properties`, `randomDropChannel`, `randomDropChannel_zero`,
  `randomDropChannel_one`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_16592

/-! ### 1. Log-Level Rollback-Task Loss and Violation Indicator -/

section LogLevelMetrics

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- End-to-end log-level rollback-task loss
`|(rbCapability cn Qrb hatS₀) ∆ (rbCapability cn Qrb S₀)|` between a reconstructed log `hatS₀`
and reference log `S₀`. -/
def logTaskLoss (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) : ℝ :=
  ((symmDiff (rbCapability cn Qrb hatS₀) (rbCapability cn Qrb S₀)).card : ℝ)

/-- Definitional unfolding of `logTaskLoss`. -/
theorem logTaskLoss_def (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) :
    logTaskLoss cn Qrb S₀ hatS₀ =
      ((symmDiff (rbCapability cn Qrb hatS₀) (rbCapability cn Qrb S₀)).card : ℝ) := rfl

/-- `logTaskLoss` is nonnegative. -/
theorem logTaskLoss_nonneg (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) :
    0 ≤ logTaskLoss cn Qrb S₀ hatS₀ := Nat.cast_nonneg _

/-- `logTaskLoss` is bounded above by `Qrb.card`. -/
theorem logTaskLoss_le_card (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) :
    logTaskLoss cn Qrb S₀ hatS₀ ≤ (Qrb.card : ℝ) := by
  rw [logTaskLoss_def]
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.symmDiff_subset_union.trans
    (Finset.union_subset (rbCapability_subset_query _ _ _) (rbCapability_subset_query _ _ _))))

/-- `logTaskLoss` vanishes iff `hatS₀` and `S₀` are rollback-equivalent. -/
theorem logTaskLoss_eq_zero_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS₀ : Finset 𝕊} :
    logTaskLoss cn Qrb S₀ hatS₀ = 0 ↔ RollbackEquiv cn Qrb hatS₀ S₀ := by
  rw [logTaskLoss_def, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.symmDiff_eq_empty,
    rollbackEquiv_iff]

/-- `logTaskLoss` of `S₀` with itself vanishes. -/
@[simp]
theorem logTaskLoss_self (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ : Finset 𝕊) :
    logTaskLoss cn Qrb S₀ S₀ = 0 :=
  logTaskLoss_eq_zero_iff.mpr (RollbackEquiv.refl cn Qrb S₀)

/-- End-to-end log-level rollback violation indicator `1[rbCapability cn Qrb hatS₀ ≠
rbCapability cn Qrb S₀]`. -/
def logViolIndicator (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) : ℝ :=
  if rbCapability cn Qrb hatS₀ = rbCapability cn Qrb S₀ then 0 else 1

/-- Definitional unfolding of `logViolIndicator`. -/
theorem logViolIndicator_def (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) :
    logViolIndicator cn Qrb S₀ hatS₀ =
      if rbCapability cn Qrb hatS₀ = rbCapability cn Qrb S₀ then 0 else 1 := rfl

/-- `logViolIndicator` is nonnegative. -/
theorem logViolIndicator_nonneg (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) :
    0 ≤ logViolIndicator cn Qrb S₀ hatS₀ := by
  rw [logViolIndicator_def]; split_ifs <;> norm_num

/-- `logViolIndicator` is bounded above by `1`. -/
theorem logViolIndicator_le_one (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) :
    logViolIndicator cn Qrb S₀ hatS₀ ≤ 1 := by
  rw [logViolIndicator_def]; split_ifs <;> norm_num

/-- `logViolIndicator` vanishes iff `hatS₀` preserves `rbCapability cn Qrb S₀`. -/
theorem logViolIndicator_eq_zero_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS₀ : Finset 𝕊} :
    logViolIndicator cn Qrb S₀ hatS₀ = 0 ↔ rbCapability cn Qrb hatS₀ = rbCapability cn Qrb S₀ := by
  rw [logViolIndicator_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

/-- `logViolIndicator` equals `1` iff `hatS₀` alters `rbCapability cn Qrb S₀`. -/
theorem logViolIndicator_eq_one_iff {cn : ClosureOperator (Finset 𝕊)} {Qrb S₀ hatS₀ : Finset 𝕊} :
    logViolIndicator cn Qrb S₀ hatS₀ = 1 ↔ rbCapability cn Qrb hatS₀ ≠ rbCapability cn Qrb S₀ := by
  rw [logViolIndicator_def]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Range bounds and tight violation dominance for `logTaskLoss`:
`0 ≤ logTaskLoss ≤ Qrb.card` and `logViolIndicator ≤ 1[1 ≤ logTaskLoss] ≤ logTaskLoss`. -/
theorem logTaskLoss_range (cn : ClosureOperator (Finset 𝕊)) (Qrb S₀ hatS₀ : Finset 𝕊) :
    0 ≤ logTaskLoss cn Qrb S₀ hatS₀ ∧
      logTaskLoss cn Qrb S₀ hatS₀ ≤ (Qrb.card : ℝ) ∧
      logViolIndicator cn Qrb S₀ hatS₀ ≤
        (if 1 ≤ logTaskLoss cn Qrb S₀ hatS₀ then (1 : ℝ) else 0) ∧
      (if 1 ≤ logTaskLoss cn Qrb S₀ hatS₀ then (1 : ℝ) else 0) ≤
        logTaskLoss cn Qrb S₀ hatS₀ := by
  have h0 := logTaskLoss_nonneg cn Qrb S₀ hatS₀
  have hle := logTaskLoss_le_card cn Qrb S₀ hatS₀
  have hviol : logViolIndicator cn Qrb S₀ hatS₀ ≤
      (if 1 ≤ logTaskLoss cn Qrb S₀ hatS₀ then (1 : ℝ) else 0) := by
    by_cases heq : rbCapability cn Qrb hatS₀ = rbCapability cn Qrb S₀
    · rw [logViolIndicator_eq_zero_iff.mpr heq]; split_ifs <;> norm_num
    · have hne : (symmDiff (rbCapability cn Qrb hatS₀) (rbCapability cn Qrb S₀)).Nonempty :=
        Finset.symmDiff_nonempty.mpr heq
      have hge1 : 1 ≤ logTaskLoss cn Qrb S₀ hatS₀ := by
        rw [logTaskLoss_def]; exact_mod_cast hne.card_pos
      rw [logViolIndicator_eq_one_iff.mpr heq]; simp [hge1]
  have hind : (if 1 ≤ logTaskLoss cn Qrb S₀ hatS₀ then (1 : ℝ) else 0) ≤
      logTaskLoss cn Qrb S₀ hatS₀ := by
    split_ifs with h1
    · exact h1
    · exact h0
  exact ⟨h0, hle, hviol, hind⟩

end LogLevelMetrics

/-! ### 2. Baseline Channels and Set-Valued Lifting -/

section ChannelsAndLifting

/-- Full-logging test channel `P_full(s' | s) := 1[s' = s]` retaining every symbol of `S₀` inside
`hatS`. -/
def fullLoggingChannel {𝕊 : Type*} (S₀ hatS : Finset 𝕊) (hSub : S₀ ⊆ hatS) :
    InformationTheory.DiscreteChannel ↥S₀ ↥hatS :=
  fun s ↦ PMF.pure ⟨s.1, hSub s.2⟩

/-- Definitional unfolding of `fullLoggingChannel`. -/
theorem fullLoggingChannel_def {𝕊 : Type*} (S₀ hatS : Finset 𝕊) (hSub : S₀ ⊆ hatS) :
    fullLoggingChannel S₀ hatS hSub = fun s ↦ PMF.pure ⟨s.1, hSub s.2⟩ := rfl

/-- Pointwise evaluation of `fullLoggingChannel`. -/
@[simp, grind =]
theorem fullLoggingChannel_apply {𝕊 : Type*} (S₀ hatS : Finset 𝕊) (hSub : S₀ ⊆ hatS) (s : ↥S₀) :
    fullLoggingChannel S₀ hatS hSub s = PMF.pure ⟨s.1, hSub s.2⟩ := rfl

/-- Core/frontier-only test channel retaining symbols in `semanticCore cn S₀` verbatim and mapping
redundant symbols to `fallback : ↥hatS`. -/
def coreOnlyChannel {𝕊 : Type*} [LinearOrder 𝕊] (cn : ClosureOperator (Finset 𝕊))
    (S₀ hatS : Finset 𝕊) (hCoreSub : semanticCore cn S₀ ⊆ hatS) (fallback : ↥hatS) :
    InformationTheory.DiscreteChannel ↥S₀ ↥hatS :=
  fun s ↦ if hs : s.1 ∈ semanticCore cn S₀ then PMF.pure ⟨s.1, hCoreSub hs⟩ else PMF.pure fallback

/-- Definitional unfolding of `coreOnlyChannel`. -/
theorem coreOnlyChannel_def {𝕊 : Type*} [LinearOrder 𝕊] (cn : ClosureOperator (Finset 𝕊))
    (S₀ hatS : Finset 𝕊) (hCoreSub : semanticCore cn S₀ ⊆ hatS) (fallback : ↥hatS) :
    coreOnlyChannel cn S₀ hatS hCoreSub fallback =
      fun s ↦ if hs : s.1 ∈ semanticCore cn S₀ then PMF.pure ⟨s.1, hCoreSub hs⟩
        else PMF.pure fallback := rfl

/-- Pointwise evaluation of `coreOnlyChannel`. -/
@[simp, grind =]
theorem coreOnlyChannel_apply {𝕊 : Type*} [LinearOrder 𝕊] (cn : ClosureOperator (Finset 𝕊))
    (S₀ hatS : Finset 𝕊) (hCoreSub : semanticCore cn S₀ ⊆ hatS) (fallback : ↥hatS) (s : ↥S₀) :
    coreOnlyChannel cn S₀ hatS hCoreSub fallback s =
      if hs : s.1 ∈ semanticCore cn S₀ then PMF.pure ⟨s.1, hCoreSub hs⟩
      else PMF.pure fallback := rfl

/-- Random-dropping test channel `(1 - q) * 1[s' = s] + q * 1[s' = fallback]` for `q ∈ [0, 1]`. -/
def randomDropChannel {𝕊 : Type*} (S₀ hatS : Finset 𝕊) (hSub : S₀ ⊆ hatS) (fallback : ↥hatS)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : InformationTheory.DiscreteChannel ↥S₀ ↥hatS :=
  let a : ℝ≥0 := Real.toNNReal (1 - q)
  let b : ℝ≥0 := Real.toNNReal q
  have hab : a + b = 1 := by ext; simp [a, b, sub_nonneg.mpr hq1, hq0]
  fun s ↦ (PMF.pure ⟨s.1, hSub s.2⟩).mix hab (PMF.pure fallback)

/-- Definitional unfolding of `randomDropChannel`. -/
theorem randomDropChannel_def {𝕊 : Type*} (S₀ hatS : Finset 𝕊) (hSub : S₀ ⊆ hatS)
    (fallback : ↥hatS) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    randomDropChannel S₀ hatS hSub fallback q hq0 hq1 =
      let a : ℝ≥0 := Real.toNNReal (1 - q)
      let b : ℝ≥0 := Real.toNNReal q
      let hab : a + b = 1 := by ext; simp [a, b, sub_nonneg.mpr hq1, hq0]
      fun s ↦ (PMF.pure ⟨s.1, hSub s.2⟩).mix hab (PMF.pure fallback) := rfl

/-- Pointwise evaluation of `randomDropChannel` at `(s, s')`. -/
@[simp, grind =]
theorem randomDropChannel_apply {𝕊 : Type*} (S₀ hatS : Finset 𝕊) (hSub : S₀ ⊆ hatS)
    (fallback : ↥hatS) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ↥S₀) (s' : ↥hatS) :
    randomDropChannel S₀ hatS hSub fallback q hq0 hq1 s s' =
      ENNReal.ofReal (1 - q) * PMF.pure ⟨s.1, hSub s.2⟩ s' +
        ENNReal.ofReal q * PMF.pure fallback s' := by
  dsimp only [randomDropChannel]; rw [PMF.mix_apply]; rfl

/-- At drop probability `q = 0`, `randomDropChannel` reduces to `fullLoggingChannel`. -/
@[simp]
theorem randomDropChannel_zero {𝕊 : Type*} (S₀ hatS : Finset 𝕊) (hSub : S₀ ⊆ hatS)
    (fallback : ↥hatS) (hq0 : (0 : ℝ) ≤ 0) (hq1 : (0 : ℝ) ≤ 1) :
    randomDropChannel S₀ hatS hSub fallback 0 hq0 hq1 = fullLoggingChannel S₀ hatS hSub := by
  ext s s'; simp [fullLoggingChannel_apply]

/-- At drop probability `q = 1`, `randomDropChannel` collapses to the constant channel
`fun _ ↦ PMF.pure fallback`. -/
@[simp]
theorem randomDropChannel_one {𝕊 : Type*} (S₀ hatS : Finset 𝕊) (hSub : S₀ ⊆ hatS)
    (fallback : ↥hatS) (hq0 : (0 : ℝ) ≤ 1) (hq1 : (1 : ℝ) ≤ 1) :
    randomDropChannel S₀ hatS hSub fallback 1 hq0 hq1 = fun _ ↦ PMF.pure fallback := by
  ext s s'; simp

/-- Set-valued log-level lifting of a single-letter channel `W : DiscreteChannel ↥S₀ ↥hatS`,
drawing independent outputs `ŝ(s) ~ W(· | s)` for each `s ∈ S₀` and forming the reconstructed
set `{ŝ(s) : s ∈ S₀}`. -/
def liftSetLogPMF {𝕊 : Type*} [DecidableEq 𝕊] {S₀ hatS : Finset 𝕊}
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) : PMF (Finset 𝕊) :=
  (PMF.pi W).map fun f : ↥S₀ → ↥hatS ↦ Finset.univ.image fun s ↦ (f s).1

/-- Definitional unfolding of `liftSetLogPMF`. -/
theorem liftSetLogPMF_def {𝕊 : Type*} [DecidableEq 𝕊] {S₀ hatS : Finset 𝕊}
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    liftSetLogPMF W =
      (PMF.pi W).map fun f : ↥S₀ → ↥hatS ↦ Finset.univ.image fun s ↦ (f s).1 := rfl

/-- Every reconstructed log in the support of `liftSetLogPMF W` is contained in `hatS`. -/
theorem liftSetLogPMF_subset {𝕊 : Type*} [DecidableEq 𝕊] {S₀ hatS : Finset 𝕊}
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) {hatS₀ : Finset 𝕊}
    (hMem : hatS₀ ∈ (liftSetLogPMF W).support) : hatS₀ ⊆ hatS := by
  rw [liftSetLogPMF_def, PMF.mem_support_map_iff] at hMem
  rcases hMem with ⟨f, _, rfl⟩
  intro x hx; rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩; exact (f s).2

/-- **Properties of full logging**: `fullLoggingChannel` achieves mutual information rate
`pmfEntropyBase 2 P₀`, zero expected semantic distortion, zero expected rollback-task loss, and
lifts deterministically to `PMF.pure S₀` with exact closure and rollback preservation. -/
theorem fullLoggingChannel_properties {𝕊 : Type*} [DecidableEq 𝕊] {S₀ hatS : Finset 𝕊}
    (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊) (hSub : S₀ ⊆ hatS) :
    InformationTheory.channelMutualInfo P₀ (fullLoggingChannel S₀ hatS hSub) =
        InformationTheory.pmfEntropyBase 2 P₀ ∧
      InformationTheory.expectedDistortion P₀
        (fullLoggingChannel S₀ hatS hSub) (semanticDist cn S₀) = 0 ∧
      InformationTheory.expectedDistortion P₀
        (fullLoggingChannel S₀ hatS hSub) (rbTaskLoss cn Qrb S₀) = 0 ∧
      liftSetLogPMF (fullLoggingChannel S₀ hatS hSub) = PMF.pure S₀ ∧
      (∀ hatS₀ ∈ (liftSetLogPMF (fullLoggingChannel S₀ hatS hSub)).support,
        hatS₀ = S₀ ∧ cn hatS₀ = cn S₀ ∧
          logTaskLoss cn Qrb S₀ hatS₀ = 0 ∧ logViolIndicator cn Qrb S₀ hatS₀ = 0) := by
  let ι : ↥S₀ → ↥hatS := fun s ↦ ⟨s.1, hSub s.2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥hatS → 𝕊) h)
  have hOut : InformationTheory.channelOutputPMF P₀ (fullLoggingChannel S₀ hatS hSub) =
      P₀.map ι := by
    rw [InformationTheory.channelOutputPMF_def, PMF.map]; rfl
  have hCond : ∑ s : ↥S₀, (P₀ s).toReal *
      InformationTheory.pmfShannonEntropyReal (fullLoggingChannel S₀ hatS hSub s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      rw [fullLoggingChannel_apply, InformationTheory.pmfShannonEntropyReal_pure, mul_zero]
  have hMI : InformationTheory.channelMutualInfo P₀ (fullLoggingChannel S₀ hatS hSub) =
      InformationTheory.pmfEntropyBase 2 P₀ := by
    rw [InformationTheory.channelMutualInfo_def, hOut, hCond, sub_zero,
      InformationTheory.pmfShannonEntropyReal_map_of_injective P₀ hι,
      InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
      ← InformationTheory.pmfShannonEntropyReal_def]
  have hDistSem : InformationTheory.expectedDistortion P₀
      (fullLoggingChannel S₀ hatS hSub) (semanticDist cn S₀) = 0 := by
    rw [InformationTheory.expectedDistortion_def]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    by_cases hs' : s' = ι s
    · subst hs'; rw [semanticDist_self cn S₀ s (hSub s.2), mul_zero]
    · have h0 : fullLoggingChannel S₀ hatS hSub s s' = 0 := by
        rw [fullLoggingChannel_apply, PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hs' h))]
      rw [h0, ENNReal.toReal_zero, mul_zero, zero_mul]
  have hDistRb : InformationTheory.expectedDistortion P₀
      (fullLoggingChannel S₀ hatS hSub) (rbTaskLoss cn Qrb S₀) = 0 := by
    rw [InformationTheory.expectedDistortion_def]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    by_cases hs' : s' = ι s
    · subst hs'; rw [rbTaskLoss_self cn Qrb S₀ s (hSub s.2), mul_zero]
    · have h0 : fullLoggingChannel S₀ hatS hSub s s' = 0 := by
        rw [fullLoggingChannel_apply, PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hs' h))]
      rw [h0, ENNReal.toReal_zero, mul_zero, zero_mul]
  have hLift : liftSetLogPMF (fullLoggingChannel S₀ hatS hSub) = PMF.pure S₀ := by
    have hPi : PMF.pi (fullLoggingChannel S₀ hatS hSub) = PMF.pure ι := by
      ext f
      by_cases hf : f = ι
      · subst hf; rw [PMF.pi_apply, PMF.pure_apply_self]
        refine Finset.prod_eq_one fun s _ ↦ ?_; rw [fullLoggingChannel_apply, PMF.pure_apply_self]
      · rw [PMF.pi_apply, PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hf h))]
        obtain ⟨s, hs⟩ : ∃ s : ↥S₀, f s ≠ ι s := by by_contra! hall; exact hf (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        rw [fullLoggingChannel_apply, PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hs h))]
    have hImg : Finset.univ.image (fun s : ↥S₀ ↦ (ι s).1) = S₀ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, ι]
      exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    ext T
    rw [liftSetLogPMF_def, PMF.map_apply, hPi, tsum_eq_single ι]
    · rw [PMF.pure_apply_self, hImg, PMF.pure_apply]
    · intro f hf; rw [PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hf h)), ite_self]
  refine ⟨hMI, hDistSem, hDistRb, hLift, fun hatS₀ hMem ↦ ?_⟩
  rw [hLift, PMF.support_pure, Set.mem_singleton_iff] at hMem; rw [hMem]
  exact ⟨rfl, rfl, logTaskLoss_self cn Qrb S₀, logViolIndicator_eq_zero_iff.mpr rfl⟩

/-- **Properties of core-only logging**: under admissibility and `semanticCore cn S₀ ⊆ hatS`,
`coreOnlyChannel` has rate equal to the entropy of its output marginal (and at most
`pmfEntropyBase 2 P₀`), zero expected single-symbol semantic distortion and rollback-task loss, and
every set-valued lift `hatS₀` in its support satisfies `semanticCore cn S₀ ⊆ hatS₀ ⊆ hatS`,
preserves the exact closure `cn hatS₀ = cn S₀`, and incurs zero log-level rollback loss and
violation. -/
theorem coreOnlyChannel_properties {𝕊 : Type*} [LinearOrder 𝕊] {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    (hCoreSub : semanticCore cn S₀ ⊆ hatS) (fallback : ↥hatS) :
    InformationTheory.channelMutualInfo P₀ (coreOnlyChannel cn S₀ hatS hCoreSub fallback) =
        InformationTheory.pmfEntropyBase 2
          (InformationTheory.channelOutputPMF P₀ (coreOnlyChannel cn S₀ hatS hCoreSub fallback)) ∧
      InformationTheory.channelMutualInfo P₀ (coreOnlyChannel cn S₀ hatS hCoreSub fallback) ≤
        InformationTheory.pmfEntropyBase 2 P₀ ∧
      InformationTheory.expectedDistortion P₀
        (coreOnlyChannel cn S₀ hatS hCoreSub fallback) (semanticDist cn S₀) = 0 ∧
      InformationTheory.expectedDistortion P₀
        (coreOnlyChannel cn S₀ hatS hCoreSub fallback) (rbTaskLoss cn Qrb S₀) = 0 ∧
      ∀ hatS₀ ∈ (liftSetLogPMF (coreOnlyChannel cn S₀ hatS hCoreSub fallback)).support,
        semanticCore cn S₀ ⊆ hatS₀ ∧ hatS₀ ⊆ hatS ∧ cn hatS₀ = cn S₀ ∧
          logTaskLoss cn Qrb S₀ hatS₀ = 0 ∧ logViolIndicator cn Qrb S₀ hatS₀ = 0 := by
  let W := coreOnlyChannel cn S₀ hatS hCoreSub fallback
  let g : ↥S₀ → ↥hatS :=
    fun s ↦ if hs : s.1 ∈ semanticCore cn S₀ then ⟨s.1, hCoreSub hs⟩ else fallback
  have hWg : ∀ s : ↥S₀, W s = PMF.pure (g s) := fun s ↦ by
    dsimp [W, g, coreOnlyChannel]; split_ifs <;> rfl
  have hCond : ∑ s : ↥S₀, (P₀ s).toReal *
      InformationTheory.pmfShannonEntropyReal (W s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      rw [hWg s, InformationTheory.pmfShannonEntropyReal_pure, mul_zero]
  have hMI : InformationTheory.channelMutualInfo P₀ W =
      InformationTheory.pmfEntropyBase 2 (InformationTheory.channelOutputPMF P₀ W) := by
    rw [InformationTheory.channelMutualInfo_def, hCond, sub_zero,
      InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
      ← InformationTheory.pmfShannonEntropyReal_def]
  have hMI_le : InformationTheory.channelMutualInfo P₀ W ≤
      InformationTheory.pmfEntropyBase 2 P₀ :=
    InformationTheory.channelMutualInfo_le_pmfEntropyBase_two P₀ W
  have hDistSem : InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀) = 0 := by
    rw [InformationTheory.expectedDistortion_def]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    by_cases hs' : s' = g s
    · subst hs'
      by_cases hsCore : s.1 ∈ semanticCore cn S₀
      · have hg : g s = ⟨s.1, hCoreSub hsCore⟩ := by dsimp [g]; split_ifs; rfl
        rw [hg, semanticDist_self cn S₀ s (hCoreSub hsCore), mul_zero]
      · have hsRem : s.1 ∈ semanticRemainder cn S₀ := mem_semanticRemainder_iff.mpr ⟨s.2, hsCore⟩
        rw [semanticDist_redundant_eq_zero hAdm s hsRem (g s), mul_zero]
    · have h0 : W s s' = 0 := by
        rw [hWg s, PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hs' h))]
      rw [h0, ENNReal.toReal_zero, mul_zero, zero_mul]
  have hDistRb : InformationTheory.expectedDistortion P₀ W (rbTaskLoss cn Qrb S₀) = 0 := by
    rw [InformationTheory.expectedDistortion_def]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    by_cases hs' : s' = g s
    · subst hs'
      by_cases hsCore : s.1 ∈ semanticCore cn S₀
      · have hg : g s = ⟨s.1, hCoreSub hsCore⟩ := by dsimp [g]; split_ifs; rfl
        rw [hg, rbTaskLoss_self cn Qrb S₀ s (hCoreSub hsCore), mul_zero]
      · have hsRem : s.1 ∈ semanticRemainder cn S₀ := mem_semanticRemainder_iff.mpr ⟨s.2, hsCore⟩
        rw [rbTaskLoss_redundant_eq_zero hAdm s hsRem (g s), mul_zero]
    · have h0 : W s s' = 0 := by
        rw [hWg s, PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hs' h))]
      rw [h0, ENNReal.toReal_zero, mul_zero, zero_mul]
  refine ⟨hMI, hMI_le, hDistSem, hDistRb, fun hatS₀ hMem ↦ ?_⟩
  have hSubHat : hatS₀ ⊆ hatS := liftSetLogPMF_subset W hMem
  rw [liftSetLogPMF_def, PMF.mem_support_map_iff] at hMem
  rcases hMem with ⟨f, hfSupp, rfl⟩
  rw [PMF.support_pi, Set.mem_univ_pi] at hfSupp
  have hCoreSub' : semanticCore cn S₀ ⊆ Finset.univ.image fun s : ↥S₀ ↦ (f s).1 := by
    intro a ha
    let s : ↥S₀ := ⟨a, semanticCore_subset cn S₀ ha⟩
    have hfs : f s = ⟨a, hCoreSub ha⟩ := by
      have hmemS := hfSupp s; rw [PMF.mem_support_iff] at hmemS
      change (W s) (f s) ≠ 0 at hmemS
      have hg : g s = ⟨a, hCoreSub ha⟩ := by dsimp [g, s]; split_ifs; rfl
      rw [hWg s, hg, PMF.pure_apply] at hmemS
      by_contra hne; exact hmemS (ite_eq_right (fun h ↦ False.elim (hne h)))
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, congrArg (Subtype.val : ↥hatS → 𝕊) hfs⟩
  have hCl : cn (Finset.univ.image fun s : ↥S₀ ↦ (f s).1) = cn S₀ := by
    refine Finset.Subset.antisymm ?_ ?_
    · exact cn.closure_min (hSubHat.trans hAdm.2) (cn.isClosed_closure S₀)
    · rw [← closure_semanticCore cn S₀]; exact cn.monotone hCoreSub'
  have hRb : rbCapability cn Qrb (Finset.univ.image fun s : ↥S₀ ↦ (f s).1) =
      rbCapability cn Qrb S₀ := by
    rw [rbCapability_def, rbCapability_def, hCl]
  exact ⟨hCoreSub', hSubHat, hCl,
    logTaskLoss_eq_zero_iff.mpr (rollbackEquiv_iff.mpr hRb),
    logViolIndicator_eq_zero_iff.mpr hRb⟩

end ChannelsAndLifting

end Papers.arxiv_2606_16592

end
