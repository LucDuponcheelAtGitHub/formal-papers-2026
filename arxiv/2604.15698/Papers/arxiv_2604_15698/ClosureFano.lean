module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v1),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.ConfusableCore

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Closure-Adapted Fano-Type Lower Bounds

Formalization of Section VII.B and Appendix A.7 of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v1`):

- **Closure error probability and binary entropy helpers**:
  `closureErrorIndicator`, `closureErrorProb`, `closureErrorProb_eq_zero_of_atomCore_eq_empty`,
  `closureErrorProb_eq_sum_atomCore`, `closureErrorProb_eq_sourceMass_mul_condPMF`,
  `binEntropyBits`, `mul_binEntropyBits_div_le`, `pmfEntropyBase_sub_channelMutualInfo_le_fano`.
- **Closure-adapted Fano-type lower bounds** (Theorem 7.4):
  - `semantic_fano_tight_of_support_subset_biUnion`: non-erasure core output regime preserving the
    `log₂(|A| - 1)` Fano penalty.
  - `semantic_fano_tight_unconditional`: general erasure-allowing regime on `S_hat ⊆ Cn S_O` with
    the sharp `(|A| + 1)`-ary Fano penalty `ε_{\Cn} log₂ |A|`.
  - `semantic_fano_classical_of_redundantPart_eq_empty`: reduction to the classical Fano
    inequality when `J = ∅`, `S_hat = S_O`, and `R_{\Cn}(s) = {s}`.
- **Example 11.2 counterexample** (`exFanoWeightNNReal`, `exFanoCounterexamplePMF`,
  `exFanoCounterexampleChannel`, `exMinimal_semantic_fano_counterexample`) showing that the
  unadjusted `log₂(|A| - 1)` penalty is violated by constant erasure outputs on redundant symbols.

## Main declarations

- `Papers.arxiv_2604_15698.closureErrorIndicator`,
  `Papers.arxiv_2604_15698.closureErrorProb`,
  `Papers.arxiv_2604_15698.closureErrorProb_eq_zero_of_atomCore_eq_empty`,
  `Papers.arxiv_2604_15698.closureErrorProb_eq_sum_atomCore`,
  `Papers.arxiv_2604_15698.closureErrorProb_eq_sourceMass_mul_condPMF`,
  `Papers.arxiv_2604_15698.binEntropyBits`,
  `Papers.arxiv_2604_15698.pmfEntropyBase_sub_channelMutualInfo_le_fano`,
  `Papers.arxiv_2604_15698.semantic_fano_tight_of_support_subset_biUnion`,
  `Papers.arxiv_2604_15698.semantic_fano_tight_unconditional`,
  `Papers.arxiv_2604_15698.semantic_fano_classical_of_redundantPart_eq_empty`,
  `Papers.arxiv_2604_15698.exMinimal_semantic_fano_counterexample`.

## Source correspondence

- Section VII.B (`main.tex:2057-2124`): Theorem 7.4 (Eq. (7.11), `main.tex:2060-2113`), Remark 7.5
  (`main.tex:2115-2124`), and Appendix A.7 (`main.tex:2975-3078`).

## Formalization notes

- In Theorem 7.4 and Appendix A.7, the estimator `g : \hat S_O → A ∪ \{e\}` takes values in a
  `(|A| + 1)`-element alphabet whenever `\hat S_O` contains an erasure output outside
  `\bigcup_{a ∈ A} R_{\Cn}(a)`. When active core rows are supported on
  `\bigcup_{a ∈ A} R_{\Cn}(a)`, the `|A|`-ary Fano penalty `\epsilon_{\Cn} \log_2(|A| - 1)` holds
  (`semantic_fano_tight_of_support_subset_biUnion`). For general test channels supported on
  `\hat S_O ⊆ \Cn(S_O)` allowing erasure outputs outside `\bigcup_{a ∈ A} R_{\Cn}(a)`, the
  `(|A| + 1)`-ary Fano bound gives `\epsilon_{\Cn} \log_2 |A|`
  (`semantic_fano_tight_unconditional`), while `\epsilon_{\Cn} \log_2(|A| - 1)` is refuted on
  Example 11.2 (`exMinimal_semantic_fano_counterexample`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section VII.B: Closure-adapted Fano-type lower bound
(Theorem 7.4, Appendix A.7) -/

section ClosureAdaptedFanoBound

variable {S : Type*} [DecidableEq S]

/-- Indicator distortion `\mathbf{1}[d_{\Cn}(s_o, \hat s | S_O) > 0]` of a positive closure
distortion event. -/
def closureErrorIndicator (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (s_o s_hat : S) : ℝ :=
  if 0 < closureDistortion Cn S_O s_o s_hat then 1 else 0

theorem closureErrorIndicator_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (s_o s_hat : S) :
    closureErrorIndicator Cn S_O s_o s_hat =
      if 0 < closureDistortion Cn S_O s_o s_hat then 1 else 0 := by
  unfold closureErrorIndicator; rfl

theorem closureErrorIndicator_nonneg (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (s_o s_hat : S) : 0 ≤ closureErrorIndicator Cn S_O s_o s_hat := by
  rw [closureErrorIndicator_def]; split_ifs <;> positivity

theorem closureErrorIndicator_le_one (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (s_o s_hat : S) : closureErrorIndicator Cn S_O s_o s_hat ≤ 1 := by
  rw [closureErrorIndicator_def]; split_ifs <;> linarith

theorem closureDistortion_le_closureErrorIndicator (Cn : ClosureOperator (Finset S))
    (S_O : Finset S) (s_o s_hat : S) :
    closureDistortion Cn S_O s_o s_hat ≤ closureErrorIndicator Cn S_O s_o s_hat := by
  rw [closureErrorIndicator_def]
  split_ifs with h
  · exact closureDistortion_le_one Cn S_O s_o s_hat
  · exact (le_antisymm (not_lt.mp h) (closureDistortion_nonneg Cn S_O s_o s_hat)).le

variable [Fintype S]

/-- Probability `\epsilon_{\Cn} := \Pr[d_{\Cn}(\mathsf{S}_o, \hat{\mathsf{S}}_o | S_O) > 0]` of
positive closure distortion under source `P_O` and test channel `W`. -/
def closureErrorProb (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel S S) : ℝ :=
  expectedDistortion (closureErrorIndicator Cn S_O) P_O W

theorem closureErrorProb_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel S S) :
    closureErrorProb Cn S_O P_O W = expectedDistortion (closureErrorIndicator Cn S_O) P_O W := by
  unfold closureErrorProb; rfl

theorem closureErrorProb_nonneg (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel S S) : 0 ≤ closureErrorProb Cn S_O P_O W :=
  expectedDistortion_nonneg (closureErrorIndicator_nonneg Cn S_O) P_O W

theorem closureErrorProb_le_one (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel S S) : closureErrorProb Cn S_O P_O W ≤ 1 := by
  rw [closureErrorProb_def, expectedDistortion_def]
  calc ∑ s : S, (P_O s).toReal *
        ∑ s_hat : S, (W s s_hat).toReal * closureErrorIndicator Cn S_O s s_hat
      ≤ ∑ s : S, (P_O s).toReal * ∑ s_hat : S, (W s s_hat).toReal * 1 := by
        refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact Finset.sum_le_sum fun s_hat _ ↦ mul_le_mul_of_nonneg_left
          (closureErrorIndicator_le_one Cn S_O s s_hat) ENNReal.toReal_nonneg
    _ = 1 := by simp [(W _).sum_toReal_eq_one, P_O.sum_toReal_eq_one]

theorem expectedDistortion_closureDistortion_le_closureErrorProb
    (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (P_O : PMF S) (W : DiscreteChannel S S) :
    expectedDistortion (closureDistortion Cn S_O) P_O W ≤ closureErrorProb Cn S_O P_O W := by
  rw [closureErrorProb_def, expectedDistortion_def, expectedDistortion_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact Finset.sum_le_sum fun s_hat _ ↦ mul_le_mul_of_nonneg_left
    (closureDistortion_le_closureErrorIndicator Cn S_O s s_hat) ENNReal.toReal_nonneg

/-- When `atomCore Cn S_O order = ∅` and all active channel outputs lie in `S_hat ⊆ Cn S_O`, the
closure error probability vanishes: `closureErrorProb Cn S_O P_O W = 0`. -/
theorem closureErrorProb_eq_zero_of_atomCore_eq_empty {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {W : DiscreteChannel S S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hW_supp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S))
    (hhat_sub : S_hat ⊆ Cn S_O) (hempty : atomCore Cn S_O order = ∅) :
    closureErrorProb Cn S_O P_O W = 0 := by
  rw [closureErrorProb_def, expectedDistortion_eq_zero_iff (closureErrorIndicator_nonneg Cn S_O)]
  intro s hs s_hat hsh
  have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
  have hs_red : s ∈ redundantPart Cn S_O order := by
    rw [redundantPart_def, hempty, sdiff_empty]; exact hs_SO
  have h0 := closureDistortion_eq_zero_of_mem_redundantPart hs_red (hhat_sub (hW_supp s hs hsh))
  simp [closureErrorIndicator_def, h0]

/-- Decomposition of `closureErrorProb` over the irredundant core `atomCore Cn S_O order` when
`S_hat ⊆ Cn S_O`. -/
theorem closureErrorProb_eq_sum_atomCore {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {W : DiscreteChannel S S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hW_supp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S)) (hhat_sub : S_hat ⊆ Cn S_O) :
    closureErrorProb Cn S_O P_O W =
      ∑ a ∈ atomCore Cn S_O order, (P_O a).toReal *
        ∑ s_hat ∈ (zeroDistortionSet Cn S_O S_hat a)ᶜ, (W a s_hat).toReal := by
  set A := atomCore Cn S_O order
  rw [closureErrorProb_def, expectedDistortion_def, ← Finset.sum_add_sum_compl A]
  have hcompl : (∑ s ∈ Aᶜ, (P_O s).toReal *
      ∑ s_hat : S, (W s s_hat).toReal * closureErrorIndicator Cn S_O s s_hat) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    by_cases hs0 : P_O s = 0
    · simp [hs0]
    · have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs0)
      have hs_red : s ∈ redundantPart Cn S_O order :=
        mem_sdiff.mpr ⟨hs_SO, Finset.mem_compl.mp hs⟩
      have hinner : (∑ s_hat : S, (W s s_hat).toReal * closureErrorIndicator Cn S_O s s_hat) = 0 :=
        Finset.sum_eq_zero fun s_hat _ ↦ by
          by_cases hsh : W s s_hat = 0
          · simp [hsh]
          · have hsh_Cn : s_hat ∈ Cn S_O :=
              hhat_sub (hW_supp s hs0 (((W s).mem_support_iff s_hat).mpr hsh))
            simp [closureErrorIndicator_def,
              closureDistortion_eq_zero_of_mem_redundantPart hs_red hsh_Cn]
      rw [hinner, mul_zero]
  rw [hcompl, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha0 : P_O a = 0
  · simp [ha0]
  · congr 1
    rw [← Finset.sum_subset (subset_univ (zeroDistortionSet Cn S_O S_hat a)ᶜ)]
    · refine Finset.sum_congr rfl fun s_hat hsh_c ↦ ?_
      by_cases hW0 : W a s_hat = 0
      · simp [hW0]
      · have hsh_hat : s_hat ∈ S_hat := hW_supp a ha0 (((W a).mem_support_iff s_hat).mpr hW0)
        have hnot0 : closureDistortion Cn S_O a s_hat ≠ 0 := fun h0 ↦
          Finset.mem_compl.mp hsh_c (mem_zeroDistortionSet_iff.mpr ⟨hsh_hat, h0⟩)
        have hpos : 0 < closureDistortion Cn S_O a s_hat :=
          lt_of_le_of_ne (closureDistortion_nonneg Cn S_O a s_hat) hnot0.symm
        simp [closureErrorIndicator_def, hpos]
    · intro s_hat _ hnot_c
      have hmem : s_hat ∈ zeroDistortionSet Cn S_O S_hat a := not_not.mp (by simpa using hnot_c)
      simp [closureErrorIndicator_def, (mem_zeroDistortionSet_iff.mp hmem).2]

/-- Core factorization of `closureErrorProb`: when `0 < sourceMass P_O (atomCore Cn S_O order)` and
`S_hat ⊆ Cn S_O`, `closureErrorProb Cn S_O P_O W = P_A * closureErrorProb Cn S_O π_A W`. -/
theorem closureErrorProb_eq_sourceMass_mul_condPMF {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {W : DiscreteChannel S S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hW_supp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S))
    (hhat_sub : S_hat ⊆ Cn S_O) (hPA : 0 < sourceMass P_O (atomCore Cn S_O order)) :
    closureErrorProb Cn S_O P_O W =
      sourceMass P_O (atomCore Cn S_O order) *
        closureErrorProb Cn S_O (condPMF P_O (atomCore Cn S_O order)) W := by
  set A := atomCore Cn S_O order
  have hcond_supp : (condPMF P_O A).support ⊆ (S_O : Set S) :=
    (support_condPMF_subset hPA).trans (Finset.coe_subset.mpr (atomCore_subset Cn S_O order))
  have hW_cond : ∀ s, condPMF P_O A s ≠ 0 → (W s).support ⊆ (S_hat : Set S) := fun s hs ↦
    hW_supp s ((mem_support_condPMF_iff hPA s).mp (((condPMF P_O A).mem_support_iff s).mpr hs)).2
  rw [closureErrorProb_eq_sum_atomCore hsupp hW_supp hhat_sub,
    closureErrorProb_eq_sum_atomCore hcond_supp hW_cond hhat_sub,
    sum_toReal_mul_eq_sourceMass_mul_sum_condPMF hPA,
    ← Finset.sum_subset (subset_univ A) fun s _ hsA ↦ by
      rw [toReal_condPMF_apply hPA]; simp [hsA]]

/-- Binary Shannon entropy in bits `h_b(p) := Real.binEntropy p / Real.log 2`. -/
def binEntropyBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

theorem binEntropyBits_def (p : ℝ) : binEntropyBits p = Real.binEntropy p / Real.log 2 := by
  unfold binEntropyBits; rfl

@[simp, grind =]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by simp [binEntropyBits_def]

@[simp, grind =]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by simp [binEntropyBits_def]

theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

/-- Jensen concavity scaling inequality `P_A * h_b(ε / P_A) ≤ h_b(ε)` for `0 ≤ ε ≤ P_A ≤ 1` and `0
< P_A`. -/
theorem mul_binEntropyBits_div_le {P_A ε : ℝ} (hPA_pos : 0 < P_A) (hPA_le : P_A ≤ 1)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ P_A) : P_A * binEntropyBits (ε / P_A) ≤ binEntropyBits ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits_def, binEntropyBits_def, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have hmem₁ : ε / P_A ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hε_nn hPA_pos.le, (div_le_one hPA_pos).mpr hε_le⟩
  have hmem₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hineq := Real.strictConcave_binEntropy.concaveOn.2 hmem₁ hmem₀
    hPA_pos.le (sub_nonneg.mpr hPA_le) (add_sub_cancel P_A 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.binEntropy_zero,
    mul_div_cancel₀ ε hPA_pos.ne'] at hineq
  exact hineq

omit [DecidableEq S] in
/-- General single-letter Fano lower bound for any `|α|`-ary input distribution `p : PMF α` (`2 ≤
Fintype.card α`), discrete channel `V : DiscreteChannel α S`, and decision rule `g : S → α`. -/
theorem pmfEntropyBase_sub_channelMutualInfo_le_fano {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (p : PMF α) (V : DiscreteChannel α S) (g : S → α) :
    let pe := ∑ a : α, (p a).toReal * ∑ s_hat : S, if g s_hat ≠ a then (V a s_hat).toReal else 0
    pmfEntropyBase 2 p - channelMutualInfo p V ≤
      binEntropyBits pe + pe * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  intro pe
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let q : PMF (α × S) := channelJointPMF p V; let P : Measure (α × S) := q.toMeasure
  have hU_meas : Measurable (Prod.fst : α × S → α) := measurable_fst
  have hY_meas : Measurable (Prod.snd : α × S → S) := measurable_snd
  have hg_meas : Measurable g := Measurable.of_discrete
  have hmap_fst : P.map Prod.fst = p.toMeasure := by
    dsimp [P, q]; rw [PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_channelJointPMF]
  have hent_U : shannonEntropyRVReal Prod.fst P = pmfShannonEntropyReal p := by
    rw [shannonEntropyRVReal_def, hmap_fst, shannonEntropyReal_toMeasure]
  have hmi_eq : (mutualInfoRV Prod.fst Prod.snd P).toReal =
      Real.log 2 * channelMutualInfo p V := by
    have hid : P.map (fun ω : α × S ↦ (ω.1, ω.2)) = P := Measure.map_id; rw [mutualInfoRV_def, hid]
    have hbr := toReal_mutualInfo_channelJointPMF p V
    dsimp [P, q]; linarith [(div_eq_iff hlog2.ne').mp hbr]
  have herr_eq : P.real {ω : α × S | g ω.2 ≠ ω.1} = pe := by
    classical
    let E : Finset (α × S) := Finset.univ.filter fun ω ↦ g ω.2 ≠ ω.1
    have hE : ({ω : α × S | g ω.2 ≠ ω.1} : Set (α × S)) = (E : Set (α × S)) := by ext ω; simp [E]
    rw [hE, Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
    have hsing : ∀ ω : α × S, (P {ω}).toReal = (p ω.1).toReal * (V ω.1 ω.2).toReal :=
      fun ⟨a, s_hat⟩ ↦ by
        dsimp [P, q]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          channelJointPMF_apply, ENNReal.toReal_mul]
    simp_rw [hsing, Fintype.sum_prod_type]; dsimp [pe]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s_hat _ ↦ by split_ifs <;> simp
  have hfano := condEntropyRVReal_le_binEntropy_add_mul_log (P := P) hcard
    hU_meas.aemeasurable hY_meas.aemeasurable hg_meas
  rw [herr_eq] at hfano
  have hcond_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (P := P) hU_meas.aemeasurable hY_meas.aemeasurable
  rw [hent_U, hmi_eq] at hcond_eq
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, binEntropyBits_def,
    Real.logb]
  have h1 : pmfShannonEntropyReal p - Real.log 2 * channelMutualInfo p V ≤
      Real.binEntropy pe + pe * Real.log ((Fintype.card α : ℝ) - 1) := by linarith
  have h2 := div_le_div_of_nonneg_right h1 hlog2.le
  rw [sub_div, mul_div_cancel_left₀ _ hlog2.ne', add_div, mul_div_assoc] at h2; exact h2

/-- Pullback of `condPMF P_O A` onto the subtype `↥A` when `A` is nonempty. -/
private def condPMFSub (P_O : PMF S) (A : Finset S) (hA : A.Nonempty) : PMF ↥A :=
  (condPMF P_O A).map fun s ↦ if hs : s ∈ A then ⟨s, hs⟩ else ⟨hA.choose, hA.choose_spec⟩

omit [Fintype S] in
private lemma condPMFSub_apply {P_O : PMF S} {A : Finset S} (hA : A.Nonempty)
    (hPA : 0 < sourceMass P_O A) (a : ↥A) : condPMFSub P_O A hA a = condPMF P_O A a.1 := by
  dsimp [condPMFSub]; rw [PMF.map_apply, tsum_eq_single a.1]
  · simp [a.2]
  · intro s hs
    by_cases hsA : s ∈ A
    · have hne : a ≠ ⟨s, hsA⟩ := fun h ↦ hs (congrArg Subtype.val h).symm
      simp [hsA, hne]
    · have hs0 : condPMF P_O A s = 0 :=
        ((condPMF P_O A).apply_eq_zero_iff s).mpr fun hmem ↦ hsA (support_condPMF_subset hPA hmem)
      simp [hs0]

omit [Fintype S] in
private lemma map_val_condPMFSub {P_O : PMF S} {A : Finset S} (hA : A.Nonempty)
    (hPA : 0 < sourceMass P_O A) : (condPMFSub P_O A hA).map Subtype.val = condPMF P_O A := by
  ext s; rw [PMF.map_apply]
  by_cases hsA : s ∈ A
  · rw [tsum_eq_single ⟨s, hsA⟩]
    · simp [condPMFSub_apply hA hPA ⟨s, hsA⟩]
    · intro b hb
      have hne : s ≠ b.1 := fun h ↦ hb (Subtype.ext h.symm)
      simp [hne]
  · have hs0 : condPMF P_O A s = 0 :=
      ((condPMF P_O A).apply_eq_zero_iff s).mpr fun hmem ↦ hsA (support_condPMF_subset hPA hmem)
    rw [hs0]; exact tsum_eq_zero_iff.mpr fun b ↦ by
      have hne : s ≠ b.1 := fun h ↦ hsA (h ▸ b.2)
      simp [hne]

/-- **Closure-adapted Fano lower bound (non-erasure core output regime)**: when `2 ≤ |A|`, `S_hat ⊆
Cn S_O`, `IsCoreDisjoint Cn S_O S_hat order`, and every active core row `(W a).support` (`a ∈ A`,
`P_O a ≠ 0`) is contained in `\bigcup_{b ∈ A} R_{\Cn}(b)`, `I(P_O; W) ≥ P_A H(π_A) - P_A
h_b(ε_{\Cn} / P_A) - ε_{\Cn} log₂(|A| - 1) ≥ P_A H(π_A) - h_b(ε_{\Cn}) - ε_{\Cn} log₂(|A| - 1)`.
-/
theorem semantic_fano_tight_of_support_subset_biUnion {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {W : DiscreteChannel S S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hW_supp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S))
    (hhat_sub : S_hat ⊆ Cn S_O) (hcard : 2 ≤ (atomCore Cn S_O order).card)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order)
    (hbiUnion : ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 → (W a).support ⊆
        (((atomCore Cn S_O order).biUnion (zeroDistortionSet Cn S_O S_hat) : Finset S) : Set S)) :
    let A := atomCore Cn S_O order; let P_A := sourceMass P_O A
    let π_A := condPMF P_O A; let ε_Cn := closureErrorProb Cn S_O P_O W
    P_A * pmfEntropyBase 2 π_A - P_A * binEntropyBits (ε_Cn / P_A) -
        ε_Cn * Real.logb 2 ((A.card : ℝ) - 1) ≤ channelMutualInfo P_O W ∧
      P_A * pmfEntropyBase 2 π_A - binEntropyBits ε_Cn -
        ε_Cn * Real.logb 2 ((A.card : ℝ) - 1) ≤ channelMutualInfo P_O W := by
  dsimp only; set A := atomCore Cn S_O order
  set P_A := sourceMass P_O A; set π_A := condPMF P_O A; set ε_Cn := closureErrorProb Cn S_O P_O W
  have hA_ne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2) hcard)
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · change 0 = P_A at h0
    have hε0 : ε_Cn = 0 := by
      dsimp only [ε_Cn]
      rw [closureErrorProb_eq_sum_atomCore (order := order) hsupp hW_supp hhat_sub]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp [(sourceMass_eq_zero_iff P_O A).mp h0.symm a ha]
    rw [← h0, hε0]; simp only [zero_mul, sub_zero, binEntropyBits_zero]
    exact ⟨channelMutualInfo_nonneg P_O W, channelMutualInfo_nonneg P_O W⟩
  · change 0 < P_A at hPA
    let a₀ : ↥A := ⟨hA_ne.choose, hA_ne.choose_spec⟩; let π_sub : PMF ↥A := condPMFSub P_O A hA_ne
    let W_sub : DiscreteChannel ↥A S := fun a ↦ W a.1
    have hmap_sub : π_sub.map Subtype.val = π_A := map_val_condPMFSub hA_ne hPA
    have hent_sub : pmfEntropyBase 2 π_sub = pmfEntropyBase 2 π_A := by
      rw [pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        ← pmfShannonEntropyReal_def, ← hmap_sub,
        pmfShannonEntropyReal_map_of_injective π_sub Subtype.val_injective]
    have hmi_sub : channelMutualInfo π_sub W_sub = channelMutualInfo π_A W := by
      change channelMutualInfo π_sub (W ∘ Subtype.val) = channelMutualInfo π_A W
      rw [channelMutualInfo_comp_left, hmap_sub]
    let g : S → ↥A := fun s_hat ↦
      if h : ∃ b : ↥A, s_hat ∈ zeroDistortionSet Cn S_O S_hat b.1 then h.choose else a₀
    have hg_spec : ∀ (b : ↥A) {s_hat : S},
        s_hat ∈ zeroDistortionSet Cn S_O S_hat b.1 → g s_hat = b := fun b {s_hat} hmem ↦ by
      dsimp only [g]; split_ifs with hex
      · apply Subtype.ext; by_contra hne
        exact Finset.disjoint_left.mp ((isCoreDisjoint_iff.mp hdisj) hex.choose.1
          hex.choose.2 b.1 b.2 hne) hex.choose_spec hmem
      · exact False.elim (hex ⟨b, hmem⟩)
    have hfac : ε_Cn = P_A * closureErrorProb Cn S_O π_A W :=
      closureErrorProb_eq_sourceMass_mul_condPMF hsupp hW_supp hhat_sub hPA
    have hpe_eq : (∑ a : ↥A, (π_sub a).toReal *
        ∑ s_hat : S, if g s_hat ≠ a then (W_sub a s_hat).toReal else 0) = ε_Cn / P_A := by
      rw [(div_eq_iff hPA.ne').mpr (hfac.trans (mul_comm _ _))]
      have hcond_supp : π_A.support ⊆ (S_O : Set S) :=
        (support_condPMF_subset hPA).trans (Finset.coe_subset.mpr (atomCore_subset Cn S_O order))
      have hW_cond : ∀ s, π_A s ≠ 0 → (W s).support ⊆ (S_hat : Set S) := fun s hs ↦
        hW_supp s ((mem_support_condPMF_iff hPA s).mp ((π_A.mem_support_iff s).mpr hs)).2
      rw [closureErrorProb_eq_sum_atomCore (order := order) hcond_supp hW_cond hhat_sub,
        ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [condPMFSub_apply hA_ne hPA a]
      by_cases haπ : condPMF P_O A a.1 = 0
      · simp [π_A, haπ]
      · congr 1
        have ha0 : P_O a.1 ≠ 0 :=
          ((mem_support_condPMF_iff hPA a.1).mp (((condPMF P_O A).mem_support_iff a.1).mpr haπ)).2
        rw [← Finset.sum_subset (subset_univ (zeroDistortionSet Cn S_O S_hat a.1)ᶜ)]
        · refine Finset.sum_congr rfl fun s_hat hsh_c ↦ ?_
          by_cases hW0 : W a.1 s_hat = 0
          · simp [W_sub, hW0]
          · have hmem_bi : s_hat ∈ A.biUnion (zeroDistortionSet Cn S_O S_hat) :=
              hbiUnion a.1 a.2 ha0 (((W a.1).mem_support_iff s_hat).mpr hW0)
            obtain ⟨b, hbA, hb_mem⟩ := Finset.mem_biUnion.mp hmem_bi
            have hne : g s_hat ≠ a := by
              rw [hg_spec ⟨b, hbA⟩ hb_mem]
              intro heq
              exact Finset.mem_compl.mp hsh_c (congrArg Subtype.val heq ▸ hb_mem)
            simp [W_sub, hne]
        · intro s_hat _ hnot_c
          simp [hg_spec a (not_not.mp (by simpa using hnot_c))]
    have hcard_sub : 2 ≤ Fintype.card ↥A := by rwa [Fintype.card_coe]
    have hfano := pmfEntropyBase_sub_channelMutualInfo_le_fano hcard_sub π_sub W_sub g
    dsimp only at hfano; rw [hent_sub, hmi_sub, hpe_eq, Fintype.card_coe] at hfano
    have hmul := mul_le_mul_of_nonneg_left hfano hPA.le
    have hcore_mi := mul_channelMutualInfo_condPMF_le P_O A W
    have h1 : P_A * pmfEntropyBase 2 π_A - P_A * binEntropyBits (ε_Cn / P_A) -
        ε_Cn * Real.logb 2 ((A.card : ℝ) - 1) ≤ channelMutualInfo P_O W := by
      have hmul_div : P_A * (ε_Cn / P_A * Real.logb 2 ((A.card : ℝ) - 1)) =
          ε_Cn * Real.logb 2 ((A.card : ℝ) - 1) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hPA.ne']
      linarith
    have hε_le_PA : ε_Cn ≤ P_A := by
      rw [hfac]; exact mul_le_of_le_one_right hPA.le (closureErrorProb_le_one Cn S_O π_A W)
    have hjensen := mul_binEntropyBits_div_le hPA (sourceMass_le_one P_O A)
      (closureErrorProb_nonneg Cn S_O P_O W) hε_le_PA
    exact ⟨h1, by linarith⟩

/-- **Closure-adapted Fano lower bound (general erasure-allowing regime)**: for all test channels
supported on `S_hat ⊆ Cn S_O` when `1 ≤ |A|` and `IsCoreDisjoint Cn S_O S_hat order`, `I(P_O; W) ≥
P_A H(π_A) - P_A h_b(ε_{\Cn} / P_A) - ε_{\Cn} log₂ |A| ≥ P_A H(π_A) - h_b(ε_{\Cn}) - ε_{\Cn} log₂
|A|`. -/
theorem semantic_fano_tight_unconditional {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {W : DiscreteChannel S S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hW_supp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S))
    (hhat_sub : S_hat ⊆ Cn S_O) (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    let A := atomCore Cn S_O order
    let P_A := sourceMass P_O A; let π_A := condPMF P_O A
    let ε_Cn := closureErrorProb Cn S_O P_O W
    P_A * pmfEntropyBase 2 π_A - P_A * binEntropyBits (ε_Cn / P_A) -
        ε_Cn * Real.logb 2 A.card ≤ channelMutualInfo P_O W ∧
      P_A * pmfEntropyBase 2 π_A - binEntropyBits ε_Cn -
        ε_Cn * Real.logb 2 A.card ≤ channelMutualInfo P_O W := by
  dsimp only; set A := atomCore Cn S_O order
  set P_A := sourceMass P_O A; set π_A := condPMF P_O A; set ε_Cn := closureErrorProb Cn S_O P_O W
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · change 0 = P_A at h0
    have hε0 : ε_Cn = 0 := by
      dsimp only [ε_Cn]
      rw [closureErrorProb_eq_sum_atomCore (order := order) hsupp hW_supp hhat_sub]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp [(sourceMass_eq_zero_iff P_O A).mp h0.symm a ha]
    rw [← h0, hε0]; simp only [zero_mul, sub_zero, binEntropyBits_zero]
    exact ⟨channelMutualInfo_nonneg P_O W, channelMutualInfo_nonneg P_O W⟩
  · change 0 < P_A at hPA
    let a₀ : ↥A := ⟨hA_ne.choose, hA_ne.choose_spec⟩; let π_sub : PMF ↥A := condPMFSub P_O A hA_ne
    let π_opt : PMF (Option ↥A) := π_sub.map Option.some
    let W_opt : DiscreteChannel (Option ↥A) S := fun o ↦ Option.casesOn o (W a₀.1) (fun a ↦ W a.1)
    have hmap_sub : π_sub.map Subtype.val = π_A := map_val_condPMFSub hA_ne hPA
    have hent_opt : pmfEntropyBase 2 π_opt = pmfEntropyBase 2 π_A := by
      rw [pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        ← pmfShannonEntropyReal_def,
        pmfShannonEntropyReal_map_of_injective π_sub (Option.some_injective ↥A), ← hmap_sub,
        pmfShannonEntropyReal_map_of_injective π_sub Subtype.val_injective]
    have hmi_opt : channelMutualInfo π_opt W_opt = channelMutualInfo π_A W := by
      rw [← channelMutualInfo_comp_left π_sub W_opt Option.some]
      change channelMutualInfo π_sub (W ∘ Subtype.val) = channelMutualInfo π_A W
      rw [channelMutualInfo_comp_left, hmap_sub]
    have hπ_opt_none : (π_opt none).toReal = 0 := by
      have h0 : π_opt none = 0 := by
        rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun a ↦ by simp
      simp [h0]
    have hπ_opt_some : ∀ a : ↥A, (π_opt (some a)).toReal = (π_A a.1).toReal := fun a ↦ by
      have h1 : π_opt (some a) = π_sub a := by
        rw [PMF.map_apply, tsum_eq_single a]
        · simp
        · intro b hb; simp [hb.symm]
      rw [h1, condPMFSub_apply hA_ne hPA a]
    let g_opt : S → Option ↥A := fun s_hat ↦
      if h : ∃ b : ↥A, s_hat ∈ zeroDistortionSet Cn S_O S_hat b.1 then some h.choose else none
    have hg_iff : ∀ (a : ↥A) {s_hat : S},
        g_opt s_hat = some a ↔ s_hat ∈ zeroDistortionSet Cn S_O S_hat a.1 := fun a {s_hat} ↦ by
      dsimp only [g_opt]; split_ifs with hex
      · simp only [Option.some.injEq]
        refine ⟨fun heq ↦ heq ▸ hex.choose_spec, fun hmem ↦ ?_⟩
        apply Subtype.ext; by_contra hne
        exact Finset.disjoint_left.mp ((isCoreDisjoint_iff.mp hdisj) hex.choose.1
          hex.choose.2 a.1 a.2 hne) hex.choose_spec hmem
      · refine ⟨fun h ↦ (by cases h), fun hmem ↦ False.elim (hex ⟨a, hmem⟩)⟩
    have hfac : ε_Cn = P_A * closureErrorProb Cn S_O π_A W :=
      closureErrorProb_eq_sourceMass_mul_condPMF hsupp hW_supp hhat_sub hPA
    have hpe_eq : (∑ o : Option ↥A, (π_opt o).toReal *
        ∑ s_hat : S, if g_opt s_hat ≠ o then (W_opt o s_hat).toReal else 0) = ε_Cn / P_A := by
      rw [Fintype.sum_option, hπ_opt_none, zero_mul, zero_add,
        (div_eq_iff hPA.ne').mpr (hfac.trans (mul_comm _ _))]
      have hcond_supp : π_A.support ⊆ (S_O : Set S) :=
        (support_condPMF_subset hPA).trans (Finset.coe_subset.mpr (atomCore_subset Cn S_O order))
      have hW_cond : ∀ s, π_A s ≠ 0 → (W s).support ⊆ (S_hat : Set S) := fun s hs ↦
        hW_supp s ((mem_support_condPMF_iff hPA s).mp ((π_A.mem_support_iff s).mpr hs)).2
      rw [closureErrorProb_eq_sum_atomCore (order := order) hcond_supp hW_cond hhat_sub,
        ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hπ_opt_some a]; congr 1
      rw [← Finset.sum_subset (subset_univ (zeroDistortionSet Cn S_O S_hat a.1)ᶜ)]
      · refine Finset.sum_congr rfl fun s_hat hsh_c ↦ ?_
        have hne : g_opt s_hat ≠ some a :=
          fun heq ↦ Finset.mem_compl.mp hsh_c ((hg_iff a).mp heq)
        simp [W_opt, hne]
      · intro s_hat _ hnot_c
        simp [(hg_iff a).mpr (not_not.mp (by simpa using hnot_c))]
    have hcard_opt : 2 ≤ Fintype.card (Option ↥A) := by
      rw [Fintype.card_option, Fintype.card_coe]; exact Nat.succ_le_succ hA_ne.card_pos
    have hfano := pmfEntropyBase_sub_channelMutualInfo_le_fano hcard_opt π_opt W_opt g_opt
    dsimp only at hfano
    have hcard_sub_one : ((Fintype.card (Option ↥A) : ℝ) - 1) = (A.card : ℝ) := by
      rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [hent_opt, hmi_opt, hpe_eq, hcard_sub_one] at hfano
    have hmul := mul_le_mul_of_nonneg_left hfano hPA.le
    have hcore_mi := mul_channelMutualInfo_condPMF_le P_O A W
    have h1 : P_A * pmfEntropyBase 2 π_A - P_A * binEntropyBits (ε_Cn / P_A) -
        ε_Cn * Real.logb 2 A.card ≤ channelMutualInfo P_O W := by
      have hmul_div : P_A * (ε_Cn / P_A * Real.logb 2 A.card) = ε_Cn * Real.logb 2 A.card := by
        rw [← mul_assoc, mul_div_cancel₀ _ hPA.ne']
      linarith
    have hε_le_PA : ε_Cn ≤ P_A := by
      rw [hfac]; exact mul_le_of_le_one_right hPA.le (closureErrorProb_le_one Cn S_O π_A W)
    have hjensen := mul_binEntropyBits_div_le hPA (sourceMass_le_one P_O A)
      (closureErrorProb_nonneg Cn S_O P_O W) hε_le_PA
    exact ⟨h1, by linarith⟩

/-- **Classical Fano specialization** (Theorem 7.4, `main.tex:2094-2097`): when `J = ∅`,
`S_hat = S_O`, `2 ≤ |S_O|`, and `R_{\Cn}(s) = {s}` for every `s ∈ S_O`, Assumption 3.1 holds
automatically, `closureErrorProb Cn S_O P_O W` equals the classical symbolwise error probability
`expectedDistortion hammingDistortion P_O W`, and `semantic_fano_tight_of_support_subset_biUnion`
reduces to `H(P_O) - h_b(ε) - ε log₂(|S_O| - 1) ≤ I(P_O; W)`. -/
theorem semantic_fano_classical_of_redundantPart_eq_empty {Cn : ClosureOperator (Finset S)}
    {S_O : Finset S} {order : List S} {P_O : PMF S} {W : DiscreteChannel S S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hW_supp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_O : Set S))
    (hcard : 2 ≤ S_O.card) (hJ : redundantPart Cn S_O order = ∅)
    (hR : ∀ s ∈ S_O, zeroDistortionSet Cn S_O S_O s = {s}) :
    let ε := expectedDistortion hammingDistortion P_O W
    closureErrorProb Cn S_O P_O W = ε ∧
      pmfEntropyBase 2 P_O - binEntropyBits ε - ε * Real.logb 2 ((S_O.card : ℝ) - 1) ≤
        channelMutualInfo P_O W := by
  have hA_eq : atomCore Cn S_O order = S_O := by
    have h := atomCore_union_redundantPart Cn S_O order
    rwa [hJ, union_empty] at h
  have hdisj : IsCoreDisjoint Cn S_O S_O order := isCoreDisjoint_iff.mpr fun a₁ ha₁ a₂ ha₂ hne ↦ by
    rw [hA_eq] at ha₁ ha₂; rw [hR a₁ ha₁, hR a₂ ha₂]
    exact Finset.disjoint_singleton.mpr hne
  have hbiUnion : ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 → (W a).support ⊆
      (((atomCore Cn S_O order).biUnion (zeroDistortionSet Cn S_O S_O) : Finset S) : Set S) :=
    fun a _ ha0 s_hat hs_hat ↦ by
      have hs_SO : s_hat ∈ S_O := hW_supp a ha0 hs_hat
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨s_hat, hA_eq.symm ▸ hs_SO, self_mem_zeroDistortionSet hs_SO⟩)
  have hε : closureErrorProb Cn S_O P_O W = expectedDistortion hammingDistortion P_O W := by
    rw [closureErrorProb_eq_sum_atomCore (order := order) hsupp hW_supp (Cn.le_closure S_O), hA_eq,
      expectedDistortion_def, ← Finset.sum_subset (subset_univ S_O)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1
      rw [hR s hs, ← Finset.sum_subset (subset_univ ({s} : Finset S)ᶜ)]
      · refine Finset.sum_congr rfl fun s_hat hsh ↦ ?_
        have hne : s ≠ s_hat := Ne.symm (Finset.mem_singleton.not.mp (Finset.mem_compl.mp hsh))
        simp [hne]
      · intro s_hat _ hnot
        have heq : s_hat = s := Finset.mem_singleton.mp (not_not.mp (by simpa using hnot))
        simp [heq]
    · intro s _ hs_not
      have hs0 : P_O s = 0 := by
        by_contra hne; exact hs_not (hsupp ((P_O.mem_support_iff s).mpr hne))
      simp [hs0]
  have hfano := (semantic_fano_tight_of_support_subset_biUnion hsupp hW_supp (Cn.le_closure S_O)
    (by rwa [hA_eq]) hdisj hbiUnion).2
  rw [hA_eq, sourceMass_eq_one_of_support_subset hsupp,
    condPMF_eq_self_of_support_subset hsupp, one_mul, hε] at hfano
  exact ⟨hε, hfano⟩

/-! ### Concrete counterexample to the unadjusted `log₂(|A| - 1)` Fano penalty under erasure
outputs -/

/-- Probability weights `(2/5, 2/5, 1/5)` on `ExThreeStmt = Fin 3`. -/
def exFanoWeightNNReal : ExThreeStmt → ℝ≥0
  | 0 => 2 / 5
  | 1 => 2 / 5
  | 2 => 1 / 5

/-- Full-support probability mass function on `S_O = {0, 1, 2}` assigning mass `2/5` to each core
symbol `0, 1` and mass `1/5` to the redundant consequence `2`. -/
def exFanoCounterexamplePMF : PMF ExThreeStmt :=
  PMF.ofFintype (fun s ↦ (exFanoWeightNNReal s : ℝ≥0∞)) (by
    rw [Fin.sum_univ_three]
    change ((2 / 5 : ℝ≥0) : ℝ≥0∞) + ((2 / 5 : ℝ≥0) : ℝ≥0∞) + ((1 / 5 : ℝ≥0) : ℝ≥0∞) = 1
    norm_cast; norm_num)

@[simp, grind =]
theorem toReal_exFanoCounterexamplePMF (s : ExThreeStmt) :
    (exFanoCounterexamplePMF s).toReal = (exFanoWeightNNReal s : ℝ) := by
  change ((exFanoWeightNNReal s : ℝ≥0∞)).toReal = _
  exact ENNReal.coe_toReal (exFanoWeightNNReal s)

/-- Constant test channel on `ExThreeStmt = Fin 3` mapping every input symbol to the redundant
statement `2 ∈ S_O`. -/
def exFanoCounterexampleChannel : DiscreteChannel ExThreeStmt ExThreeStmt := fun _ ↦ PMF.pure 2

/-- On Example 11.2 (`exMinimalClosure`, `S_O = S_hat = {0, 1, 2}`, `A = {0, 1}`), the full-support
source `exFanoCounterexamplePMF` and constant erasure test channel `exFanoCounterexampleChannel`
satisfy all hypotheses of the closure-adapted Fano theorem (`S_hat ⊆ exMinimalClosure S_O`,
`IsCoreDisjoint`, `|A| = 2`), have mutual information `0` and closure error probability `ε_{\Cn} =
4 / 5`, and strictly violate the unadjusted `|A| - 1` Fano lower bound `P_A H(π_A) - h_b(ε_{\Cn}) -
ε_{\Cn} log₂(|A| - 1) = 4 / 5 - h_b(4 / 5) > 0 = I(S_o; \hat S_o)`. -/
theorem exMinimal_semantic_fano_counterexample :
    let S_O : Finset ExThreeStmt := {0, 1, 2}
    let A := atomCore exMinimalClosure S_O [0, 1, 2]; let P_O := exFanoCounterexamplePMF
    let W := exFanoCounterexampleChannel; let ε_Cn := closureErrorProb exMinimalClosure S_O P_O W
    P_O.support = (S_O : Set ExThreeStmt) ∧
      (∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_O : Set ExThreeStmt)) ∧
      S_O ⊆ exMinimalClosure S_O ∧
      IsCoreDisjoint exMinimalClosure S_O S_O [0, 1, 2] ∧
      A.card = 2 ∧
      channelMutualInfo P_O W = 0 ∧
      ε_Cn = 4 / 5 ∧
      channelMutualInfo P_O W <
        sourceMass P_O A * pmfEntropyBase 2 (condPMF P_O A) -
          binEntropyBits ε_Cn - ε_Cn * Real.logb 2 ((A.card : ℝ) - 1) := by
  dsimp only; set S_O : Finset ExThreeStmt := {0, 1, 2}
  set A := atomCore exMinimalClosure S_O [0, 1, 2]
  have hA_eq : A = {0, 1} := exMinimalClosure_atomCore.1
  have hA_card : A.card = 2 := by rw [hA_eq]; decide
  have hA_ne : A.Nonempty := ⟨0, by rw [hA_eq]; decide⟩
  have hsupp : exFanoCounterexamplePMF.support = (S_O : Set ExThreeStmt) := by
    ext s
    have hpos : 0 < (exFanoCounterexamplePMF s).toReal := by
      rw [toReal_exFanoCounterexamplePMF]; fin_cases s <;> simp [exFanoWeightNNReal]
    have hne0 : exFanoCounterexamplePMF s ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    have hmem_S : s ∈ S_O := by fin_cases s <;> decide
    simp [PMF.mem_support_iff, hne0, hmem_S]
  have hW_supp : ∀ s, exFanoCounterexamplePMF s ≠ 0 →
      (exFanoCounterexampleChannel s).support ⊆ (S_O : Set ExThreeStmt) := by
    intro s _ y hy
    have hy2 : y = 2 := by simpa [exFanoCounterexampleChannel] using hy
    subst hy2; decide
  have hI0 : channelMutualInfo exFanoCounterexamplePMF exFanoCounterexampleChannel = 0 := by
    have hout : channelOutputPMF exFanoCounterexamplePMF exFanoCounterexampleChannel =
        PMF.pure 2 := PMF.bind_const _ _
    simp [channelMutualInfo_def, hout, exFanoCounterexampleChannel]
  have hPA : sourceMass exFanoCounterexamplePMF A = 4 / 5 := by
    rw [sourceMass_def, hA_eq, Finset.sum_pair (by decide),
      toReal_exFanoCounterexamplePMF, toReal_exFanoCounterexamplePMF]
    simp [exFanoWeightNNReal]; norm_num
  have hPA_pos : 0 < sourceMass exFanoCounterexamplePMF A := by rw [hPA]; norm_num
  have hR0 : zeroDistortionSet exMinimalClosure S_O S_O 0 = {0} := by
    ext x; simp only [mem_zeroDistortionSet_iff, closureDistortion_eq_zero_iff]; revert x; decide
  have hR1 : zeroDistortionSet exMinimalClosure S_O S_O 1 = {1} := by
    ext x; simp only [mem_zeroDistortionSet_iff, closureDistortion_eq_zero_iff]; revert x; decide
  have hε : closureErrorProb exMinimalClosure S_O exFanoCounterexamplePMF
      exFanoCounterexampleChannel = 4 / 5 := by
    rw [closureErrorProb_eq_sum_atomCore hsupp.subset hW_supp (exMinimalClosure.le_closure S_O)]
    change ∑ a ∈ A, (exFanoCounterexamplePMF a).toReal *
      ∑ s_hat ∈ (zeroDistortionSet exMinimalClosure S_O S_O a)ᶜ,
        (exFanoCounterexampleChannel a s_hat).toReal = 4 / 5
    rw [hA_eq, Finset.sum_pair (by decide), hR0, hR1]
    have hc0 : ({0} : Finset ExThreeStmt)ᶜ = {1, 2} := by decide
    have hc1 : ({1} : Finset ExThreeStmt)ᶜ = {0, 2} := by decide
    rw [hc0, hc1, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      toReal_exFanoCounterexamplePMF, toReal_exFanoCounterexamplePMF]
    simp [exFanoCounterexampleChannel, exFanoWeightNNReal]; norm_num
  have hcond_eq : condPMF exFanoCounterexamplePMF A = uniformOnFinset A hA_ne := by
    ext s; apply (ENNReal.toReal_eq_toReal_iff' ((condPMF _ _).apply_ne_top s)
      ((uniformOnFinset _ _).apply_ne_top s)).mp
    rw [toReal_condPMF_apply hPA_pos, toReal_uniformOnFinset_apply, hPA, hA_card]
    fin_cases s <;>
      simp [A, hA_eq, toReal_exFanoCounterexamplePMF, exFanoWeightNNReal] <;> norm_num
  have hent_A : pmfEntropyBase 2 (condPMF exFanoCounterexamplePMF A) = 1 := by
    rw [hcond_eq, pmfEntropyBase_two_uniformOnFinset, hA_card, Nat.cast_ofNat, Real.logb,
      div_self (Real.log_pos (by norm_num)).ne']
  have hbin_lt : binEntropyBits (4 / 5) < 4 / 5 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [binEntropyBits_def, div_lt_iff₀ hlog2]
    have hbin_eq : Real.binEntropy (4 / 5) = (5 * Real.log 5 - 8 * Real.log 2) / 5 := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        show (1 - 4 / 5 : ℝ) = 1 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_one,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      ring
    rw [hbin_eq, div_lt_iff₀ (by norm_num : (0 : ℝ) < 5)]
    have hpow : 5 * Real.log 5 < 12 * Real.log 2 := by
      have h1 : 5 * Real.log 5 = Real.log ((5 : ℝ) ^ (5 : ℕ)) := by
        rw [Real.log_pow, Nat.cast_ofNat]
      have h2 : 12 * Real.log 2 = Real.log ((2 : ℝ) ^ (12 : ℕ)) := by
        rw [Real.log_pow, Nat.cast_ofNat]
      rw [h1, h2]; exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  refine ⟨hsupp, hW_supp, exMinimalClosure.le_closure S_O, exMinimalClosure_isCoreDisjoint,
    hA_card, hI0, hε, ?_⟩
  rw [hI0, hPA, hent_A, hε, hA_card, Nat.cast_ofNat,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one]
  linarith

end ClosureAdaptedFanoBound

end Papers.arxiv_2604_15698

end
