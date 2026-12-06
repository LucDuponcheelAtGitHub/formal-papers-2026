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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2604_15698.ExactZeroRate

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Decomposition of the Full Rate–Distortion Function

Formalization of Section V and Appendix A.3 of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v1`):

- **Monotonicity and convexity of `rateDistortion`**:
  `sourceMass_mul_expectedDistortion_condPMF_le`, `rateDistortion_antitone_on`,
  `channelMix_mem_feasibleTestChannels`, `rateDistortion_mix_le`, `convexOn_rateDistortion`.
- **Core decomposition of the full rate–distortion function** (Section V, Appendix A.3):
  Definition 5.1 (`coreRateDistortion`, `coreRateDistortionEReal`),
  `expectedDistortion_eq_sourceMass_mul_condPMF`, `expectedDistortion_congr_on_atomCore`,
  Theorem 5.1 (`semanticRateDistortion_eq_mul_coreRateDistortion`,
  `semanticRateDistortion_eq_mul_coreRateDistortion_of_subset_closure`,
  `semanticRateDistortionEReal_eq_mul_coreRateDistortionEReal`,
  `semanticRateDistortionEReal_eq_mul_coreRateDistortionEReal_of_subset_closure`,
  `coreRateDistortion_zero_eq_pmfEntropyBase`, `semanticRateDistortion_antitone_on`,
  `coreRateDistortion_antitone_on`, `convexOn_semanticRateDistortion`,
  `convexOn_coreRateDistortion`).

## Main declarations

- `Papers.arxiv_2604_15698.rateDistortion_antitone_on`,
  `Papers.arxiv_2604_15698.convexOn_rateDistortion`,
  `Papers.arxiv_2604_15698.coreRateDistortion`,
  `Papers.arxiv_2604_15698.coreRateDistortionEReal`,
  `Papers.arxiv_2604_15698.expectedDistortion_eq_sourceMass_mul_condPMF`,
  `Papers.arxiv_2604_15698.semanticRateDistortion_eq_mul_coreRateDistortion`,
  `Papers.arxiv_2604_15698.semanticRateDistortion_eq_mul_coreRateDistortion_of_subset_closure`,
  `Papers.arxiv_2604_15698.semanticRateDistortionEReal_eq_mul_coreRateDistortionEReal`,
  `Papers.arxiv_2604_15698.coreRateDistortion_zero_eq_pmfEntropyBase`,
  `Papers.arxiv_2604_15698.convexOn_semanticRateDistortion`,
  `Papers.arxiv_2604_15698.convexOn_coreRateDistortion`.

## Source correspondence

- Section V (`main.tex:1128-1225`) and Appendix A.3 (`main.tex:2523-2698`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section V: Core decomposition of the full rate–distortion function -/

section CoreRateDistortionDecomposition

variable {S : Type*} [Fintype S]

/-- For a nonnegative distortion `d`, the weighted core distortion is at most the full expected
distortion:
`sourceMass P_O B * expectedDistortion d (condPMF P_O B) W ≤ expectedDistortion d P_O W`. -/
theorem sourceMass_mul_expectedDistortion_condPMF_le {d : S → S → ℝ}
    (hd : ∀ s s_hat, 0 ≤ d s s_hat) (P_O : PMF S) (B : Finset S) (W : DiscreteChannel S S) :
    sourceMass P_O B * expectedDistortion d (condPMF P_O B) W ≤ expectedDistortion d P_O W := by
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O B) with h0 | hB
  · rw [← h0, zero_mul]; exact expectedDistortion_nonneg hd P_O W
  · rw [expectedDistortion_def, ← sum_toReal_mul_eq_sourceMass_mul_sum_condPMF hB,
      expectedDistortion_def]
    exact Finset.sum_le_univ_sum_of_nonneg fun s ↦ mul_nonneg ENNReal.toReal_nonneg <|
      Finset.sum_nonneg fun s_hat _ ↦ mul_nonneg ENNReal.toReal_nonneg (hd s s_hat)

/-- **Monotonicity (antitonicity) of `rateDistortion`**: if `D₁ ≤ D₂` and the feasible channel set
at `D₁` is nonempty, then `rateDistortion S_hat d P_O D₂ ≤ rateDistortion S_hat d P_O D₁`. -/
theorem rateDistortion_antitone_on {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S}
    {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) (hne : (feasibleTestChannels S_hat d P_O D₁).Nonempty) :
    rateDistortion S_hat d P_O D₂ ≤ rateDistortion S_hat d P_O D₁ := by
  rw [rateDistortion_def, rateDistortion_def]
  exact csInf_le_csInf (bddBelow_image_channelMutualInfo P_O _) (hne.image _)
    (Set.image_mono fun _ h ↦ by
      rw [mem_feasibleTestChannels_iff] at h ⊢
      exact ⟨h.1, h.2.trans hD⟩)

/-- **Convex mixture feasibility**: if `W₁` is feasible at distortion `D₁` and `W₂` is feasible at
distortion `D₂`, then `channelMix hab W₁ W₂` is feasible at distortion `a * D₁ + b * D₂`. -/
theorem channelMix_mem_feasibleTestChannels {a b : ℝ≥0} (hab : a + b = 1)
    {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S} {D₁ D₂ : ℝ} {W₁ W₂ : DiscreteChannel S S}
    (hW₁ : W₁ ∈ feasibleTestChannels S_hat d P_O D₁)
    (hW₂ : W₂ ∈ feasibleTestChannels S_hat d P_O D₂) :
    channelMix hab W₁ W₂ ∈ feasibleTestChannels S_hat d P_O ((a : ℝ) * D₁ + (b : ℝ) * D₂) := by
  rw [mem_feasibleTestChannels_iff] at hW₁ hW₂ ⊢
  refine ⟨fun s hs y hy ↦ ?_, ?_⟩
  · rw [channelMix_apply, PMF.mem_support_iff, PMF.mix_apply] at hy
    by_cases h1 : W₁ s y = 0
    · have h2 : W₂ s y ≠ 0 := fun h2 ↦ hy (by simp [h1, h2])
      exact hW₂.1 s hs (((W₂ s).mem_support_iff y).mpr h2)
    · exact hW₁.1 s hs (((W₁ s).mem_support_iff y).mpr h1)
  · rw [expectedDistortion_channelMix hab d P_O W₁ W₂]
    exact add_le_add (mul_le_mul_of_nonneg_left hW₁.2 a.coe_nonneg)
      (mul_le_mul_of_nonneg_left hW₂.2 b.coe_nonneg)

/-- **Convexity inequality for `rateDistortion`** on the feasible distortion domain. -/
theorem rateDistortion_mix_le {a b : ℝ≥0} (hab : a + b = 1)
    {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S} {D₁ D₂ : ℝ}
    (hne₁ : (feasibleTestChannels S_hat d P_O D₁).Nonempty)
    (hne₂ : (feasibleTestChannels S_hat d P_O D₂).Nonempty) :
    rateDistortion S_hat d P_O ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
      (a : ℝ) * rateDistortion S_hat d P_O D₁ + (b : ℝ) * rateDistortion S_hat d P_O D₂ := by
  have hstep1 : ∀ W₂ ∈ feasibleTestChannels S_hat d P_O D₂,
      rateDistortion S_hat d P_O ((a : ℝ) * D₁ + (b : ℝ) * D₂) -
        (b : ℝ) * channelMutualInfo P_O W₂ ≤ (a : ℝ) * rateDistortion S_hat d P_O D₁ := by
    intro W₂ hW₂
    rcases eq_or_lt_of_le (a.coe_nonneg) with ha0 | ha_pos
    · obtain ⟨W₁, hW₁⟩ := hne₁
      have hI := (rateDistortion_le_of_mem (channelMix_mem_feasibleTestChannels hab hW₁ hW₂)).trans
        (channelMutualInfo_channelMix_le hab P_O W₁ W₂)
      rw [← ha0] at hI ⊢; linarith
    · rw [← div_le_iff₀' ha_pos]
      conv_rhs => rw [rateDistortion_def]
      refine le_csInf (hne₁.image _) ?_
      rintro _ ⟨W₁, hW₁, rfl⟩
      rw [div_le_iff₀' ha_pos, sub_le_iff_le_add]
      exact (rateDistortion_le_of_mem (channelMix_mem_feasibleTestChannels hab hW₁ hW₂)).trans
        (channelMutualInfo_channelMix_le hab P_O W₁ W₂)
  rcases eq_or_lt_of_le (b.coe_nonneg) with hb0 | hb_pos
  · obtain ⟨W₂, hW₂⟩ := hne₂
    have h := hstep1 W₂ hW₂; rw [← hb0] at h ⊢; linarith
  · have hbound : (rateDistortion S_hat d P_O ((a : ℝ) * D₁ + (b : ℝ) * D₂) -
        (a : ℝ) * rateDistortion S_hat d P_O D₁) / (b : ℝ) ≤ rateDistortion S_hat d P_O D₂ := by
      conv_rhs => rw [rateDistortion_def]
      refine le_csInf (hne₂.image _) ?_
      rintro _ ⟨W₂, hW₂, rfl⟩
      rw [div_le_iff₀' hb_pos]; linarith [hstep1 W₂ hW₂]
    rw [div_le_iff₀' hb_pos] at hbound; linarith

/-- **Convexity of `rateDistortion`** on
`{D : ℝ | (feasibleTestChannels S_hat d P_O D).Nonempty}`. -/
theorem convexOn_rateDistortion (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) :
    ConvexOn ℝ {D : ℝ | (feasibleTestChannels S_hat d P_O D).Nonempty}
      (rateDistortion S_hat d P_O) := by
  refine ⟨?_, ?_⟩
  · intro D₁ hD₁ D₂ hD₂ a b ha hb hab
    obtain ⟨W₁, hW₁⟩ := hD₁; obtain ⟨W₂, hW₂⟩ := hD₂
    let a_nn : ℝ≥0 := ⟨a, ha⟩; let b_nn : ℝ≥0 := ⟨b, hb⟩
    have hab_nn : a_nn + b_nn = 1 := by ext; exact hab
    exact ⟨channelMix hab_nn W₁ W₂, channelMix_mem_feasibleTestChannels hab_nn hW₁ hW₂⟩
  · intro D₁ hD₁ D₂ hD₂ a b ha hb hab
    let a_nn : ℝ≥0 := ⟨a, ha⟩; let b_nn : ℝ≥0 := ⟨b, hb⟩
    have hab_nn : a_nn + b_nn = 1 := by ext; exact hab
    simp only [smul_eq_mul]; exact rateDistortion_mix_le hab_nn hD₁ hD₂

variable [DecidableEq S]

/-- **Definition 5.1**: the **core sub-source rate–distortion function**
`R^{(A)}(D'; d_{\Cn}, \pi_A)`, defined as the single-letter rate–distortion function of the
conditioned core sub-source `\pi_A = condPMF P_O (\Atom(S_O))` on reconstruction alphabet
`\hat S_O` under closure distortion `d_{\Cn}(\cdot, \cdot \mid S_O)`. -/
def coreRateDistortion (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) (D' : ℝ) : ℝ :=
  rateDistortion S_hat (closureDistortion Cn S_O) (condPMF P_O (atomCore Cn S_O order)) D'

theorem coreRateDistortion_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) (D' : ℝ) :
    coreRateDistortion Cn S_O S_hat order P_O D' =
      rateDistortion S_hat (closureDistortion Cn S_O)
        (condPMF P_O (atomCore Cn S_O order)) D' := by
  unfold coreRateDistortion; rfl

/-- Extended-real (`EReal`) core sub-source rate–distortion function
`R^{(A)}(D'; d_{\Cn}, \pi_A) ∈ EReal`. -/
def coreRateDistortionEReal (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) (D' : ℝ) : EReal :=
  rateDistortionEReal S_hat (closureDistortion Cn S_O) (condPMF P_O (atomCore Cn S_O order)) D'

theorem coreRateDistortionEReal_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) (D' : ℝ) :
    coreRateDistortionEReal Cn S_O S_hat order P_O D' =
      rateDistortionEReal S_hat (closureDistortion Cn S_O)
        (condPMF P_O (atomCore Cn S_O order)) D' := by
  unfold coreRateDistortionEReal; rfl

/-- **Theorem 5.1(iii) — Invisibility of redundant states to expected distortion**: if `P_O` is
supported on `S_O` and every active redundant state
`j ∈ S_O \ \Atom(S_O)` has `(W j).support ⊆ \Cn(S_O)`, then
`\mathbb{E}[d_{\Cn}(\mathsf{S}_o, \hat{\mathsf{S}}_o)] =
  P_A \mathbb{E}[d_{\Cn}(\mathsf{A}_o, \hat{\mathsf{S}}_o)]`. -/
theorem expectedDistortion_eq_sourceMass_mul_condPMF
    {Cn : ClosureOperator (Finset S)} {S_O : Finset S} {order : List S}
    {P_O : PMF S} {W : DiscreteChannel S S} (hsupp : P_O.support ⊆ (S_O : Set S))
    (hJ_supp : ∀ j ∈ redundantPart Cn S_O order, P_O j ≠ 0 → (W j).support ⊆ (Cn S_O : Set S)) :
    expectedDistortion (closureDistortion Cn S_O) P_O W =
      sourceMass P_O (atomCore Cn S_O order) *
        expectedDistortion (closureDistortion Cn S_O)
          (condPMF P_O (atomCore Cn S_O order)) W := by
  set A := atomCore Cn S_O order
  have houtside_zero : ∀ s ∉ A,
      (P_O s).toReal * ∑ s_hat : S, (W s s_hat).toReal * closureDistortion Cn S_O s s_hat = 0 := by
    intro s hsA
    by_cases hs0 : P_O s = 0
    · simp [hs0]
    · have hsJ : s ∈ redundantPart Cn S_O order :=
        mem_sdiff.mpr ⟨hsupp ((P_O.mem_support_iff s).mpr hs0), hsA⟩
      rw [Finset.sum_eq_zero fun s_hat _ ↦ ?_, mul_zero]
      by_cases hsh : s_hat ∈ (W s).support
      · rw [closureDistortion_eq_zero_of_mem_redundantPart hsJ (hJ_supp s hsJ hs0 hsh), mul_zero]
      · rw [((W s).apply_eq_zero_iff s_hat).mpr hsh, ENNReal.toReal_zero, zero_mul]
  have hrestrict : expectedDistortion (closureDistortion Cn S_O) P_O W =
      ∑ a ∈ A, (P_O a).toReal *
        ∑ s_hat : S, (W a s_hat).toReal * closureDistortion Cn S_O a s_hat := by
    rw [expectedDistortion_def]
    exact (Finset.sum_subset (subset_univ A) fun s _ hsA ↦ houtside_zero s hsA).symm
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · rw [← h0, zero_mul, hrestrict]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    simp [(sourceMass_eq_zero_iff P_O A).mp h0.symm a ha]
  · rw [hrestrict, sum_toReal_mul_eq_sourceMass_mul_sum_condPMF hPA, expectedDistortion_def]

/-- **Invariance of expected closure distortion under redundant-row modifications**: if `W₁` and
`W₂` agree on `\Atom(S_O)` and map redundant states into `\Cn(S_O)`, they have identical expected
closure distortion. -/
theorem expectedDistortion_congr_on_atomCore
    {Cn : ClosureOperator (Finset S)} {S_O : Finset S} {order : List S}
    {P_O : PMF S} {W₁ W₂ : DiscreteChannel S S} (hsupp : P_O.support ⊆ (S_O : Set S))
    (hJ₁ : ∀ j ∈ redundantPart Cn S_O order, P_O j ≠ 0 → (W₁ j).support ⊆ (Cn S_O : Set S))
    (hJ₂ : ∀ j ∈ redundantPart Cn S_O order, P_O j ≠ 0 → (W₂ j).support ⊆ (Cn S_O : Set S))
    (hA_eq : ∀ a ∈ atomCore Cn S_O order, W₁ a = W₂ a) :
    expectedDistortion (closureDistortion Cn S_O) P_O W₁ =
      expectedDistortion (closureDistortion Cn S_O) P_O W₂ := by
  set A := atomCore Cn S_O order
  rw [expectedDistortion_eq_sourceMass_mul_condPMF hsupp hJ₁,
    expectedDistortion_eq_sourceMass_mul_condPMF hsupp hJ₂]
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · rw [← h0, zero_mul, zero_mul]
  · congr 1; rw [expectedDistortion_def, expectedDistortion_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hsA : s ∈ A
    · rw [hA_eq s hsA]
    · rw [toReal_condPMF_apply hPA]; simp [hsA]

private lemma mem_feasible_core_of_mem_feasible {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {D : ℝ}
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order)) {W : DiscreteChannel S S}
    (hW : W ∈ feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D) :
    W ∈ feasibleTestChannels S_hat (closureDistortion Cn S_O)
      (condPMF P_O (atomCore Cn S_O order)) (D / sourceMass P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order
  set π := condPMF P_O A
  rw [mem_feasibleTestChannels_iff] at hW ⊢
  refine ⟨fun a ha_π ↦ hW.1 a ((mem_support_condPMF_iff hPA a).mp
    ((π.mem_support_iff a).mpr ha_π)).2, ?_⟩
  rw [le_div_iff₀' hPA]
  exact (sourceMass_mul_expectedDistortion_condPMF_le (closureDistortion_nonneg Cn S_O)
    P_O A W).trans hW.2

private lemma homogenizeChannel_mem_feasible_of_mem_feasible_core
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    {D : ℝ} (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order)) {W_A : DiscreteChannel S S}
    (hW_A : W_A ∈ feasibleTestChannels S_hat (closureDistortion Cn S_O)
      (condPMF P_O (atomCore Cn S_O order)) (D / sourceMass P_O (atomCore Cn S_O order)))
    (hcore_supp : ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
      (W_A a).support ⊆ (Cn S_O : Set S)) :
    homogenizeChannel (atomCore Cn S_O order) P_O W_A ∈
      feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D := by
  set A := atomCore Cn S_O order; set π := condPMF P_O A; set q := channelOutputPMF π W_A
  rw [mem_feasibleTestChannels_iff] at hW_A ⊢
  have hq_supp : q.support ⊆ ((S_hat ∩ Cn S_O : Finset S) : Set S) := by
    rw [support_channelOutputPMF_subset_iff]
    intro a ha_π y hy
    have ha_mem := (mem_support_condPMF_iff hPA a).mp ((π.mem_support_iff a).mpr ha_π)
    exact mem_inter.mpr ⟨hW_A.1 a ha_π hy, hcore_supp a ha_mem.1 ha_mem.2 hy⟩
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · by_cases hsA : s ∈ A
    · rw [homogenizeChannel_apply_of_mem P_O W_A hsA]
      exact hW_A.1 s ((π.mem_support_iff s).mp ((mem_support_condPMF_iff hPA s).mpr ⟨hsA, hs⟩))
    · rw [homogenizeChannel_apply_of_notMem P_O W_A hsA]
      exact hq_supp.trans (Finset.coe_subset.mpr inter_subset_left)
  · have hJ_supp : ∀ j ∈ redundantPart Cn S_O order, P_O j ≠ 0 →
        (homogenizeChannel A P_O W_A j).support ⊆ (Cn S_O : Set S) := fun j hj _ ↦ by
      rw [homogenizeChannel_apply_of_notMem P_O W_A (mem_sdiff.mp hj).2]
      exact hq_supp.trans (Finset.coe_subset.mpr inter_subset_right)
    have hcond_eq : expectedDistortion (closureDistortion Cn S_O) π
        (homogenizeChannel A P_O W_A) = expectedDistortion (closureDistortion Cn S_O) π W_A := by
      rw [expectedDistortion_def, expectedDistortion_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsA : s ∈ A
      · rw [homogenizeChannel_apply_of_mem P_O W_A hsA]
      · rw [toReal_condPMF_apply hPA]; simp [hsA]
    rw [expectedDistortion_eq_sourceMass_mul_condPMF hsupp hJ_supp, hcond_eq]
    exact (mul_le_mul_of_nonneg_left hW_A.2 hPA.le).trans_eq (mul_div_cancel₀ D hPA.ne')

private lemma zero_mass_feasible_channel {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {D : ℝ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hinter : (S_hat ∩ Cn S_O).Nonempty)
    (h0 : sourceMass P_O (atomCore Cn S_O order) = 0) (hD : 0 ≤ D) :
    ∃ W₀ : DiscreteChannel S S,
      W₀ ∈ feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D ∧
        channelMutualInfo P_O W₀ = 0 := by
  obtain ⟨s_star, hs_star⟩ := hinter
  rw [mem_inter] at hs_star
  refine ⟨fun _ ↦ PMF.pure s_star,
    mem_feasibleTestChannels_iff.mpr ⟨fun _ _ ↦ by simp [hs_star.1], ?_⟩, ?_⟩
  · suffices expectedDistortion (closureDistortion Cn S_O) P_O (fun _ ↦ PMF.pure s_star) = 0 by
      linarith
    rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)]
    intro s hs s_hat hsh
    have heq : s_hat = s_star := by simpa using hsh
    subst heq
    have hs_notA : s ∉ atomCore Cn S_O order :=
      fun ha ↦ hs ((sourceMass_eq_zero_iff P_O _).mp h0 s ha)
    exact closureDistortion_eq_zero_of_mem_redundantPart
      (mem_sdiff.mpr ⟨hsupp ((P_O.mem_support_iff s).mpr hs), hs_notA⟩) hs_star.2
  · have hout : channelOutputPMF P_O (fun _ ↦ PMF.pure s_star) = PMF.pure s_star :=
      PMF.bind_const P_O (PMF.pure s_star)
    simp [channelMutualInfo_def, hout]

/-- **Theorem 5.1 (General core-reconstruction form)**:
whenever `P_O.support ⊆ S_O`, `(\hat S_O ∩ \Cn(S_O)).Nonempty`, `0 ≤ D`, and every core-feasible
test channel at distortion `D / P_A` maps active core symbols into `\hat S_O ∩ \Cn(S_O)` (which
holds automatically when `\hat S_O ⊆ \Cn(S_O)` or `D = 0`),
`R_{\mathrm{sem}}(D; d_{\Cn}, P_O) = P_A R^{(A)}(D / P_A; d_{\Cn}, \pi_A)`. -/
theorem semanticRateDistortion_eq_mul_coreRateDistortion
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S}
    {P_O : PMF S} {D : ℝ} (hsupp : P_O.support ⊆ (S_O : Set S))
    (hinter : (S_hat ∩ Cn S_O).Nonempty) (hD : 0 ≤ D)
    (hcore_closure : ∀ W_A ∈ feasibleTestChannels S_hat (closureDistortion Cn S_O)
      (condPMF P_O (atomCore Cn S_O order)) (D / sourceMass P_O (atomCore Cn S_O order)),
      ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 → (W_A a).support ⊆ (Cn S_O : Set S)) :
    semanticRateDistortion Cn S_O S_hat P_O D =
      sourceMass P_O (atomCore Cn S_O order) *
        coreRateDistortion Cn S_O S_hat order P_O (D / sourceMass P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order; set π := condPMF P_O A
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · rw [← h0, zero_mul, semanticRateDistortion_def]
    obtain ⟨W₀, hfeasD, hI0⟩ := zero_mass_feasible_channel hsupp hinter h0.symm hD
    exact le_antisymm ((rateDistortion_le_of_mem hfeasD).trans_eq hI0)
      (rateDistortion_nonneg S_hat _ P_O D)
  · rcases Set.eq_empty_or_nonempty
      (feasibleTestChannels S_hat (closureDistortion Cn S_O) π (D / sourceMass P_O A)) with
      he | hne_core
    · have he_full : feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hW ↦ by
          have h := mem_feasible_core_of_mem_feasible hPA hW; rw [he] at h; exact h
      rw [semanticRateDistortion_def, coreRateDistortion_def, rateDistortion_def,
        rateDistortion_def, he, he_full, Set.image_empty, Set.image_empty,
        Real.sInf_empty, mul_zero]
    · obtain ⟨W_A₀, hW_A₀⟩ := hne_core
      have hne_full : (feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D).Nonempty :=
        ⟨homogenizeChannel A P_O W_A₀, homogenizeChannel_mem_feasible_of_mem_feasible_core
          hsupp hPA hW_A₀ (hcore_closure W_A₀ hW_A₀)⟩
      rw [semanticRateDistortion_def]
      refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hPA]
        conv_rhs => rw [coreRateDistortion_def, rateDistortion_def]
        refine le_csInf ⟨_, W_A₀, hW_A₀, rfl⟩ ?_
        rintro _ ⟨W_A, hW_A, rfl⟩
        rw [div_le_iff₀' hPA]
        exact (rateDistortion_le_of_mem (homogenizeChannel_mem_feasible_of_mem_feasible_core
          hsupp hPA hW_A (hcore_closure W_A hW_A))).trans_eq
          (channelMutualInfo_homogenizeChannel _ _ _)
      · rw [rateDistortion_def, coreRateDistortion_def]
        refine le_csInf (hne_full.image _) ?_
        rintro _ ⟨W, hW, rfl⟩
        exact (mul_le_mul_of_nonneg_left
          (rateDistortion_le_of_mem (mem_feasible_core_of_mem_feasible hPA hW)) hPA.le).trans
          (mul_channelMutualInfo_condPMF_le P_O A W)

/-- **Theorem 5.1**: under the standing Section V assumption
`\hat S_O ⊆ \Cn(S_O)` (with `\hat S_O ≠ ∅` and `P_O.support ⊆ S_O`), for every `D ≥ 0`,
`R_{\mathrm{sem}}(D; d_{\Cn}, P_O) = P_A R^{(A)}(D / P_A; d_{\Cn}, \pi_A)`. -/
theorem semanticRateDistortion_eq_mul_coreRateDistortion_of_subset_closure
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S}
    {P_O : PMF S} {D : ℝ} (hsupp : P_O.support ⊆ (S_O : Set S)) (hS_hat : S_hat ⊆ Cn S_O)
    (hne : S_hat.Nonempty) (hD : 0 ≤ D) :
    semanticRateDistortion Cn S_O S_hat P_O D =
      sourceMass P_O (atomCore Cn S_O order) *
        coreRateDistortion Cn S_O S_hat order P_O (D / sourceMass P_O (atomCore Cn S_O order)) :=
  semanticRateDistortion_eq_mul_coreRateDistortion hsupp
    (by rwa [inter_eq_left.mpr hS_hat]) hD fun W_A hW_A a ha ha0 ↦ by
      rw [mem_feasibleTestChannels_iff] at hW_A
      exact (hW_A.1 a (((condPMF P_O _).mem_support_iff a).mp
        ((mem_support_condPMF_iff ((sourceMass_pos_iff P_O _).mpr ⟨a, ha, ha0⟩) a).mpr
          ⟨ha, ha0⟩))).trans (Finset.coe_subset.mpr hS_hat)

/-- Extended-real (`EReal`) **Theorem 5.1** handling infeasible
(`⊤`) thresholds faithfully in the general core-reconstruction setting. -/
theorem semanticRateDistortionEReal_eq_mul_coreRateDistortionEReal
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S}
    {P_O : PMF S} {D : ℝ} (hsupp : P_O.support ⊆ (S_O : Set S))
    (hinter : (S_hat ∩ Cn S_O).Nonempty) (hD : 0 ≤ D)
    (hcore_closure : ∀ W_A ∈ feasibleTestChannels S_hat (closureDistortion Cn S_O)
      (condPMF P_O (atomCore Cn S_O order)) (D / sourceMass P_O (atomCore Cn S_O order)),
      ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 → (W_A a).support ⊆ (Cn S_O : Set S)) :
    semanticRateDistortionEReal Cn S_O S_hat P_O D =
      if sourceMass P_O (atomCore Cn S_O order) = 0 then 0
      else (sourceMass P_O (atomCore Cn S_O order) : EReal) *
        coreRateDistortionEReal Cn S_O S_hat order P_O
          (D / sourceMass P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order; set P_A := sourceMass P_O A; set π := condPMF P_O A
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · change 0 = P_A at h0
    simp only [h0.symm, ↓reduceIte]
    obtain ⟨W₀, hfeasD, hI0⟩ := zero_mass_feasible_channel hsupp hinter h0.symm hD
    rw [semanticRateDistortionEReal_def]
    exact le_antisymm
      ((rateDistortionEReal_le_of_mem hfeasD).trans_eq (by rw [hI0, EReal.coe_zero]))
      (rateDistortionEReal_nonneg S_hat _ P_O D)
  · change 0 < P_A at hPA
    simp only [hPA.ne', ↓reduceIte]
    rcases Set.eq_empty_or_nonempty
      (feasibleTestChannels S_hat (closureDistortion Cn S_O) π (D / P_A)) with heA | hneA
    · have heO : feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hW ↦ by
          have h := mem_feasible_core_of_mem_feasible hPA hW; rw [heA] at h; exact h
      rw [semanticRateDistortionEReal_def, coreRateDistortionEReal_def,
        rateDistortionEReal_eq_top_of_empty heO, rateDistortionEReal_eq_top_of_empty heA,
        EReal.coe_mul_top_of_pos hPA]
    · obtain ⟨W_A₀, hWA₀⟩ := hneA
      have hneA' : (feasibleTestChannels S_hat (closureDistortion Cn S_O) π (D / P_A)).Nonempty :=
        ⟨W_A₀, hWA₀⟩
      have hneO : (feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D).Nonempty :=
        ⟨homogenizeChannel A P_O W_A₀, homogenizeChannel_mem_feasible_of_mem_feasible_core
          hsupp hPA hWA₀ (hcore_closure W_A₀ hWA₀)⟩
      rw [semanticRateDistortionEReal_def, coreRateDistortionEReal_def,
        rateDistortionEReal_eq_coe_of_nonempty hneO, rateDistortionEReal_eq_coe_of_nonempty hneA',
        ← EReal.coe_mul, ← semanticRateDistortion_def, ← coreRateDistortion_def]
      exact congrArg ((↑) : ℝ → EReal)
        (semanticRateDistortion_eq_mul_coreRateDistortion hsupp hinter hD hcore_closure)

/-- Extended-real (`EReal`) **Theorem 5.1** under `\hat S_O ⊆ \Cn(S_O)` and `\hat S_O ≠ ∅`. -/
theorem semanticRateDistortionEReal_eq_mul_coreRateDistortionEReal_of_subset_closure
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S}
    {P_O : PMF S} {D : ℝ} (hsupp : P_O.support ⊆ (S_O : Set S)) (hS_hat : S_hat ⊆ Cn S_O)
    (hne : S_hat.Nonempty) (hD : 0 ≤ D) :
    semanticRateDistortionEReal Cn S_O S_hat P_O D =
      if sourceMass P_O (atomCore Cn S_O order) = 0 then 0
      else (sourceMass P_O (atomCore Cn S_O order) : EReal) *
        coreRateDistortionEReal Cn S_O S_hat order P_O
          (D / sourceMass P_O (atomCore Cn S_O order)) :=
  semanticRateDistortionEReal_eq_mul_coreRateDistortionEReal hsupp
    (by rwa [inter_eq_left.mpr hS_hat]) hD fun W_A hW_A a ha ha0 ↦ by
      rw [mem_feasibleTestChannels_iff] at hW_A
      exact (hW_A.1 a (((condPMF P_O _).mem_support_iff a).mp
        ((mem_support_condPMF_iff ((sourceMass_pos_iff P_O _).mpr ⟨a, ha, ha0⟩) a).mpr
          ⟨ha, ha0⟩))).trans (Finset.coe_subset.mpr hS_hat)

/-- **Theorem 5.1(i)**: at `D = 0`, under `\Atom(S_O) ⊆ \hat S_O`,
`0 < P_A`, and `IsCoreDisjoint`, the core rate–distortion function evaluates to
`R^{(A)}(0; d_{\Cn}, \pi_A) = H(\pi_A)`. -/
theorem coreRateDistortion_zero_eq_pmfEntropyBase
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order)) (hA_sub : atomCore Cn S_O order ⊆ S_hat)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    coreRateDistortion Cn S_O S_hat order P_O 0 =
      pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order; set π := condPMF P_O A
  have hId_mem : (PMF.pure : DiscreteChannel S S) ∈
      feasibleTestChannels S_hat (closureDistortion Cn S_O) π 0 := by
    rw [mem_feasibleTestChannels_iff]
    refine ⟨fun a ha_π ↦ ?_, ?_⟩
    · simpa using hA_sub (support_condPMF_subset hPA ((π.mem_support_iff a).mpr ha_π))
    suffices expectedDistortion (closureDistortion Cn S_O) π PMF.pure = 0 by linarith
    rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)]
    intro s _ s_hat hsh; obtain rfl : s_hat = s := by simpa using hsh
    exact closureDistortion_self Cn S_O s_hat
  have hI_pure : channelMutualInfo π (PMF.pure : DiscreteChannel S S) = pmfEntropyBase 2 π := by
    rw [channelMutualInfo_def, show channelOutputPMF π PMF.pure = π from PMF.bind_pure π,
      Finset.sum_eq_zero fun s _ ↦ by simp, sub_zero, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def]
  rw [coreRateDistortion_def]
  refine le_antisymm ((rateDistortion_le_of_mem hId_mem).trans_eq hI_pure) ?_
  rw [rateDistortion_def]
  refine le_csInf ⟨_, _, hId_mem, rfl⟩ ?_
  rintro _ ⟨W, hW_mem, rfl⟩
  rw [mem_feasibleTestChannels_iff] at hW_mem
  obtain ⟨hW_supp, hW_dist⟩ := hW_mem
  have hW_zero := le_antisymm hW_dist
    (expectedDistortion_nonneg (closureDistortion_nonneg Cn S_O) π W)
  rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)] at hW_zero
  refine pmfEntropyBase_condPMF_le_channelMutualInfo_of_pairwiseDisjoint hPA
    (isCoreDisjoint_def Cn S_O S_hat order ▸ hdisj) fun a ha ha0 s_hat hsh ↦ ?_
  have ha_π : π a ≠ 0 := (π.mem_support_iff a).mp ((mem_support_condPMF_iff hPA a).mpr ⟨ha, ha0⟩)
  exact mem_zeroDistortionSet_iff.mpr ⟨hW_supp a ha_π hsh, hW_zero a ha_π s_hat hsh⟩

/-- **Theorem 5.1(ii) — Monotonicity of `semanticRateDistortion`** on the feasible distortion
domain. -/
theorem semanticRateDistortion_antitone_on {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {P_O : PMF S} {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂)
    (hne : (feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D₁).Nonempty) :
    semanticRateDistortion Cn S_O S_hat P_O D₂ ≤ semanticRateDistortion Cn S_O S_hat P_O D₁ := by
  rw [semanticRateDistortion_def, semanticRateDistortion_def]
  exact rateDistortion_antitone_on hD hne

/-- **Theorem 5.1(ii) — Monotonicity of `coreRateDistortion`** on the feasible core distortion
domain. -/
theorem coreRateDistortion_antitone_on {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂)
    (hne : (feasibleTestChannels S_hat (closureDistortion Cn S_O)
      (condPMF P_O (atomCore Cn S_O order)) D₁).Nonempty) :
    coreRateDistortion Cn S_O S_hat order P_O D₂ ≤
      coreRateDistortion Cn S_O S_hat order P_O D₁ := by
  rw [coreRateDistortion_def, coreRateDistortion_def]
  exact rateDistortion_antitone_on hD hne

/-- **Theorem 5.1(ii) — Convexity of `semanticRateDistortion`** on the feasible distortion
domain. -/
theorem convexOn_semanticRateDistortion (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (P_O : PMF S) :
    ConvexOn ℝ {D : ℝ | (feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D).Nonempty}
      (semanticRateDistortion Cn S_O S_hat P_O) := by
  have hfun : semanticRateDistortion Cn S_O S_hat P_O =
      rateDistortion S_hat (closureDistortion Cn S_O) P_O :=
    funext (semanticRateDistortion_def Cn S_O S_hat P_O)
  rw [hfun]
  exact convexOn_rateDistortion S_hat (closureDistortion Cn S_O) P_O

/-- **Theorem 5.1(ii) — Convexity of `coreRateDistortion`** on the feasible core distortion
domain. -/
theorem convexOn_coreRateDistortion (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) (P_O : PMF S) :
    ConvexOn ℝ {D' : ℝ | (feasibleTestChannels S_hat (closureDistortion Cn S_O)
      (condPMF P_O (atomCore Cn S_O order)) D').Nonempty}
      (coreRateDistortion Cn S_O S_hat order P_O) := by
  have hfun : coreRateDistortion Cn S_O S_hat order P_O =
      rateDistortion S_hat (closureDistortion Cn S_O) (condPMF P_O (atomCore Cn S_O order)) :=
    funext (coreRateDistortion_def Cn S_O S_hat order P_O)
  rw [hfun]
  exact convexOn_rateDistortion S_hat (closureDistortion Cn S_O)
    (condPMF P_O (atomCore Cn S_O order))

end CoreRateDistortionDecomposition

end Papers.arxiv_2604_15698

end
