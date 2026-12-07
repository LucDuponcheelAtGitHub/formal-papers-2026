module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.CondSubSource

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact Zero-Distortion Rate in the Disjoint-Core Regime

Formalization of Section III and Appendix C.3 of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v4`):

- **Exact zero-distortion rate in the disjoint-core regime** (Section III):
  `zeroDistortionSet` (`R_{\Cn}(s)`), Assumption 3.1 (`IsCoreDisjoint`), Remarks 3.1–3.2
  (`semanticRateDistortion_zero_of_sourceMass_eq_zero`), Proposition 3.1
  (`semanticRateDistortion_zero_le`, `semanticRateDistortion_zero_le_of_sourceMass_pos`),
  Theorem 3.1 (`semanticRateDistortion_zero_eq`, `DeductiveSource.semanticRateDistortion_zero_eq`),
  and Corollary 3.1 (`semanticRateDistortion_zero_uniform`, `rateDistortion_zero_hamming_eq`,
  `semanticRateDistortion_zero_lt_hamming`).
- **Minimal zero-distortion example** (Appendix C, Example 11.2): `exMinimalClosure`,
  `exMinimalClosure_atomCore`, `exMinimalClosure_isCoreDisjoint`, `exMinimalSource`,
  `exMinimalSource_semanticRateDistortion_zero`, `exMinimalZeroRate_value`,
  `exMinimalZeroRate_lt_hamming`.

## Main declarations

- `Papers.arxiv_2604_15698.zeroDistortionSet`,
  `Papers.arxiv_2604_15698.IsCoreDisjoint`,
  `Papers.arxiv_2604_15698.semanticRateDistortion_zero_le`,
  `Papers.arxiv_2604_15698.semanticRateDistortion_zero_eq`,
  `Papers.arxiv_2604_15698.semanticRateDistortion_zero_uniform`,
  `Papers.arxiv_2604_15698.rateDistortion_zero_hamming_eq`,
  `Papers.arxiv_2604_15698.semanticRateDistortion_zero_lt_hamming`,
  `Papers.arxiv_2604_15698.exMinimalSource`,
  `Papers.arxiv_2604_15698.exMinimalZeroRate_value`,
  `Papers.arxiv_2604_15698.exMinimalZeroRate_lt_hamming`.

## Source correspondence

- Section III (`main.tex:655-945`) and Example 11.2 (Appendix C, `main.tex:3473-3513`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section III: Exact zero-distortion rate in the disjoint-core regime -/

section ExactZeroDistortionRate

section ZeroDistortionSetDefs

variable {S : Type*} [DecidableEq S]

/-- Zero-distortion reconstruction set
`R_{\Cn}(s) := \{\hat s ∈ \hat S_O : d_{\Cn}(s, \hat s \mid S_O) = 0\}`
(Assumption 3.1). -/
def zeroDistortionSet (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S) (s : S) :
    Finset S :=
  S_hat.filter fun s_hat ↦ closureDistortion Cn S_O s s_hat = 0

theorem zeroDistortionSet_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S) (s : S) :
    zeroDistortionSet Cn S_O S_hat s =
      S_hat.filter fun s_hat ↦ closureDistortion Cn S_O s s_hat = 0 := by
  unfold zeroDistortionSet; rfl

@[grind =]
theorem mem_zeroDistortionSet_iff {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {s s_hat : S} :
    s_hat ∈ zeroDistortionSet Cn S_O S_hat s ↔
      s_hat ∈ S_hat ∧ closureDistortion Cn S_O s s_hat = 0 := by
  rw [zeroDistortionSet_def, mem_filter]

theorem zeroDistortionSet_subset (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (s : S) : zeroDistortionSet Cn S_O S_hat s ⊆ S_hat := by
  rw [zeroDistortionSet_def]; exact filter_subset _ _

theorem self_mem_zeroDistortionSet {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {s : S} (hs : s ∈ S_hat) : s ∈ zeroDistortionSet Cn S_O S_hat s :=
  mem_zeroDistortionSet_iff.mpr ⟨hs, closureDistortion_self Cn S_O s⟩

/-- **Assumption 3.1**: pairwise disjointness of the
zero-distortion reconstruction sets `R_{\Cn}(a)` across distinct core symbols `a ∈ \Atom(S_O)`. -/
def IsCoreDisjoint (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S) (order : List S) :
    Prop :=
  (atomCore Cn S_O order : Set S).PairwiseDisjoint (zeroDistortionSet Cn S_O S_hat)

theorem isCoreDisjoint_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) :
    IsCoreDisjoint Cn S_O S_hat order =
      (atomCore Cn S_O order : Set S).PairwiseDisjoint (zeroDistortionSet Cn S_O S_hat) := by
  unfold IsCoreDisjoint; rfl

@[grind =]
theorem isCoreDisjoint_iff {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} :
    IsCoreDisjoint Cn S_O S_hat order ↔
      ∀ a₁ ∈ atomCore Cn S_O order, ∀ a₂ ∈ atomCore Cn S_O order, a₁ ≠ a₂ →
        Disjoint (zeroDistortionSet Cn S_O S_hat a₁) (zeroDistortionSet Cn S_O S_hat a₂) := by
  unfold IsCoreDisjoint; rfl

end ZeroDistortionSetDefs

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Remarks 3.1 & 3.2**:
when the core mass `P_A = 0` and `(S_hat ∩ Cn S_O).Nonempty`, a constant reconstruction in
`S_hat ∩ Cn S_O` achieves zero closure distortion and zero rate:
`R_{\mathrm{sem}}(0; d_{\Cn}, P_O) = 0`. -/
theorem semanticRateDistortion_zero_of_sourceMass_eq_zero {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPA : sourceMass P_O (atomCore Cn S_O order) = 0)
    (hinter : (S_hat ∩ Cn S_O).Nonempty) :
    semanticRateDistortion Cn S_O S_hat P_O 0 = 0 := by
  obtain ⟨s_star, hs_star⟩ := hinter
  rw [Finset.mem_inter] at hs_star
  let W₀ : DiscreteChannel S S := fun _ ↦ PMF.pure s_star
  have hfeas : W₀ ∈ feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O 0 := by
    refine mem_feasibleTestChannels_iff.mpr ⟨fun _ _ ↦ by simp [W₀, hs_star.1], ?_⟩
    suffices expectedDistortion (closureDistortion Cn S_O) P_O W₀ = 0 by linarith
    rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)]
    intro s hs s_hat hsh
    have hsh_eq : s_hat = s_star := by simpa [W₀] using hsh
    subst hsh_eq
    have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
    have hs_notA : s ∉ atomCore Cn S_O order := fun ha ↦
      hs ((sourceMass_eq_zero_iff P_O _).mp hPA s ha)
    exact closureDistortion_eq_zero_of_mem_redundantPart
      (mem_sdiff.mpr ⟨hs_SO, hs_notA⟩) hs_star.2
  have hI0 : channelMutualInfo P_O W₀ = 0 := by
    have hout : channelOutputPMF P_O W₀ = PMF.pure s_star := by
      ext y; simp [channelOutputPMF_def, W₀]
    simp [channelMutualInfo_def, hout, W₀]
  rw [semanticRateDistortion_def]
  exact le_antisymm ((rateDistortion_le_of_mem hfeas).trans_eq hI0)
    (rateDistortion_nonneg S_hat _ P_O 0)

/-- Feasibility of the homogenized core-identity test channel at distortion `D = 0`. -/
theorem homogenizeChannel_pure_mem_feasibleTestChannels_zero {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order))
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) :
    homogenizeChannel (atomCore Cn S_O order) P_O (PMF.pure : DiscreteChannel S S) ∈
      feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O 0 := by
  set A := atomCore Cn S_O order
  have hout_id : channelOutputPMF (condPMF P_O A) (PMF.pure : DiscreteChannel S S) =
      condPMF P_O A := PMF.bind_pure (condPMF P_O A)
  refine mem_feasibleTestChannels_iff.mpr ⟨fun s _ ↦ ?_, ?_⟩
  · by_cases hsA : s ∈ A
    · rw [homogenizeChannel_apply_of_mem P_O _ hsA]; simpa using hA_sub hsA
    · rw [homogenizeChannel_apply_of_notMem P_O _ hsA, hout_id]
      exact (support_condPMF_subset hPA).trans hA_sub
  · suffices expectedDistortion (closureDistortion Cn S_O) P_O
        (homogenizeChannel A P_O PMF.pure) = 0 by linarith
    rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)]
    intro s hs s_hat hsh
    by_cases hsA : s ∈ A
    · rw [homogenizeChannel_apply_of_mem P_O _ hsA] at hsh
      have heq : s_hat = s := by simpa using hsh
      subst heq; exact closureDistortion_self Cn S_O s_hat
    · rw [homogenizeChannel_apply_of_notMem P_O _ hsA, hout_id] at hsh
      have hsh_A : s_hat ∈ A := support_condPMF_subset hPA hsh
      have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
      exact closureDistortion_eq_zero_of_mem_redundantPart
        (mem_sdiff.mpr ⟨hs_SO, hsA⟩)
        (Cn.le_closure S_O (atomCore_subset Cn S_O order hsh_A))

/-- **Proposition 3.1**: zero-distortion achievability bound under
`P_A > 0` and `\Atom(S_O) ⊆ \hat S_O`: `R_{\mathrm{sem}}(0; d_{\Cn}, P_O) ≤ P_A H(\pi_A)`. -/
theorem semanticRateDistortion_zero_le_of_sourceMass_pos {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order))
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) :
    semanticRateDistortion Cn S_O S_hat P_O 0 ≤
      sourceMass P_O (atomCore Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order
  have hfeas := homogenizeChannel_pure_mem_feasibleTestChannels_zero hsupp hPA hA_sub
  have hI_id : channelMutualInfo (condPMF P_O A) (PMF.pure : DiscreteChannel S S) =
      pmfEntropyBase 2 (condPMF P_O A) := by
    rw [channelMutualInfo_def,
      show channelOutputPMF (condPMF P_O A) PMF.pure = condPMF P_O A from PMF.bind_pure _,
      Finset.sum_eq_zero fun s _ ↦ by simp, sub_zero, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def]
  rw [semanticRateDistortion_def]
  exact (rateDistortion_le_of_mem hfeas).trans_eq
    ((channelMutualInfo_homogenizeChannel A P_O PMF.pure).trans (by rw [hI_id]))

/-- **Proposition 3.1**: zero-distortion achievability bound.
If `\Atom(S_O) ⊆ \hat S_O` and `(\Atom(S_O)).Nonempty`, then
`R_{\mathrm{sem}}(0; d_{\Cn}, P_O) ≤ P_A H(\pi_A)`. -/
theorem semanticRateDistortion_zero_le {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) :
    semanticRateDistortion Cn S_O S_hat P_O 0 ≤
      sourceMass P_O (atomCore Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · obtain ⟨a₀, ha₀⟩ := hA_ne
    have hinter : (S_hat ∩ Cn S_O).Nonempty :=
      ⟨a₀, Finset.mem_inter.mpr ⟨hA_sub ha₀, Cn.le_closure S_O (atomCore_subset Cn S_O order ha₀)⟩⟩
    rw [← h0, zero_mul, semanticRateDistortion_zero_of_sourceMass_eq_zero hsupp h0.symm hinter]
  · exact semanticRateDistortion_zero_le_of_sourceMass_pos hsupp hPA hA_sub

/-- **Theorem 3.1**: exact zero-distortion rate under closure
fidelity in the disjoint-core regime. -/
theorem semanticRateDistortion_zero_eq {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    semanticRateDistortion Cn S_O S_hat P_O 0 =
      sourceMass P_O (atomCore Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order
  refine le_antisymm (semanticRateDistortion_zero_le hsupp hA_ne hA_sub) ?_
  rw [semanticRateDistortion_def, rateDistortion_def]
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · rw [← h0, zero_mul, ← rateDistortion_def]
    exact rateDistortion_nonneg S_hat _ P_O 0
  · refine le_csInf ⟨_, _, homogenizeChannel_pure_mem_feasibleTestChannels_zero hsupp hPA hA_sub,
      rfl⟩ ?_
    rintro _ ⟨W, hW_mem, rfl⟩
    rw [mem_feasibleTestChannels_iff] at hW_mem
    obtain ⟨hW_supp, hW_dist⟩ := hW_mem
    have hW_zero : expectedDistortion (closureDistortion Cn S_O) P_O W = 0 :=
      le_antisymm hW_dist
        (expectedDistortion_nonneg (closureDistortion_nonneg Cn S_O) P_O W)
    rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)] at hW_zero
    have hW_R : ∀ a ∈ A, P_O a ≠ 0 →
        (W a).support ⊆ (zeroDistortionSet Cn S_O S_hat a : Set S) :=
      fun a _ ha0 s_hat hsh ↦
        mem_zeroDistortionSet_iff.mpr ⟨hW_supp a ha0 hsh, hW_zero a ha0 s_hat hsh⟩
    have hcore :=
      pmfEntropyBase_condPMF_le_channelMutualInfo_of_pairwiseDisjoint hPA hdisj hW_R
    exact (mul_le_mul_of_nonneg_left hcore hPA.le).trans
      (mul_channelMutualInfo_condPMF_le P_O A W)

/-- **Corollary 3.1(i)**: under the uniform distribution on `S_O`,
the exact zero-distortion rate is `(|A| / |S_O|) * log₂ |A|`. -/
theorem semanticRateDistortion_zero_uniform {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S}
    (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    let hS_O : S_O.Nonempty := hA_ne.mono (atomCore_subset Cn S_O order)
    semanticRateDistortion Cn S_O S_hat (uniformOnFinset S_O hS_O) 0 =
      ((atomCore Cn S_O order).card : ℝ) / (S_O.card : ℝ) *
        Real.logb 2 (atomCore Cn S_O order).card := by
  intro hS_O
  set A := atomCore Cn S_O order
  have hAS : A ⊆ S_O := atomCore_subset Cn S_O order
  have hsupp : (uniformOnFinset S_O hS_O).support ⊆ (S_O : Set S) := by
    rw [support_uniformOnFinset]
  rw [semanticRateDistortion_zero_eq hsupp hA_ne hA_sub hdisj,
    condPMF_uniformOnFinset hS_O hA_ne hAS, pmfEntropyBase_two_uniformOnFinset]
  congr 1
  rw [sourceMass_def]
  have hcongr : ∀ s ∈ A,
      (uniformOnFinset S_O hS_O s).toReal = (S_O.card : ℝ)⁻¹ := fun s hs ↦ by
    rw [toReal_uniformOnFinset_apply]; simp [hAS hs]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Classical zero-distortion rate under Hamming distortion when `S_O ⊆ S_hat` equals `H(P_O)`. -/
theorem rateDistortion_zero_hamming_eq {S_O S_hat : Finset S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hSO_sub : S_O ⊆ S_hat) :
    rateDistortion S_hat hammingDistortion P_O 0 = pmfEntropyBase 2 P_O := by
  have hId_mem : (PMF.pure : DiscreteChannel S S) ∈
      feasibleTestChannels S_hat hammingDistortion P_O 0 := by
    refine mem_feasibleTestChannels_iff.mpr ⟨fun s hs ↦ ?_, ?_⟩
    · have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
      simpa using hSO_sub hs_SO
    · suffices expectedDistortion hammingDistortion P_O PMF.pure = 0 by linarith
      rw [expectedDistortion_eq_zero_iff hammingDistortion_nonneg]
      intro s _ s_hat hsh
      have heq : s_hat = s := by simpa using hsh
      subst heq; exact hammingDistortion_self s_hat
  have hI_pure : channelMutualInfo P_O (PMF.pure : DiscreteChannel S S) = pmfEntropyBase 2 P_O := by
    rw [channelMutualInfo_def, show channelOutputPMF P_O PMF.pure = P_O from PMF.bind_pure P_O,
      Finset.sum_eq_zero fun s _ ↦ by simp, sub_zero, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def]
  refine le_antisymm ((rateDistortion_le_of_mem hId_mem).trans_eq hI_pure) ?_
  rw [rateDistortion_def]
  refine le_csInf ⟨_, _, hId_mem, rfl⟩ ?_
  rintro _ ⟨W, hW_mem, rfl⟩
  rw [mem_feasibleTestChannels_iff] at hW_mem
  have hW_zero : expectedDistortion hammingDistortion P_O W = 0 :=
    le_antisymm hW_mem.2 (expectedDistortion_nonneg hammingDistortion_nonneg P_O W)
  rw [expectedDistortion_eq_zero_iff hammingDistortion_nonneg] at hW_zero
  have hW_eq : ∀ s, P_O s ≠ 0 → W s = PMF.pure s := fun s hs ↦ by
    have hsupp_s : (W s).support = {s} := by
      obtain ⟨y₀, hy₀⟩ := (W s).support_nonempty
      have hy₀_eq : y₀ = s :=
        (hammingDistortion_eq_zero_iff.mp (hW_zero s hs y₀ hy₀)).symm
      ext y
      exact ⟨fun hy ↦ Set.mem_singleton_iff.mpr
        (hammingDistortion_eq_zero_iff.mp (hW_zero s hs y hy)).symm,
        fun hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hy₀_eq ▸ hy₀⟩
    have h1 : W s s = 1 := ((W s).apply_eq_one_iff s).mpr hsupp_s
    ext y
    by_cases hys : y = s
    · subst hys; simp [h1]
    · have hy_not : y ∉ (W s).support := by simp [hsupp_s, hys]
      simp [((W s).apply_eq_zero_iff y).mpr hy_not, PMF.pure_apply, hys]
  have hout : channelOutputPMF P_O W = P_O := by
    ext y
    rw [channelOutputPMF_apply_fintype, Finset.sum_eq_single y]
    · by_cases hy : P_O y = 0 <;> [simp [hy]; rw [hW_eq y hy, PMF.pure_apply_self, mul_one]]
    · intro s _ hsy
      by_cases hs : P_O s = 0 <;> [simp [hs]; (rw [hW_eq s hs, PMF.pure_apply]; simp [hsy.symm])]
    · intro hy; exact False.elim (hy (mem_univ y))
  have hcond : (∑ s : S, (P_O s).toReal * pmfShannonEntropyReal (W s)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      by_cases hs : P_O s = 0 <;> [simp [hs]; rw [hW_eq s hs, pmfShannonEntropyReal_pure, mul_zero]]
  rw [channelMutualInfo_def, hout, hcond, sub_zero, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def]

/-- **Corollary 3.1(ii)**: when `P_O` has full support on `S_O`,
`S_O ⊆ \hat S_O`, `A := \Atom(S_O)` is nonempty, `J := S_O \setminus A` is nonempty, and
Assumption 3.1 holds, closure fidelity achieves a strict zero-distortion rate gain over Hamming
fidelity: `R_{\mathrm{sem}}(0; d_{\Cn}, P_O) < R(0; d_H, P_O) = H(P_O)`. -/
theorem semanticRateDistortion_zero_lt_hamming {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hfull : P_O.support = (S_O : Set S))
    (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hJ_ne : (redundantPart Cn S_O order).Nonempty)
    (hSO_sub : S_O ⊆ S_hat)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    semanticRateDistortion Cn S_O S_hat P_O 0 <
      rateDistortion S_hat hammingDistortion P_O 0 ∧
    rateDistortion S_hat hammingDistortion P_O 0 = pmfEntropyBase 2 P_O := by
  set A := atomCore Cn S_O order
  set J := redundantPart Cn S_O order
  have hsupp : P_O.support ⊆ (S_O : Set S) := hfull.subset
  have hA_sub : A ⊆ S_hat := (atomCore_subset Cn S_O order).trans hSO_sub
  refine ⟨?_, rateDistortion_zero_hamming_eq hsupp hSO_sub⟩
  rw [semanticRateDistortion_zero_eq hsupp hA_ne hA_sub hdisj,
    rateDistortion_zero_hamming_eq hsupp hSO_sub]
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨j₀, hj₀⟩ := hJ_ne
  have ha₀_pos : P_O a₀ ≠ 0 :=
    (P_O.mem_support_iff a₀).mp (hfull.symm ▸ atomCore_subset Cn S_O order ha₀)
  have hj₀_pos : P_O j₀ ≠ 0 :=
    (P_O.mem_support_iff j₀).mp (hfull.symm ▸ redundantPart_subset Cn S_O order hj₀)
  have hPA_pos : 0 < sourceMass P_O A := (sourceMass_pos_iff P_O A).mpr ⟨a₀, ha₀, ha₀_pos⟩
  have hPJ_pos : 0 < sourceMass P_O J := (sourceMass_pos_iff P_O J).mpr ⟨j₀, hj₀, hj₀_pos⟩
  have hsum : sourceMass P_O A + sourceMass P_O J = 1 :=
    sourceMass_add_compl hsupp (atomCore_subset Cn S_O order)
  have hPA_lt : sourceMass P_O A < 1 := by linarith
  obtain ⟨a, b, hab, ha_eq, hb_eq, hmix⟩ :=
    pmf_eq_mix_condPMF hsupp (atomCore_subset Cn S_O order) hPA_pos hPA_lt
  change P_O = (condPMF P_O A).mix hab (condPMF P_O J) at hmix
  have ha_pos : 0 < a := by exact_mod_cast (ha_eq.symm ▸ hPA_pos)
  have hb_pos : 0 < b := by exact_mod_cast (hb_eq.symm ▸ hPJ_pos)
  have hne_cond : condPMF P_O A ≠ condPMF P_O J := fun heq ↦ by
    have hmem : a₀ ∈ (condPMF P_O A).support :=
      (mem_support_condPMF_iff hPA_pos a₀).mpr ⟨ha₀, ha₀_pos⟩
    rw [congrArg PMF.support heq] at hmem
    exact (mem_sdiff.mp (support_condPMF_subset hPJ_pos hmem)).2 ha₀
  have hconc_le := add_mul_pmfShannonEntropyReal_le_mix hab (condPMF P_O A) (condPMF P_O J)
  have hconc_ne : (a : ℝ) * pmfShannonEntropyReal (condPMF P_O A) +
      (b : ℝ) * pmfShannonEntropyReal (condPMF P_O J) ≠
      pmfShannonEntropyReal ((condPMF P_O A).mix hab (condPMF P_O J)) :=
    (add_mul_pmfShannonEntropyReal_eq_mix_iff ha_pos hb_pos hab _ _).not.mpr hne_cond
  have hstrict : (a : ℝ) * pmfShannonEntropyReal (condPMF P_O A) +
      (b : ℝ) * pmfShannonEntropyReal (condPMF P_O J) <
      pmfShannonEntropyReal P_O := by
    rw [← hmix] at hconc_le hconc_ne
    exact lt_of_le_of_ne hconc_le hconc_ne
  have hJ_nn : 0 ≤ (b : ℝ) * pmfShannonEntropyReal (condPMF P_O J) :=
    mul_nonneg (hb_eq ▸ hPJ_pos.le) (pmfShannonEntropyReal_nonneg _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← mul_div_assoc, ← ha_eq]
  exact div_lt_div_of_pos_right (by linarith) hlog2

end ExactZeroDistortionRate

/-! ### Section III projection API on `DeductiveSource` -/

namespace DeductiveSource

variable {S : Type*} [DecidableEq S]

/-- Core probability mass `P_A = P_O(\Atom(S_O))` of a `DeductiveSource`. -/
def coreMass (src : DeductiveSource S) : ℝ := sourceMass src.pO src.atomCore

theorem coreMass_def (src : DeductiveSource S) :
    src.coreMass = sourceMass src.pO src.atomCore := by
  cases src; unfold coreMass; rfl

/-- Conditional distribution `\pi_A` on `\Atom(S_O)` of a `DeductiveSource`. -/
def coreCondPMF (src : DeductiveSource S) : PMF S := condPMF src.pO src.atomCore

theorem coreCondPMF_def (src : DeductiveSource S) :
    src.coreCondPMF = condPMF src.pO src.atomCore := by
  cases src; unfold coreCondPMF; rfl

/-- Core disjointness (`IsCoreDisjoint`) of a `DeductiveSource` on reconstruction alphabet
`S_hat`. -/
def isCoreDisjoint (src : DeductiveSource S) (S_hat : Finset S) : Prop :=
  IsCoreDisjoint src.Cn src.sO S_hat src.order

theorem isCoreDisjoint_def (src : DeductiveSource S) (S_hat : Finset S) :
    src.isCoreDisjoint S_hat = IsCoreDisjoint src.Cn src.sO S_hat src.order := by
  cases src; unfold isCoreDisjoint; rfl

/-- **Theorem 3.1** lifted to a `DeductiveSource`. -/
theorem semanticRateDistortion_zero_eq [Fintype S] (src : DeductiveSource S)
    {S_hat : Finset S} (hA_ne : src.atomCore.Nonempty) (hA_sub : src.atomCore ⊆ S_hat)
    (hdisj : src.isCoreDisjoint S_hat) :
    src.semanticRateDistortion S_hat 0 = src.coreMass * pmfEntropyBase 2 src.coreCondPMF := by
  rw [DeductiveSource.semanticRateDistortion_def, DeductiveSource.coreMass_def,
    DeductiveSource.coreCondPMF_def, DeductiveSource.atomCore_def]
  rw [DeductiveSource.atomCore_def] at hA_ne hA_sub
  rw [DeductiveSource.isCoreDisjoint_def] at hdisj
  exact Papers.arxiv_2604_15698.semanticRateDistortion_zero_eq
    src.support_subset hA_ne hA_sub hdisj

end DeductiveSource

/-! ### Appendix C: Concrete minimal exact zero-distortion example (Example 11.2) -/

section ConcreteMinimalZeroRateExample

/-- Deductive closure operator for **Example 11.2** (Appendix C), generated by
the single Horn rule `c ← a, b` on `S_O = {0, 1, 2}` (`a = 0, b = 1, c = 2`). -/
@[expose] def exMinimalClosure : ClosureOperator (Finset ExThreeStmt) where
  toFun Γ := if (0 : ExThreeStmt) ∈ Γ ∧ (1 : ExThreeStmt) ∈ Γ then insert 2 Γ else Γ
  monotone' _ _ hsub := by
    dsimp only; split_ifs with h1 h2 h2
    · exact insert_subset_insert 2 hsub
    · exact False.elim (h2 ⟨hsub h1.1, hsub h1.2⟩)
    · exact hsub.trans (subset_insert 2 _)
    · exact hsub
  le_closure' Γ := by split_ifs <;> [exact subset_insert 2 Γ; exact Finset.Subset.rfl]
  idempotent' Γ := by split_ifs with h1 h2 <;> [rw [insert_idem]; rfl; rfl]

/-- In **Example 11.2** (Appendix C), `\Atom(S_O) = \Ess(S_O) = {0, 1}`
(`{a, b}`) and `J = {2}` (`{c}`). -/
theorem exMinimalClosure_atomCore :
    atomCore exMinimalClosure ({0, 1, 2} : Finset ExThreeStmt) [0, 1, 2] = {0, 1} ∧
      essentialSet exMinimalClosure ({0, 1, 2} : Finset ExThreeStmt) = {0, 1} ∧
      redundantPart exMinimalClosure ({0, 1, 2} : Finset ExThreeStmt) [0, 1, 2] = {2} := by decide

/-- In **Example 11.2** (Appendix C), `zeroDistortionSet` for `a = 0` is `{0}` and for `b = 1`
is `{1}`, so Assumption 3.1 (`IsCoreDisjoint`) holds. -/
theorem exMinimalClosure_isCoreDisjoint :
    IsCoreDisjoint exMinimalClosure ({0, 1, 2} : Finset ExThreeStmt)
      ({0, 1, 2} : Finset ExThreeStmt) [0, 1, 2] := by
  rw [isCoreDisjoint_iff]
  intro a₁ ha₁ a₂ ha₂ hne
  have h0 : zeroDistortionSet exMinimalClosure {0, 1, 2} {0, 1, 2} 0 = {0} := by
    ext x; simp only [mem_zeroDistortionSet_iff, closureDistortion_eq_zero_iff]; revert x; decide
  have h1 : zeroDistortionSet exMinimalClosure {0, 1, 2} {0, 1, 2} 1 = {1} := by
    ext x; simp only [mem_zeroDistortionSet_iff, closureDistortion_eq_zero_iff]; revert x; decide
  have hA : atomCore exMinimalClosure ({0, 1, 2} : Finset ExThreeStmt) [0, 1, 2] = {0, 1} := by
    decide
  rw [hA] at ha₁ ha₂
  rcases mem_insert.mp ha₁ with rfl | ha₁' <;> rcases mem_insert.mp ha₂ with rfl | ha₂'
  · exact False.elim (hne rfl)
  · rw [mem_singleton.mp ha₂', h0, h1]; decide
  · rw [mem_singleton.mp ha₁', h1, h0]; decide
  · exact False.elim (hne ((mem_singleton.mp ha₁').trans (mem_singleton.mp ha₂').symm))

theorem exMinimal_nonempty : ({0, 1, 2} : Finset ExThreeStmt).Nonempty := ⟨0, by decide⟩

/-- Concrete `DeductiveSource` instantiation of **Example 11.2** (Appendix C)
under the uniform source on `{0, 1, 2}`. -/
def exMinimalSource : DeductiveSource ExThreeStmt where
  Cn := exMinimalClosure
  sO := {0, 1, 2}
  order := [0, 1, 2]
  isCanonicalOrder := isCanonicalOrder_iff.mpr ⟨by decide, by decide⟩
  pO := uniformOnFinset ({0, 1, 2} : Finset ExThreeStmt) exMinimal_nonempty
  support_subset := (support_uniformOnFinset ({0, 1, 2} : Finset ExThreeStmt)
    exMinimal_nonempty).subset

/-- **Example 11.2** (Appendix C): for the uniform source on `S_O = {a, b, c}`
with `c ∈ Cn({a, b})`, the exact zero-distortion rate under closure fidelity is `2 / 3` bits. -/
theorem exMinimalZeroRate_value :
    let S_O : Finset ExThreeStmt := {0, 1, 2}
    let hS_O : S_O.Nonempty := ⟨0, by decide⟩
    semanticRateDistortion exMinimalClosure S_O S_O (uniformOnFinset S_O hS_O) 0 = 2 / 3 := by
  intro S_O hS_O
  have hA : atomCore exMinimalClosure S_O [0, 1, 2] = {0, 1} := exMinimalClosure_atomCore.1
  have hA_ne : (atomCore exMinimalClosure S_O [0, 1, 2]).Nonempty := hA ▸ ⟨0, by decide⟩
  have hA_sub : atomCore exMinimalClosure S_O [0, 1, 2] ⊆ S_O :=
    atomCore_subset exMinimalClosure S_O [0, 1, 2]
  rw [semanticRateDistortion_zero_uniform hA_ne hA_sub exMinimalClosure_isCoreDisjoint, hA]
  have hcardA : ({0, 1} : Finset ExThreeStmt).card = 2 := by decide
  have hcardS : S_O.card = 3 := by decide
  have hlog2 : Real.logb 2 2 = 1 := by rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  rw [hcardA, hcardS, Nat.cast_ofNat, Nat.cast_ofNat, hlog2]; norm_num

/-- **Example 11.2** (Appendix C) evaluated directly on `exMinimalSource`. -/
theorem exMinimalSource_semanticRateDistortion_zero :
    exMinimalSource.semanticRateDistortion exMinimalSource.sO 0 = 2 / 3 := by
  rw [DeductiveSource.semanticRateDistortion_def]
  unfold exMinimalSource; exact exMinimalZeroRate_value

/-- **Example 11.2** (Appendix C): strict deductive compression gain
`R_{\mathrm{sem}}(0) = 2 / 3 < \log_2 3 = R(0; d_H)` on `S_O = {a, b, c}`. -/
theorem exMinimalZeroRate_lt_hamming :
    let S_O : Finset ExThreeStmt := {0, 1, 2}
    let hS_O : S_O.Nonempty := ⟨0, by decide⟩
    semanticRateDistortion exMinimalClosure S_O S_O (uniformOnFinset S_O hS_O) 0 <
      rateDistortion S_O hammingDistortion (uniformOnFinset S_O hS_O) 0 ∧
    rateDistortion S_O hammingDistortion (uniformOnFinset S_O hS_O) 0 = Real.logb 2 3 := by
  intro S_O hS_O
  have hfull : (uniformOnFinset S_O hS_O).support = (S_O : Set ExThreeStmt) :=
    support_uniformOnFinset S_O hS_O
  have hA_ne : (atomCore exMinimalClosure S_O [0, 1, 2]).Nonempty :=
    exMinimalClosure_atomCore.1 ▸ ⟨0, by decide⟩
  have hJ_ne : (redundantPart exMinimalClosure S_O [0, 1, 2]).Nonempty :=
    exMinimalClosure_atomCore.2.2 ▸ ⟨2, by decide⟩
  obtain ⟨hlt, heq⟩ := semanticRateDistortion_zero_lt_hamming hfull hA_ne hJ_ne Finset.Subset.rfl
    exMinimalClosure_isCoreDisjoint
  refine ⟨hlt, ?_⟩
  rw [heq, pmfEntropyBase_two_uniformOnFinset, show S_O.card = 3 by decide, Nat.cast_ofNat]

end ConcreteMinimalZeroRateExample

end Papers.arxiv_2604_15698

end
