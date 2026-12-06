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

public import PaperLib.InformationTheory.Entropy.GraphEntropy.Korner
public import PaperLib.InformationTheory.RateDistortion.HypergraphEntropy
public import Papers.arxiv_2604_15698.ConfusableCoreDefs

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Zero-Distortion Rate with Confusable Cores

Formalization of Section IV, Appendix A.2, and Example 11.4 (Appendix C) of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v1`):
Lemmas 4.1–4.2, hypergraph equivalences and Theorem 4.1
(`semanticRateDistortion_zero_eq_hypergraphEntropy`), Corollary 4.1
(`hypergraphEntropy_eq_kornerGraphEntropy`, `semanticRateDistortion_zero_eq_kornerGraphEntropy`),
Subsection IV.D consistency (`hypergraphEntropy_eq_pmfEntropyBase_of_isCoreDisjoint`,
`kornerGraphEntropy_eq_pmfEntropyBase_of_isCoreDisjoint`), bridges to
`InformationTheory.hypergraphEntropy` (`ofReal_hypergraphEntropy_eq_informationTheory`) and
`InformationTheory.kornerEntropy` (`kornerGraphEntropy_eq_informationTheory`), and Example 11.4
(`exConfusableClosure`, `exConfusableZeroRateClosure`, `exConfusableZeroRate_lt_disjointBound`).

## Source correspondence

- Section IV (`main.tex:950-1126`), Appendix A.2 (`main.tex:2421-2522`), and Example 11.4
  (Appendix C, `main.tex:3583-3614`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Hypergraph
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section IV.A: Zero-distortion closure membership and infeasibility (Lemmas 4.1–4.2) -/

section ConfusableCoreLemmas

variable {S : Type*} [DecidableEq S]

/-- **Lemma 4.1**: if `s ∈ S_O` and
`d_{\Cn}(s, \hat s \mid S_O) = 0`, then `\hat s ∈ \Cn(S_O)`. -/
theorem mem_closure_of_closureDistortion_eq_zero {Cn : ClosureOperator (Finset S)}
    {S_O : Finset S} {s s_hat : S} (hs : s ∈ S_O) (h0 : closureDistortion Cn S_O s s_hat = 0) :
    s_hat ∈ Cn S_O :=
  ((closureDistortion_eq_zero_iff_of_mem Cn hs) s_hat).mp h0 ▸
    Cn.le_closure _ (mem_insert_self _ _)

/-- For `s ∈ S_O`, every zero-distortion reconstruction `\hat s ∈ R_{\Cn}(s)` lies in
`\hat S_O ∩ \Cn(S_O)`. -/
theorem zeroDistortionSet_subset_inter_closure {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {s : S} (hs : s ∈ S_O) :
    zeroDistortionSet Cn S_O S_hat s ⊆ S_hat ∩ Cn S_O := fun _ h ↦
  mem_inter.mpr ⟨(mem_zeroDistortionSet_iff.mp h).1,
    mem_closure_of_closureDistortion_eq_zero hs (mem_zeroDistortionSet_iff.mp h).2⟩

/-- **Redundant absorption of zero-distortion reconstructions** (Lemma 4.1 & Proposition 2.2). -/
theorem closureDistortion_redundantPart_eq_zero_of_eq_zero {Cn : ClosureOperator (Finset S)}
    {S_O : Finset S} {order : List S} {s j s_hat : S} (hs : s ∈ S_O)
    (h0 : closureDistortion Cn S_O s s_hat = 0) (hj : j ∈ redundantPart Cn S_O order) :
    closureDistortion Cn S_O j s_hat = 0 :=
  closureDistortion_eq_zero_of_mem_redundantPart hj (mem_closure_of_closureDistortion_eq_zero hs h0)

/-- For any `s ∈ S_O` and any redundant symbol `j ∈ S_O \ \Atom(S_O)`, `R_{\Cn}(s) ⊆ R_{\Cn}(j)`. -/
theorem zeroDistortionSet_subset_of_mem_redundantPart {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {s j : S} (hs : s ∈ S_O)
    (hj : j ∈ redundantPart Cn S_O order) :
    zeroDistortionSet Cn S_O S_hat s ⊆ zeroDistortionSet Cn S_O S_hat j := fun _ h ↦
  mem_zeroDistortionSet_iff.mpr ⟨(mem_zeroDistortionSet_iff.mp h).1,
    closureDistortion_redundantPart_eq_zero_of_eq_zero hs (mem_zeroDistortionSet_iff.mp h).2 hj⟩

/-- **Lemma 4.2**: if `P_O s ≠ 0` and
`R_{\Cn}(s) = ∅`, then the zero-distortion feasible test-channel set is empty. -/
theorem feasibleTestChannels_zero_eq_empty_of_zeroDistortionSet_eq_empty [Fintype S]
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {P_O : PMF S} {s : S}
    (hs0 : P_O s ≠ 0) (hempty : zeroDistortionSet Cn S_O S_hat s = ∅) :
    feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun W hW ↦ ?_
  rcases mem_feasibleTestChannels_iff.mp hW with ⟨hW_supp, hW_dist⟩
  have hW_zero := ((expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)) P_O W).mp
    (le_antisymm hW_dist (expectedDistortion_nonneg (closureDistortion_nonneg Cn S_O) P_O W))
  obtain ⟨s_hat, hsh⟩ := (W s).support_nonempty
  exact notMem_empty s_hat (hempty ▸ mem_zeroDistortionSet_iff.mpr
    ⟨hW_supp s hs0 hsh, hW_zero s hs0 s_hat hsh⟩)

/-- **Lemma 4.2**: if there exists `s` with
`P_O s ≠ 0` and `R_{\Cn}(s) = ∅`, then `R_{\mathrm{sem}}(0; d_{\Cn}, P_O) = +∞` (`⊤ : EReal`). -/
theorem semanticRateDistortionEReal_zero_eq_top_of_empty [Fintype S]
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {P_O : PMF S} {s : S}
    (hs0 : P_O s ≠ 0) (hempty : zeroDistortionSet Cn S_O S_hat s = ∅) :
    semanticRateDistortionEReal Cn S_O S_hat P_O 0 = ⊤ := by
  rw [semanticRateDistortionEReal_def, rateDistortionEReal_def,
    feasibleTestChannels_zero_eq_empty_of_zeroDistortionSet_eq_empty hs0 hempty,
    Set.image_empty, sInf_empty]

end ConfusableCoreLemmas

/-! ### Section IV.B: Hypergraph entropy characterizations and Theorem 4.1 -/

section ConfusableZeroRateTheorem

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
private noncomputable def hypergraphSelector
    (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S) (P_O : PMF S) (W : Finset S) : S :=
  if h : ∃ s_hat ∈ S_hat, ∀ a ∈ W, s_hat ∈ zeroDistortionSet Cn S_O S_hat a then h.choose
  else P_O.support_nonempty.some

private lemma map_hypergraphSelector_mem
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    {K : DiscreteChannel S (Finset S)}
    (hK : K ∈ coreDownwardHypergraphChannels Cn S_O S_hat order P_O) :
    (fun a ↦ (K a).map (hypergraphSelector Cn S_O S_hat P_O)) ∈
      coreZeroDistortionChannels Cn S_O S_hat order P_O := by
  rw [mem_coreZeroDistortionChannels_iff]; intro a ha ha0 s_hat hsh
  rcases (PMF.mem_support_map_iff _ (K a) s_hat).mp hsh with ⟨W, hW, rfl⟩
  obtain ⟨hW_mem, haW⟩ := (mem_coreDownwardHypergraphChannels_iff.mp hK) a ha ha0 W hW
  obtain ⟨_, _, hex⟩ := mem_coreDownwardHypergraph_iff.mp hW_mem
  simp only [hypergraphSelector, hex, ↓reduceDIte]; exact hex.choose_spec.2 a haW

/-- Equivalence of `hypergraphEntropy` with the downward-closed hyperedge-channel formulation
(Eq. (4.1), `main.tex:1031`) over `\Gamma_0` (`coreDownwardHypergraphChannels`). -/
theorem hypergraphEntropy_eq_sInf_coreDownwardHypergraphChannels
    (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S) (order : List S) (P_O : PMF S) :
    hypergraphEntropy Cn S_O S_hat order P_O =
      sInf ((channelMutualInfo (condPMF P_O (atomCore Cn S_O order))) ''
        coreDownwardHypergraphChannels Cn S_O S_hat order P_O) := by
  set π := condPMF P_O (atomCore Cn S_O order)
  rcases Set.eq_empty_or_nonempty (coreZeroDistortionChannels Cn S_O S_hat order P_O) with
    he | ⟨W₀, hW₀⟩
  · rw [hypergraphEntropy_def, he, show coreDownwardHypergraphChannels Cn S_O S_hat order P_O = ∅
      from Set.eq_empty_iff_forall_notMem.mpr fun _ hK ↦ Set.notMem_empty _ (he ▸
        map_hypergraphSelector_mem hK), Set.image_empty, Set.image_empty]
  · refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, _, coreHypergraphChannels_subset_coreDownwardHypergraphChannels
        Cn S_O S_hat order P_O (map_coreHyperedge_mem_coreHypergraphChannels hW₀), rfl⟩ ?_
      rintro _ ⟨K, hK, rfl⟩
      exact (hypergraphEntropy_le_of_mem (map_hypergraphSelector_mem hK)).trans
        (channelMutualInfo_map_le π K _)
    · rw [hypergraphEntropy_def]
      refine le_csInf ⟨_, W₀, hW₀, rfl⟩ ?_; rintro _ ⟨W_A, hW_A, rfl⟩
      exact (csInf_le ⟨0, by rintro _ ⟨K, _, rfl⟩; exact channelMutualInfo_nonneg π K⟩
        (Set.mem_image_of_mem _ (coreHypergraphChannels_subset_coreDownwardHypergraphChannels
          Cn S_O S_hat order P_O (map_coreHyperedge_mem_coreHypergraphChannels hW_A)))).trans
        (channelMutualInfo_map_le π W_A (coreHyperedge Cn S_O order))

/-- Equivalence of `hypergraphEntropy` with the maximal hyperedge-channel formulation over
`\mathcal{E}_0` (`coreHypergraphChannels`). -/
theorem hypergraphEntropy_eq_sInf_coreHypergraphChannels
    (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S) (order : List S) (P_O : PMF S) :
    hypergraphEntropy Cn S_O S_hat order P_O =
      sInf ((channelMutualInfo (condPMF P_O (atomCore Cn S_O order))) ''
        coreHypergraphChannels Cn S_O S_hat order P_O) := by
  set π := condPMF P_O (atomCore Cn S_O order)
  rcases Set.eq_empty_or_nonempty (coreZeroDistortionChannels Cn S_O S_hat order P_O) with
    he | ⟨W₀, hW₀⟩
  · rw [hypergraphEntropy_def, he, show coreHypergraphChannels Cn S_O S_hat order P_O = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ hK ↦ Set.notMem_empty _ (he ▸
        map_hypergraphSelector_mem (coreHypergraphChannels_subset_coreDownwardHypergraphChannels
          Cn S_O S_hat order P_O hK)), Set.image_empty, Set.image_empty]
  · refine le_antisymm ?_ ?_
    · rw [hypergraphEntropy_eq_sInf_coreDownwardHypergraphChannels]
      refine le_csInf ⟨_, _, map_coreHyperedge_mem_coreHypergraphChannels hW₀, rfl⟩ ?_
      rintro _ ⟨K, hK, rfl⟩
      exact csInf_le ⟨0, by rintro _ ⟨K', _, rfl⟩; exact channelMutualInfo_nonneg π K'⟩
        (Set.mem_image_of_mem _ (coreHypergraphChannels_subset_coreDownwardHypergraphChannels
          Cn S_O S_hat order P_O hK))
    · rw [hypergraphEntropy_def]
      refine le_csInf ⟨_, W₀, hW₀, rfl⟩ ?_; rintro _ ⟨W_A, hW_A, rfl⟩
      exact (csInf_le ⟨0, by rintro _ ⟨K, _, rfl⟩; exact channelMutualInfo_nonneg π K⟩
        (Set.mem_image_of_mem _ (map_coreHyperedge_mem_coreHypergraphChannels hW_A))).trans
        (channelMutualInfo_map_le π W_A (coreHyperedge Cn S_O order))

/-- Homogenizing any `W_A ∈ coreZeroDistortionChannels Cn S_O S_hat order P_O` across the
redundant part yields a globally feasible zero-distortion test channel. -/
theorem homogenizeChannel_mem_feasibleTestChannels_zero_of_mem_coreZeroDistortionChannels
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order)) {W_A : DiscreteChannel S S}
    (hW_A : W_A ∈ coreZeroDistortionChannels Cn S_O S_hat order P_O) :
    homogenizeChannel (atomCore Cn S_O order) P_O W_A ∈
      feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O 0 := by
  rw [mem_coreZeroDistortionChannels_iff] at hW_A; set A := atomCore Cn S_O order
  have hq_supp : (channelOutputPMF (condPMF P_O A) W_A).support ⊆
      ((S_hat ∩ Cn S_O : Finset S) : Set S) := by
    rw [support_channelOutputPMF_subset_iff]; intro a ha_cond
    have ha := (mem_support_condPMF_iff hPA a).mp (((condPMF P_O A).mem_support_iff a).mpr ha_cond)
    exact (hW_A a ha.1 ha.2).trans <| Finset.coe_subset.mpr
      (zeroDistortionSet_subset_inter_closure (atomCore_subset Cn S_O order ha.1))
  refine mem_feasibleTestChannels_iff.mpr ⟨fun s hs ↦ ?_, le_of_eq ?_⟩
  · by_cases hsA : s ∈ A
    · rw [homogenizeChannel_apply_of_mem P_O W_A hsA]
      exact (hW_A s hsA hs).trans (Finset.coe_subset.mpr (zeroDistortionSet_subset Cn S_O S_hat s))
    · rw [homogenizeChannel_apply_of_notMem P_O W_A hsA]
      exact hq_supp.trans (Finset.coe_subset.mpr inter_subset_left)
  · rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)]
    intro s hs s_hat hsh
    by_cases hsA : s ∈ A
    · rw [homogenizeChannel_apply_of_mem P_O W_A hsA] at hsh
      exact (mem_zeroDistortionSet_iff.mp (hW_A s hsA hs hsh)).2
    · rw [homogenizeChannel_apply_of_notMem P_O W_A hsA] at hsh
      exact closureDistortion_eq_zero_of_mem_redundantPart
        (mem_sdiff.mpr ⟨hsupp ((P_O.mem_support_iff s).mpr hs), hsA⟩) (mem_inter.mp (hq_supp hsh)).2

/-- **Theorem 4.1**: under Assumption 4.1
(`HasSourceCoreCoverage`), `R_{\mathrm{sem}}(0) = P_A H_{\Gamma_0}(\pi_A)`. -/
theorem semanticRateDistortion_zero_eq_hypergraphEntropy
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hcov : HasSourceCoreCoverage Cn S_O S_hat order P_O) :
    semanticRateDistortion Cn S_O S_hat P_O 0 =
      sourceMass P_O (atomCore Cn S_O order) * hypergraphEntropy Cn S_O S_hat order P_O := by
  set A := atomCore Cn S_O order
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · rw [← h0, zero_mul]
    exact (hasSourceCoreCoverage_iff.mp hcov).elim
      (fun h ↦ semanticRateDistortion_zero_of_sourceMass_eq_zero hsupp h0.symm h.2)
      (fun h ↦ False.elim (h.1.ne h0))
  · obtain ⟨W_A₀, hW_A₀⟩ := coreZeroDistortionChannels_nonempty P_O
      ((hasSourceCoreCoverage_iff.mp hcov).elim (fun h ↦ False.elim (hPA.ne' h.1)) And.right)
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hPA, hypergraphEntropy_def]
      refine le_csInf ⟨_, W_A₀, hW_A₀, rfl⟩ ?_; rintro _ ⟨W_A, hW_A, rfl⟩
      rw [div_le_iff₀' hPA, semanticRateDistortion_def]
      exact (rateDistortion_le_of_mem
        (homogenizeChannel_mem_feasibleTestChannels_zero_of_mem_coreZeroDistortionChannels
          hsupp hPA hW_A)).trans_eq (channelMutualInfo_homogenizeChannel A P_O W_A)
    · rw [semanticRateDistortion_def, rateDistortion_def]
      refine le_csInf ⟨_, _,
        homogenizeChannel_mem_feasibleTestChannels_zero_of_mem_coreZeroDistortionChannels
          hsupp hPA hW_A₀, rfl⟩ ?_; rintro _ ⟨W, hW_mem, rfl⟩
      rcases mem_feasibleTestChannels_iff.mp hW_mem with ⟨hW_supp, hW_dist⟩
      have hW_zero := ((expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)) P_O W).mp
        (le_antisymm hW_dist (expectedDistortion_nonneg (closureDistortion_nonneg Cn S_O) P_O W))
      exact (mul_le_mul_of_nonneg_left (hypergraphEntropy_le_of_mem
        (mem_coreZeroDistortionChannels_iff.mpr fun a _ ha0 s_hat hsh ↦
          mem_zeroDistortionSet_iff.mpr ⟨hW_supp a ha0 hsh, hW_zero a ha0 s_hat hsh⟩))
        hPA.le).trans (mul_channelMutualInfo_condPMF_le P_O A W)

/-- When `\Atom(S_O) ⊆ \hat S_O`, `H_{\Gamma_0}(\pi_A) ≤ H(\pi_A)`. -/
theorem hypergraphEntropy_le_pmfEntropyBase {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (P_O : PMF S)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) :
    hypergraphEntropy Cn S_O S_hat order P_O ≤
      pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) := by
  refine (hypergraphEntropy_le_of_mem (W_A := PMF.pure) (mem_coreZeroDistortionChannels_iff.mpr
    fun a ha _ s_hat hsh ↦ ?_)).trans_eq ?_
  · obtain rfl : s_hat = a := by simpa using hsh
    exact self_mem_zeroDistortionSet (hA_sub ha)
  · rw [channelMutualInfo_def, show channelOutputPMF _ PMF.pure = _ from PMF.bind_pure _,
      Finset.sum_eq_zero fun _ _ ↦ by simp, sub_zero, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def]

end ConfusableZeroRateTheorem

/-! ### Sections IV.C–IV.D: Graph-entropy reduction and disjoint-core consistency -/

section CoreGraphReductionAndDisjointness

variable {S : Type*} [DecidableEq S]

theorem coreDownwardHypergraph_subset_graphIndependentSets (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) :
    coreDownwardHypergraph Cn S_O S_hat order ⊆ graphIndependentSets Cn S_O S_hat order := by
  intro W hW
  rcases mem_coreDownwardHypergraph_iff.mp hW with ⟨hWA, hne, s_hat, _, hall⟩
  exact mem_graphIndependentSets_iff.mpr ⟨hWA, hne, fun a₁ ha₁ a₂ ha₂ hadj ↦
    Finset.disjoint_left.mp (coreIncompatibilityGraph_adj.mp hadj).2.2.2
      (hall a₁ ha₁) (hall a₂ ha₂)⟩

/-- Under `HasPairwiseRealisability`, the downward-closed zero-distortion hypergraph `\Gamma_0`
coincides with `\Ind(G_{\mathrm{inc}})`. -/
theorem coreDownwardHypergraph_eq_graphIndependentSets {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S}
    (hpair : HasPairwiseRealisability Cn S_O S_hat order) :
    coreDownwardHypergraph Cn S_O S_hat order = graphIndependentSets Cn S_O S_hat order := by
  refine Subset.antisymm (coreDownwardHypergraph_subset_graphIndependentSets Cn S_O S_hat order)
    fun I hI ↦ ?_
  rcases mem_graphIndependentSets_iff.mp hI with ⟨hIA, hne, hind⟩
  exact mem_coreDownwardHypergraph_iff.mpr ⟨hIA, hne,
    (hasPairwiseRealisability_iff.mp hpair) I hIA hne fun a₁ ha₁ a₂ ha₂ hne' hd ↦
      hind a₁ ha₁ a₂ ha₂ (coreIncompatibilityGraph_adj.mpr ⟨hIA ha₁, hIA ha₂, hne', hd⟩)⟩

variable [Fintype S]

/-- **Corollary 4.1(a)**: under `HasPairwiseRealisability`,
`H_{\Gamma_0}(\pi_A) = H_{G_{\mathrm{inc}}}(\pi_A)`. -/
theorem hypergraphEntropy_eq_kornerGraphEntropy {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (P_O : PMF S)
    (hpair : HasPairwiseRealisability Cn S_O S_hat order) :
    hypergraphEntropy Cn S_O S_hat order P_O = kornerGraphEntropy Cn S_O S_hat order P_O := by
  rw [hypergraphEntropy_eq_sInf_coreDownwardHypergraphChannels, kornerGraphEntropy_def]
  congr 2; ext K
  simp [mem_coreDownwardHypergraphChannels_iff, mem_graphIndependentSetChannels_iff,
    coreDownwardHypergraph_eq_graphIndependentSets hpair]

/-- **Corollary 4.1(b)**: under `HasSourceCoreCoverage`
and `HasPairwiseRealisability`, `R_{\mathrm{sem}}(0) = P_A H_{G_{\mathrm{inc}}}(\pi_A)`. -/
theorem semanticRateDistortion_zero_eq_kornerGraphEntropy
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hcov : HasSourceCoreCoverage Cn S_O S_hat order P_O)
    (hpair : HasPairwiseRealisability Cn S_O S_hat order) :
    semanticRateDistortion Cn S_O S_hat P_O 0 =
      sourceMass P_O (atomCore Cn S_O order) * kornerGraphEntropy Cn S_O S_hat order P_O := by
  rw [semanticRateDistortion_zero_eq_hypergraphEntropy hsupp hcov,
    hypergraphEntropy_eq_kornerGraphEntropy P_O hpair]

/-- **Subsection IV.D**: when `HasCoreCoverage`, `IsCoreDisjoint`, and `0 < P_A` hold,
`H_{\Gamma_0}(\pi_A) = H(\pi_A)`. -/
theorem hypergraphEntropy_eq_pmfEntropyBase_of_isCoreDisjoint
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order)) (hcov : HasCoreCoverage Cn S_O S_hat order)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    hypergraphEntropy Cn S_O S_hat order P_O =
      pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order; set π := condPMF P_O A
  let φ : S → S := fun a ↦ if h : (zeroDistortionSet Cn S_O S_hat a).Nonempty then h.choose else a
  have hφ_mem : ∀ {a : S}, a ∈ A → φ a ∈ zeroDistortionSet Cn S_O S_hat a := fun {a} ha ↦ by
    have hne := (hasCoreCoverage_iff.mp hcov) a ha
    simp only [φ, hne, ↓reduceDIte]; exact hne.choose_spec
  have hφ_inj : ∀ {a₁ a₂ : S}, a₁ ∈ A → a₂ ∈ A → φ a₁ = φ a₂ → a₁ = a₂ :=
    fun {a₁ a₂} ha₁ ha₂ heq ↦ by_contra fun hne ↦
      Finset.disjoint_left.mp ((isCoreDisjoint_iff.mp hdisj) a₁ ha₁ a₂ ha₂ hne)
        (hφ_mem ha₁) (heq ▸ hφ_mem ha₂)
  let W_φ : DiscreteChannel S S := fun a ↦ PMF.pure (φ a)
  have hW_φ_mem : W_φ ∈ coreZeroDistortionChannels Cn S_O S_hat order P_O :=
    mem_coreZeroDistortionChannels_iff.mpr fun a ha _ s_hat hsh ↦
      (by simpa [W_φ] using hsh : s_hat = φ a) ▸ hφ_mem ha
  have hI_φ : channelMutualInfo π W_φ = pmfEntropyBase 2 π := by
    have hout : channelOutputPMF π W_φ = π.map φ := by rw [channelOutputPMF_def]; rfl
    have hπ0 : ∀ x ∉ A, π x = 0 := fun x hx ↦ by_contra fun hne ↦
      hx (support_condPMF_subset hPA ((π.mem_support_iff x).mpr hne))
    have hmap_apply : ∀ a ∈ A, (π.map φ) (φ a) = π a := fun a ha ↦ by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a]
      · simp
      · intro b _ hba; by_cases hbA : b ∈ A <;>
          [simp [show φ a ≠ φ b from fun h ↦ hba (hφ_inj ha hbA h).symm]; simp [hπ0 b hbA]]
      · exact fun h ↦ False.elim (h (mem_univ a))
    have hent_map : pmfShannonEntropyReal (π.map φ) = pmfShannonEntropyReal π := by
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
        (Finset.sum_subset (subset_univ _) fun y _ hy ↦ by
          have hy0 : (π.map φ) y = 0 := by_contra fun hne ↦ by
            rcases (PMF.mem_support_map_iff φ π y).mp (((π.map φ).mem_support_iff y).mpr hne)
              with ⟨a, ha, rfl⟩
            exact hy (mem_image_of_mem φ (support_condPMF_subset hPA ha))
          simp [hy0]).symm,
        (Finset.sum_subset (subset_univ A) fun s _ hsA ↦ by simp [hπ0 s hsA]).symm,
        Finset.sum_image fun a₁ ha₁ a₂ ha₂ h ↦ hφ_inj ha₁ ha₂ h]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [hmap_apply a ha]
    rw [channelMutualInfo_def, hout, Finset.sum_eq_zero fun a _ ↦ by simp [W_φ], sub_zero,
      hent_map, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
  refine le_antisymm ((hypergraphEntropy_le_of_mem hW_φ_mem).trans_eq hI_φ) ?_
  rw [hypergraphEntropy_def]; refine le_csInf ⟨_, W_φ, hW_φ_mem, rfl⟩ ?_; rintro _ ⟨W_A, hW_A, rfl⟩
  exact pmfEntropyBase_condPMF_le_channelMutualInfo_of_pairwiseDisjoint hPA
    (by rwa [← isCoreDisjoint_def]) (mem_coreZeroDistortionChannels_iff.mp hW_A)

/-- **Subsection IV.D**: when `HasCoreCoverage`, `IsCoreDisjoint`, and `0 < P_A` hold,
`H_{G_{\mathrm{inc}}}(\pi_A) = H(\pi_A)`. -/
theorem kornerGraphEntropy_eq_pmfEntropyBase_of_isCoreDisjoint
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order)) (hcov : HasCoreCoverage Cn S_O S_hat order)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    kornerGraphEntropy Cn S_O S_hat order P_O =
      pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) := by
  rw [← hypergraphEntropy_eq_kornerGraphEntropy P_O
    (hasPairwiseRealisability_of_isCoreDisjoint hcov hdisj)]
  exact hypergraphEntropy_eq_pmfEntropyBase_of_isCoreDisjoint hPA hcov hdisj

end CoreGraphReductionAndDisjointness

/-! ### Bridges to canonical `PaperLib` hypergraph and Körner graph entropy -/

section CanonicalInformationTheoryBridges

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma channelMutualInfo_congr_support {X Y : Type*} [Fintype X] [Fintype Y]
    {p : PMF X} {W₁ W₂ : DiscreteChannel X Y} (h : ∀ x, p x ≠ 0 → W₁ x = W₂ x) :
    channelMutualInfo p W₁ = channelMutualInfo p W₂ := by
  have hout : channelOutputPMF p W₁ = channelOutputPMF p W₂ := by
    ext y; simp only [channelOutputPMF_apply_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : p x = 0 <;> [simp [hx]; rw [h x hx]]
  have hcond : (∑ x : X, (p x).toReal * pmfShannonEntropyReal (W₁ x)) =
      ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W₂ x) :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : p x = 0 <;> [simp [hx]; rw [h x hx]]
  rw [channelMutualInfo_def, channelMutualInfo_def, hout, hcond]

omit [Fintype S] in
private lemma singleton_mem_coreDownwardHypergraph {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {x : S} (hxA : x ∈ atomCore Cn S_O order)
    (hne : (zeroDistortionSet Cn S_O S_hat x).Nonempty) :
    ({x} : Finset S) ∈ coreDownwardHypergraph Cn S_O S_hat order := by
  obtain ⟨s_hat, hsh⟩ := hne
  refine mem_coreDownwardHypergraph_iff.mpr ⟨singleton_subset_iff.mpr hxA, singleton_nonempty x,
    s_hat, (mem_zeroDistortionSet_iff.mp hsh).1, fun a ha ↦ (mem_singleton.mp ha) ▸ hsh⟩

/-- Bridge from `ConfusableCore.hypergraphEntropy` to `InformationTheory.hypergraphEntropy`
on `coreIncompatHypergraph` for `P_A > 0` and nonempty active `R_{\Cn}(a)`. -/
theorem ofReal_hypergraphEntropy_eq_informationTheory {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order))
    (hcov : ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
      (zeroDistortionSet Cn S_O S_hat a).Nonempty) :
    ENNReal.ofReal (hypergraphEntropy Cn S_O S_hat order P_O) =
      InformationTheory.hypergraphEntropy (coreIncompatHypergraph Cn S_O S_hat order)
        (condPMF P_O (atomCore Cn S_O order)) := by
  set H := coreIncompatHypergraph Cn S_O S_hat order; set π := condPMF P_O (atomCore Cn S_O order)
  have hemp : ∅ ∉ E(H) := fun hmem ↦ by
    rcases mem_coreIncompatHypergraph_edgeSet_iff.mp hmem with ⟨f, hf_ne, _, hf_eq⟩
    exact hf_ne.ne_empty (Finset.coe_injective (by rw [← hf_eq, Finset.coe_empty]))
  have hsing : ∀ x : S, π x ≠ 0 → ({x} : Set S) ∉ E(H) := fun x hx hmem ↦ by
    obtain ⟨hxA, hx0⟩ := (mem_support_condPMF_iff hPA x).mp ((π.mem_support_iff x).mpr hx)
    rcases mem_coreIncompatHypergraph_edgeSet_iff.mp hmem with ⟨f, _, hf_not, hf_eq⟩
    exact hf_not ((Finset.coe_injective (hf_eq.symm.trans (Finset.coe_singleton x).symm)) ▸
      singleton_mem_coreDownwardHypergraph hxA (hcov x hxA hx0))
  have hlt : InformationTheory.hypergraphEntropy H π < ⊤ :=
    (InformationTheory.hypergraphEntropy_lt_top_iff H π).mpr ⟨hemp, hsing⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW_faith, hW_eq⟩ := InformationTheory.hypergraphEntropy_attained H π hemp hsing
    let K : DiscreteChannel S (Finset S) := fun x ↦ (W x).map Subtype.val
    have hK_mem : K ∈ coreDownwardHypergraphChannels Cn S_O S_hat order P_O := by
      rw [mem_coreDownwardHypergraphChannels_iff]; intro a ha ha0 U hU
      rcases (PMF.mem_support_map_iff _ (W a) U).mp hU with ⟨S', hS', rfl⟩
      have hπa := (π.mem_support_iff a).mp ((mem_support_condPMF_iff hPA a).mpr ⟨ha, ha0⟩)
      exact ⟨mem_indepFinsets_coreIncompatHypergraph_iff.mp S'.2,
        (InformationTheory.isHypergraphFaithful_iff H π W).mp hW_faith a S' hπa
          (((W a).mem_support_iff S').mp hS')⟩
    rw [← hW_eq, hypergraphEntropy_eq_sInf_coreDownwardHypergraphChannels]
    have hbdd : BddBelow ((channelMutualInfo π) ''
        coreDownwardHypergraphChannels Cn S_O S_hat order P_O) :=
      ⟨0, by rintro _ ⟨K', _, rfl⟩; exact channelMutualInfo_nonneg π K'⟩
    exact ENNReal.ofReal_le_ofReal ((csInf_le hbdd (Set.mem_image_of_mem _ hK_mem)).trans
      (channelMutualInfo_map_le π W Subtype.val))
  · rw [← ENNReal.ofReal_toReal hlt.ne]; refine ENNReal.ofReal_le_ofReal ?_
    rw [hypergraphEntropy_eq_sInf_coreDownwardHypergraphChannels]
    refine le_csInf ((coreDownwardHypergraphChannels_nonempty_of_active hcov).image _) ?_
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨a₀, ha₀A, ha₀0⟩ := (sourceMass_pos_iff P_O _).mp hPA
    classical
    let lift : Finset S → ↥(InformationTheory.indepFinsets H) := fun U ↦
      if h : U ∈ InformationTheory.indepFinsets H then ⟨U, h⟩ else ⟨{a₀},
        mem_indepFinsets_coreIncompatHypergraph_iff.mpr
          (singleton_mem_coreDownwardHypergraph ha₀A (hcov a₀ ha₀A ha₀0))⟩
    let W : DiscreteChannel S ↥(InformationTheory.indepFinsets H) := fun x ↦ (K x).map lift
    have hW_faith : InformationTheory.IsHypergraphFaithful H π W := by
      rw [InformationTheory.isHypergraphFaithful_iff]; intro x S' hπx hWx
      rcases (PMF.mem_support_map_iff _ (K x) S').mp (((W x).mem_support_iff S').mpr hWx)
        with ⟨U, hU, rfl⟩
      obtain ⟨hxA, hx0⟩ := (mem_support_condPMF_iff hPA x).mp ((π.mem_support_iff x).mpr hπx)
      obtain ⟨hU_mem, hxU⟩ := (mem_coreDownwardHypergraphChannels_iff.mp hK) x hxA hx0 U hU
      have hU_ind : U ∈ InformationTheory.indepFinsets H :=
        mem_indepFinsets_coreIncompatHypergraph_iff.mpr hU_mem
      simp only [lift, hU_ind, ↓reduceDIte]; exact hxU
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((InformationTheory.hypergraphEntropy_le_of_faithful hW_faith).trans
        (ENNReal.ofReal_le_ofReal (channelMutualInfo_map_le π K lift)))).trans_eq
      (ENNReal.toReal_ofReal (channelMutualInfo_nonneg π K))

/-- Bridge to `InformationTheory.hypergraphEntropy` under `HasCoreCoverage` and `P_A > 0`. -/
theorem ofReal_hypergraphEntropy_eq_informationTheory_of_hasCoreCoverage
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order))
    (hcov : HasCoreCoverage Cn S_O S_hat order) :
    ENNReal.ofReal (hypergraphEntropy Cn S_O S_hat order P_O) =
      InformationTheory.hypergraphEntropy (coreIncompatHypergraph Cn S_O S_hat order)
        (condPMF P_O (atomCore Cn S_O order)) :=
  ofReal_hypergraphEntropy_eq_informationTheory hPA fun a ha _ ↦ (hasCoreCoverage_iff.mp hcov) a ha

/-- Bridge to `InformationTheory.hypergraphEntropy` under `HasSourceCoreCoverage` and `P_A > 0`. -/
theorem ofReal_hypergraphEntropy_eq_informationTheory_of_hasSourceCoreCoverage
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hPA : 0 < sourceMass P_O (atomCore Cn S_O order))
    (hcov : HasSourceCoreCoverage Cn S_O S_hat order P_O) :
    ENNReal.ofReal (hypergraphEntropy Cn S_O S_hat order P_O) =
      InformationTheory.hypergraphEntropy (coreIncompatHypergraph Cn S_O S_hat order)
        (condPMF P_O (atomCore Cn S_O order)) :=
  (hasSourceCoreCoverage_iff.mp hcov).elim (fun h ↦ False.elim (hPA.ne' h.1))
    (fun h ↦ ofReal_hypergraphEntropy_eq_informationTheory_of_hasCoreCoverage hPA h.2)

/-- Unconditional bridge identifying `ConfusableCore.kornerGraphEntropy` with canonical
`InformationTheory.kornerEntropy` on `coreIncompatibilityGraph` under `condPMF`. -/
theorem kornerGraphEntropy_eq_informationTheory (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) (P_O : PMF S) :
    kornerGraphEntropy Cn S_O S_hat order P_O =
      InformationTheory.kornerEntropy (coreIncompatibilityGraph Cn S_O S_hat order)
        (condPMF P_O (atomCore Cn S_O order)) := by
  set A := atomCore Cn S_O order; set G := coreIncompatibilityGraph Cn S_O S_hat order
  set π := condPMF P_O A
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A) with h0 | hPA
  · have hzero : ∀ s ∈ A, P_O s = 0 := (sourceMass_eq_zero_iff P_O A).mp h0.symm
    have hπ_eq : π = P_O := by
      rw [show π = condPMF P_O A from rfl, condPMF_def]
      exact dite_eq_right_iff.mpr fun ⟨s, hs, hs0⟩ ↦ (hs0 (hzero s hs)).elim
    have hLHS : kornerGraphEntropy Cn S_O S_hat order P_O = 0 := le_antisymm
      ((kornerGraphEntropy_le_of_mem (K := fun _ ↦ PMF.pure ∅)
        (mem_graphIndependentSetChannels_iff.mpr fun a ha ha0 ↦
          (ha0 (hzero a ha)).elim)).trans_eq (by
        rw [channelMutualInfo_def, show channelOutputPMF (condPMF P_O A) (fun _ ↦
          PMF.pure (∅ : Finset S)) = PMF.pure ∅ from PMF.bind_const _ _]; simp))
      (kornerGraphEntropy_nonneg Cn S_O S_hat order P_O)
    let s_rest : SimpleGraph.IndepFinset G := ⟨Finset.univ \ A, fun x hx _ _ _ hadj ↦
      (mem_sdiff.mp (Finset.mem_coe.mp hx)).2 (coreIncompatibilityGraph_adj.mp hadj).1⟩
    let K₁ : DiscreteChannel S (SimpleGraph.IndepFinset G) := fun v ↦
      if v ∈ A then PMF.pure (SimpleGraph.IndepFinset.singleton G v) else PMF.pure s_rest
    have hK₁_cov : InformationTheory.IsCoveringChannel G K₁ := by
      intro v s hvs; dsimp only [K₁] at hvs; split_ifs at hvs with hv
      · rw [← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hvs
        exact hvs ▸ (SimpleGraph.IndepFinset.mem_singleton v v).mpr rfl
      · rw [← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hvs
        exact hvs ▸ mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    have hK₁_I : channelMutualInfo π K₁ = 0 := by
      rw [channelMutualInfo_congr_support (W₂ := fun _ ↦ PMF.pure s_rest) fun v hv ↦ by
        simp [K₁, show v ∉ A from fun hvA ↦ hv (by rw [hπ_eq, hzero v hvA])]]
      rw [channelMutualInfo_def, show channelOutputPMF π (fun _ ↦ PMF.pure s_rest) =
        PMF.pure s_rest from PMF.bind_const π _]; simp
    exact hLHS.trans (le_antisymm ((InformationTheory.kornerEntropy_le π hK₁_cov).trans_eq hK₁_I)
      (InformationTheory.kornerEntropy_nonneg G π)).symm
  · refine le_antisymm ?_ ?_
    · obtain ⟨K, hK_cov, hK_eq⟩ := InformationTheory.exists_coveringChannel_eq_kornerEntropy G π
      let proj : SimpleGraph.IndepFinset G → Finset S := fun s ↦ s.val ∩ A
      have hK'_mem : (fun x ↦ (K x).map proj) ∈
          graphIndependentSetChannels Cn S_O S_hat order P_O := by
        rw [mem_graphIndependentSetChannels_iff]; intro a ha _ I hI
        rcases (PMF.mem_support_map_iff _ (K a) I).mp hI with ⟨s, hs, rfl⟩
        have haI : a ∈ s.val ∩ A := mem_inter.mpr ⟨hK_cov.mem_support hs, ha⟩
        exact ⟨mem_graphIndependentSets_iff.mpr ⟨inter_subset_right, ⟨a, haI⟩,
          fun a₁ ha₁ a₂ ha₂ hadj ↦ s.isIndep (mem_inter.mp ha₁).1 (mem_inter.mp ha₂).1
            (G.ne_of_adj hadj) hadj⟩, haI⟩
      exact (kornerGraphEntropy_le_of_mem hK'_mem).trans
        ((channelMutualInfo_map_le π K proj).trans_eq hK_eq)
    · rw [kornerGraphEntropy_def]
      refine le_csInf ((graphIndependentSetChannels_nonempty Cn S_O S_hat order P_O).image _) ?_
      rintro _ ⟨K, hK, rfl⟩
      classical
      let lift : Finset S → SimpleGraph.IndepFinset G := fun I ↦
        if h : G.IsIndepSet (I : Set S) then ⟨I, h⟩ else SimpleGraph.IndepFinset.empty G
      let K_cov : DiscreteChannel S (SimpleGraph.IndepFinset G) := fun x ↦
        if π x ≠ 0 then (K x).map lift else PMF.pure (SimpleGraph.IndepFinset.singleton G x)
      have hK_cov : InformationTheory.IsCoveringChannel G K_cov := by
        intro x s hxs; dsimp only [K_cov] at hxs; split_ifs at hxs with hπx
        · rcases (PMF.mem_support_map_iff _ (K x) s).mp
            (((K x).map lift).mem_support_iff s |>.mpr hxs) with ⟨I, hI, rfl⟩
          obtain ⟨hxA, hx0⟩ := (mem_support_condPMF_iff hPA x).mp ((π.mem_support_iff x).mpr hπx)
          obtain ⟨hI_mem, hxI⟩ := (mem_graphIndependentSetChannels_iff.mp hK) x hxA hx0 I hI
          have hI_ind : G.IsIndepSet (I : Set S) :=
            (mem_graphIndependentSets_iff_pairwise.mp hI_mem).2.2
          simp only [lift, hI_ind, ↓reduceDIte]; exact hxI
        · rw [← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hxs
          exact hxs ▸ (SimpleGraph.IndepFinset.mem_singleton x x).mpr rfl
      exact (InformationTheory.kornerEntropy_le π hK_cov).trans
        ((channelMutualInfo_congr_support fun x hx ↦ by simp [K_cov, hx]).trans_le
          (channelMutualInfo_map_le π K lift))

end CanonicalInformationTheoryBridges

/-! ### Appendix C: Example 11.4 — Confusable-core examples -/

section ConfusableCoreExamples

/-- Four-statement ambient universe `{a₁, a₂, b, r} = Fin 4` (`0 = a₁, 1 = a₂, 2 = b/c, 3 = r/u`)
for **Example 11.4** (Appendix C). -/
abbrev ExFourStmt : Type := Fin 4

/-- Deductive closure operator for **Example 11.4** (Appendix C): on
`S_O = {0, 1, 2}` with auxiliary `r = 3 ∉ S_O`, generated by `r ← a₁, a₂` and `a₁, a₂ ← b, r`. -/
@[expose] def exConfusableClosure : ClosureOperator (Finset ExFourStmt) where
  toFun Γ :=
    if (2 : ExFourStmt) ∈ Γ ∧ (3 : ExFourStmt) ∈ Γ then {0, 1, 2, 3}
    else if (0 : ExFourStmt) ∈ Γ ∧ (1 : ExFourStmt) ∈ Γ then insert 3 Γ
    else Γ
  monotone' := by decide
  le_closure' := by decide
  idempotent' := by decide

/-- In **Example 11.4** (Appendix C), `a₁ = 0` and `a₂ = 1` lie in
`\Atom(S_O) = {0, 1, 2}`, and `r = 3 ∈ R_{\Cn}(a₁) ∩ R_{\Cn}(a₂)`. -/
theorem exConfusable_common_zeroDistortionSet :
    let S_O : Finset ExFourStmt := {0, 1, 2}; let S_hat : Finset ExFourStmt := {0, 1, 2, 3}
    atomCore exConfusableClosure S_O [0, 1, 2] = {0, 1, 2} ∧
      zeroDistortionSet exConfusableClosure S_O S_hat 0 = {0, 3} ∧
      zeroDistortionSet exConfusableClosure S_O S_hat 1 = {1, 3} ∧
      (3 : ExFourStmt) ∈ zeroDistortionSet exConfusableClosure S_O S_hat 0 ∩
        zeroDistortionSet exConfusableClosure S_O S_hat 1 := by
  refine ⟨by decide, ?_, ?_, by
    simp only [mem_inter, mem_zeroDistortionSet_iff, closureDistortion_eq_zero_iff]; decide⟩
  · ext x; simp only [mem_zeroDistortionSet_iff, closureDistortion_eq_zero_iff]; revert x; decide
  · ext x; simp only [mem_zeroDistortionSet_iff, closureDistortion_eq_zero_iff]; revert x; decide

/-- **Example 11.4** (Appendix C): Assumption 3.1 (`IsCoreDisjoint`) fails on
`exConfusableClosure`. -/
theorem exConfusable_not_isCoreDisjoint :
    ¬IsCoreDisjoint exConfusableClosure ({0, 1, 2} : Finset ExFourStmt)
      ({0, 1, 2, 3} : Finset ExFourStmt) [0, 1, 2] := by
  rw [isCoreDisjoint_iff]; intro hdisj
  have h3 := mem_inter.mp exConfusable_common_zeroDistortionSet.2.2.2
  exact Finset.disjoint_left.mp (hdisj 0 (by decide) 1 (by decide) (by decide)) h3.1 h3.2

/-- Variant of **Example 11.4** (Appendix C) on `Fin 4` with `S_O = {0, 1, 2}` and
`\hat S_O = {0, 1, 2, 3}` where `{0, 1}`, `{0, 3}`, and `{1, 3}` each generate `{0, 1, 2, 3}`. -/
@[expose] def exConfusableZeroRateClosure : ClosureOperator (Finset ExFourStmt) where
  toFun Γ :=
    if ((0 : ExFourStmt) ∈ Γ ∧ (1 : ExFourStmt) ∈ Γ) ∨
        ((0 : ExFourStmt) ∈ Γ ∧ (3 : ExFourStmt) ∈ Γ) ∨
        ((1 : ExFourStmt) ∈ Γ ∧ (3 : ExFourStmt) ∈ Γ) then {0, 1, 2, 3}
    else Γ
  monotone' := by decide
  le_closure' := by decide
  idempotent' := by decide

/-- For `exConfusableZeroRateClosure`, `\Atom(S_O) = {0, 1}`, `J = {2}`,
`u = 3 ∈ R_{\Cn}(0) ∩ R_{\Cn}(1)`, and `IsCoreDisjoint` fails. -/
theorem exConfusableZeroRate_core_and_overlap :
    let S_O : Finset ExFourStmt := {0, 1, 2}; let S_hat : Finset ExFourStmt := {0, 1, 2, 3}
    atomCore exConfusableZeroRateClosure S_O [0, 1, 2] = {0, 1} ∧
      redundantPart exConfusableZeroRateClosure S_O [0, 1, 2] = {2} ∧
      (3 : ExFourStmt) ∈ zeroDistortionSet exConfusableZeroRateClosure S_O S_hat 0 ∩
        zeroDistortionSet exConfusableZeroRateClosure S_O S_hat 1 ∧
      ¬IsCoreDisjoint exConfusableZeroRateClosure S_O S_hat [0, 1, 2] := by
  have h3 : (3 : ExFourStmt) ∈
      zeroDistortionSet exConfusableZeroRateClosure {0, 1, 2} {0, 1, 2, 3} 0 ∩
        zeroDistortionSet exConfusableZeroRateClosure {0, 1, 2} {0, 1, 2, 3} 1 := by
    simp only [mem_inter, mem_zeroDistortionSet_iff, closureDistortion_eq_zero_iff]; decide
  refine ⟨by decide, by decide, h3, ?_⟩
  rw [isCoreDisjoint_iff]; intro hdisj
  exact Finset.disjoint_left.mp (hdisj 0 (by decide) 1 (by decide) (by decide))
    (mem_inter.mp h3).1 (mem_inter.mp h3).2

/-- Because `u = 3` is a common zero-distortion reconstruction for the core `{0, 1}` (and hence
for redundant `2`), `semanticRateDistortion ... 0 = 0`. -/
theorem exConfusableZeroRate_semanticRateDistortion_eq_zero :
    let S_O : Finset ExFourStmt := {0, 1, 2}; let S_hat : Finset ExFourStmt := {0, 1, 2, 3}
    ∀ {P_O : PMF ExFourStmt}, P_O.support ⊆ (S_O : Set ExFourStmt) →
      semanticRateDistortion exConfusableZeroRateClosure S_O S_hat P_O 0 = 0 := by
  intro S_O S_hat P_O hsupp
  let W₀ : DiscreteChannel ExFourStmt ExFourStmt := fun _ ↦ PMF.pure 3
  have hfeas : W₀ ∈
      feasibleTestChannels S_hat (closureDistortion exConfusableZeroRateClosure S_O) P_O 0 := by
    refine mem_feasibleTestChannels_iff.mpr ⟨fun _ _ ↦ by simp [W₀, S_hat], le_of_eq ?_⟩
    rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg exConfusableZeroRateClosure S_O)]
    intro s hs s_hat hsh; obtain rfl : s_hat = 3 := by simpa [W₀] using hsh
    rw [closureDistortion_eq_zero_iff]
    exact (by decide : ∀ x ∈ S_O, exConfusableZeroRateClosure (insert x (S_O.erase x)) =
      exConfusableZeroRateClosure (insert 3 (S_O.erase x)))
      s (hsupp ((P_O.mem_support_iff s).mpr hs))
  rw [semanticRateDistortion_def]; exact le_antisymm ((rateDistortion_le_of_mem hfeas).trans_eq
    (by simp [channelMutualInfo_def, show channelOutputPMF P_O W₀ = PMF.pure 3 from
      PMF.bind_const P_O (PMF.pure 3), W₀])) (rateDistortion_nonneg S_hat _ P_O 0)

/-- In `exConfusableZeroRateClosure` under the uniform source on `S_O = {0, 1, 2}`, the confusable
core achieves `R_{\mathrm{sem}}(0) = 0 < 2 / 3 = P_A H(\pi_A)`. -/
theorem exConfusableZeroRate_lt_disjointBound :
    let S_O : Finset ExFourStmt := {0, 1, 2}; let S_hat : Finset ExFourStmt := {0, 1, 2, 3}
    let hS_O : S_O.Nonempty := ⟨0, by decide⟩; let P_O := uniformOnFinset S_O hS_O
    let A := atomCore exConfusableZeroRateClosure S_O [0, 1, 2]
    semanticRateDistortion exConfusableZeroRateClosure S_O S_hat P_O 0 = 0 ∧
      sourceMass P_O A * pmfEntropyBase 2 (condPMF P_O A) = 2 / 3 ∧
      semanticRateDistortion exConfusableZeroRateClosure S_O S_hat P_O 0 <
        sourceMass P_O A * pmfEntropyBase 2 (condPMF P_O A) := by
  intro S_O S_hat hS_O P_O A
  have hR0 := exConfusableZeroRate_semanticRateDistortion_eq_zero
    (support_uniformOnFinset S_O hS_O).subset
  have hA : A = {0, 1} := exConfusableZeroRate_core_and_overlap.1
  have hAS : A ⊆ S_O := atomCore_subset exConfusableZeroRateClosure S_O [0, 1, 2]
  have hcongr : ∀ s ∈ A, (P_O s).toReal = (S_O.card : ℝ)⁻¹ := fun s hs ↦ by
    rw [toReal_uniformOnFinset_apply]; simp [hAS hs]
  have hPA : sourceMass P_O A = 2 / 3 := by
    rw [sourceMass_def, Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hA,
      (by decide : ({0, 1} : Finset ExFourStmt).card = 2), (by decide : S_O.card = 3)]
    norm_num
  have hH : pmfEntropyBase 2 (condPMF P_O A) = 1 := by
    rw [condPMF_uniformOnFinset hS_O (hA ▸ ⟨0, by decide⟩) hAS,
      pmfEntropyBase_two_uniformOnFinset, hA, (by decide : ({0, 1} : Finset ExFourStmt).card = 2),
      Nat.cast_ofNat, Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  exact ⟨hR0, by rw [hPA, hH, mul_one], by rw [hR0, hPA, hH, mul_one]; norm_num⟩

end ConfusableCoreExamples

end Papers.arxiv_2604_15698

end
