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

public import PaperLib.InformationTheory.RateDistortion.Duality
public import PaperLib.InformationTheory.RateDistortion.HypergraphEntropy
public import Papers.arxiv_2606_16592.ClosureCore

import PaperLib.InformationTheory.ChannelCapacity.Converse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Semantic Rate--Distortion under Closure-Preserving Fidelity

This module formalizes the rate--distortion and hypergraph-entropy half of Section 3 of Jianfeng
Xu's preprint
*"Closure-Preserving Rate--Distortion for Reversible Logging"* (`arXiv:2606.16592v2`) in Lean with
standard Lean axioms (building on the closure fidelity and deletion-scan core in
`Papers.arxiv_2606_16592.ClosureCore`):

1. **Zero-distortion sets, semantic rate--distortion, and zero-rate threshold**:
   zero-distortion reconstruction sets `zeroDistSet`, the semantic rate--distortion function
   `semanticRateDistortion`, and the zero-rate distortion threshold `zeroRateDistortionThreshold`.
2. **Active-core factorization and zero-distortion hypergraph bridge**:
   paper-local active-core rate--distortion factorization (`activeCore_erateDistortion_eq_zero`,
   `activeCore_erateDistortion_eq_mul`) and the zero-distortion ambiguity hypergraph
   (`zeroDistHypergraph`, `erateDistortion_zero_eq_hypergraphEntropy`,
   `hypergraphEntropy_zeroDistHypergraph_eq_pmfEntropyBase_of_disjoint`).
3. **Zero-distortion confusability hypergraph and entropy law**:
   the core subset `coreSubset`, core mass `coreMass`, conditioned core distribution `coreDist`,
   the zero-distortion confusability hypergraph `semanticConfusabilityHypergraph` and witness
   hyperedges `witnessHyperedge`, the zero-distortion hypergraph entropy law
   (`semanticRateDistortion_zero`), and the disjoint-core Shannon entropy specialization
   (`semanticRateDistortion_zero_of_disjoint`).
4. **General-distortion core factorization**: the core sub-source
   rate--distortion function `semanticCoreRateDistortion`, uniform core-mass upper bounds on
   expected distortion (`expectedDist_semanticDist_le_coreMass`,
   `semanticRateDistortion_eq_zero_of_coreMass_le`, `zeroRateDistortionThreshold_le_coreMass`), and
   exact core factorization across all `D ≥ 0` (`semanticRateDistortion_factorization`).
5. **Intended-domain witness (`RevAtom (Fin 2)`)**: non-vacuity witness on `RevAtom (Fin 2)` under
   `hornClosure (preventBlockingRules (Fin 2))` exhibiting `0 < coreMass < 1`, core vs remainder
   separation, and concrete invocations of `semanticRateDistortion_zero`,
   `semanticRateDistortion_zero_of_disjoint`, and `semanticRateDistortion_factorization`.

## Main declarations

- `Papers.arxiv_2606_16592.zeroDistSet`, `Papers.arxiv_2606_16592.semanticRateDistortion`,
  `Papers.arxiv_2606_16592.zeroRateDistortionThreshold`
- `Papers.arxiv_2606_16592.activeCore_erateDistortion_eq_zero`,
  `Papers.arxiv_2606_16592.activeCore_erateDistortion_eq_mul`,
  `Papers.arxiv_2606_16592.zeroDistHypergraph`,
  `Papers.arxiv_2606_16592.erateDistortion_zero_eq_hypergraphEntropy`
- `Papers.arxiv_2606_16592.coreSubset`, `Papers.arxiv_2606_16592.coreSubsetEquiv`,
  `Papers.arxiv_2606_16592.coreMass`, `Papers.arxiv_2606_16592.coreDist`,
  `Papers.arxiv_2606_16592.semanticConfusabilityHypergraph`,
  `Papers.arxiv_2606_16592.witnessHyperedge`,
  `Papers.arxiv_2606_16592.semanticCoreRateDistortion`
- `Papers.arxiv_2606_16592.semanticRateDistortion_zero`,
  `Papers.arxiv_2606_16592.semanticRateDistortion_zero_of_disjoint`,
  `Papers.arxiv_2606_16592.semanticRateDistortion_factorization`,
  `Papers.arxiv_2606_16592.semanticRateDistortion_eq_zero_of_coreMass_le`,
  `Papers.arxiv_2606_16592.zeroRateDistortionThreshold_le_coreMass`,
  `Papers.arxiv_2606_16592.semanticRateDistortion_eq_zero_of_threshold_le`
- `Papers.arxiv_2606_16592.witnessLogFin2`, `Papers.arxiv_2606_16592.witnessSourcePMF`,
  `Papers.arxiv_2606_16592.semantic_rd_witness_fin2`

## Source correspondence

Corresponds to `main.tex`, Section `\label{sec:zero}`
(`arXiv:2606.16592v2`):

- `\label{def:zero-set}`: `zeroDistSet`
- `\label{def:core-dist}`: `coreSubset`, `coreSubsetEquiv`, `coreMass`, `coreDist`
- `\label{def:gamma0}`: `semanticConfusabilityHypergraph`, `witnessHyperedge`,
  `mem_indepFinsets_semanticConfusabilityHypergraph_iff`
- `\label{def:rsem}`: `semanticRateDistortion`
- `\label{thm:zero}`: `semanticRateDistortion_zero`
- `\label{cor:disjoint}`: `semanticRateDistortion_zero_of_disjoint`
- `\label{sec:sem-general}` (`D₀` and core-mass bounds): `expectedDist_semanticDist_le_coreMass`,
  `semanticRateDistortion_eq_zero_of_coreMass_le`, `zeroRateDistortionThreshold`,
  `zeroRateDistortionThreshold_le_coreMass`, `semanticRateDistortion_eq_zero_of_threshold_le`
- `\label{thm:factorization}`: `semanticCoreRateDistortion`, `semanticRateDistortion_factorization`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Hypergraph

namespace Papers.arxiv_2606_16592

/-! ### 1. Zero-Distortion Sets, Semantic Rate--Distortion, and Threshold -/

section ZeroDistAndRD

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- Zero-distortion reconstruction set
`R₀(s) := {s' ∈ hatS : 1 - semanticFidelity cn S₀ (editReplace S₀ s.1 s') = 0}`. -/
def zeroDistSet (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) (s : ↥S₀) : Finset 𝕊 := by
  classical exact hatS.filter fun s' ↦ 1 - semanticFidelity cn S₀ (editReplace S₀ s.1 s') = 0

/-- Definitional unfolding of `zeroDistSet`. -/
theorem zeroDistSet_def (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) (s : ↥S₀)
    [DecidablePred fun s' : 𝕊 ↦ 1 - semanticFidelity cn S₀ (editReplace S₀ s.1 s') = 0] :
    zeroDistSet cn S₀ hatS s =
      hatS.filter fun s' ↦ 1 - semanticFidelity cn S₀ (editReplace S₀ s.1 s') = 0 := by
  classical ext s'; simp [zeroDistSet]

/-- Membership characterization for `zeroDistSet`. -/
@[simp, grind =]
theorem mem_zeroDistSet_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : 𝕊} :
    s' ∈ zeroDistSet cn S₀ hatS s ↔
      s' ∈ hatS ∧ 1 - semanticFidelity cn S₀ (editReplace S₀ s.1 s') = 0 := by
  classical simp [zeroDistSet]

/-- `zeroDistSet cn S₀ hatS s` is a subset of `hatS`. -/
theorem zeroDistSet_subset (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) (s : ↥S₀) :
    zeroDistSet cn S₀ hatS s ⊆ hatS := fun _ hs' ↦ (mem_zeroDistSet_iff.mp hs').1

/-- For `s' : ↥hatS`, `s'.1 ∈ zeroDistSet cn S₀ hatS s` iff `semanticDist cn S₀ s s' = 0`. -/
theorem coe_mem_zeroDistSet_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    {s : ↥S₀} {s' : ↥hatS} :
    s'.1 ∈ zeroDistSet cn S₀ hatS s ↔ semanticDist cn S₀ s s' = 0 := by
  rw [mem_zeroDistSet_iff, semanticDist_def]; exact and_iff_right s'.2

/-- Semantic rate--distortion function `R_sem(D)` for source `P₀ : PMF ↥S₀` under single-symbol
closure distortion `semanticDist cn S₀`. -/
def semanticRateDistortion {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (hatS : Finset 𝕊) (D : ℝ) : ℝ≥0∞ :=
  InformationTheory.erateDistortion P₀ (semanticDist cn S₀ (hatS := hatS)) D

/-- Definitional unfolding of `semanticRateDistortion`. -/
theorem semanticRateDistortion_def {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (D : ℝ) :
    semanticRateDistortion P₀ cn hatS D =
      InformationTheory.erateDistortion P₀ (semanticDist cn S₀ (hatS := hatS)) D := rfl

/-- `semanticRateDistortion P₀ cn hatS` is antitone in the distortion threshold `D`. -/
theorem semanticRateDistortion_antitone {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) :
    Antitone (semanticRateDistortion P₀ cn hatS) :=
  InformationTheory.erateDistortion_antitone P₀ (semanticDist cn S₀ (hatS := hatS))

/-- Zero-rate distortion threshold `D₀ := min_{s' ∈ hatS} E[d_Cn(S, s')]`. -/
def zeroRateDistortionThreshold {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hNe : hatS.Nonempty) : ℝ :=
  (Finset.univ : Finset ↥hatS).inf' (let ⟨s₀, hs₀⟩ := hNe; ⟨⟨s₀, hs₀⟩, Finset.mem_univ _⟩)
    fun s' ↦ InformationTheory.expectedDistortion P₀ (fun _ ↦ PMF.pure s')
      (semanticDist cn S₀ (hatS := hatS))

/-- Definitional unfolding of `zeroRateDistortionThreshold`. -/
theorem zeroRateDistortionThreshold_def {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hNe : hatS.Nonempty) :
    zeroRateDistortionThreshold P₀ cn hatS hNe =
      (Finset.univ : Finset ↥hatS).inf' (let ⟨s₀, hs₀⟩ := hNe; ⟨⟨s₀, hs₀⟩, Finset.mem_univ _⟩)
        fun s' ↦ InformationTheory.expectedDistortion P₀ (fun _ ↦ PMF.pure s')
          (semanticDist cn S₀ (hatS := hatS)) := rfl

/-- `zeroRateDistortionThreshold` is nonnegative. -/
theorem zeroRateDistortionThreshold_nonneg {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hNe : hatS.Nonempty) :
    0 ≤ zeroRateDistortionThreshold P₀ cn hatS hNe := by
  rw [zeroRateDistortionThreshold_def, Finset.le_inf'_iff]
  intro s' _
  exact InformationTheory.expectedDistortion_nonneg P₀ _
    (fun s t ↦ semanticDist_nonneg cn S₀ s t)

/-- `zeroRateDistortionThreshold` lower-bounds the expected distortion of every constant
deterministic channel. -/
theorem zeroRateDistortionThreshold_le_expectedDist_pure {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hNe : hatS.Nonempty) (s' : ↥hatS) :
    zeroRateDistortionThreshold P₀ cn hatS hNe ≤
      InformationTheory.expectedDistortion P₀ (fun _ ↦ PMF.pure s')
        (semanticDist cn S₀ (hatS := hatS)) :=
  Finset.inf'_le _ (Finset.mem_univ s')

/-- Some constant deterministic symbol `s' : ↥hatS` attains `zeroRateDistortionThreshold`. -/
theorem exists_pure_eq_zeroRateDistortionThreshold {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hNe : hatS.Nonempty) :
    ∃ s' : ↥hatS,
      InformationTheory.expectedDistortion P₀ (fun _ ↦ PMF.pure s')
        (semanticDist cn S₀ (hatS := hatS)) =
        zeroRateDistortionThreshold P₀ cn hatS hNe := by
  rw [zeroRateDistortionThreshold_def]
  have hUniv : (Finset.univ : Finset ↥hatS).Nonempty :=
    let ⟨s₀, hs₀⟩ := hNe; ⟨⟨s₀, hs₀⟩, Finset.mem_univ _⟩
  exact Exists.elim
    (Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset ↥hatS)) hUniv
      fun s' : ↥hatS ↦
        InformationTheory.expectedDistortion P₀ (fun _ ↦ PMF.pure s')
          (semanticDist cn S₀ (hatS := hatS)))
    fun s' ⟨_, hs'⟩ ↦ ⟨s', hs'.symm⟩

/-- For any distortion budget `D ≥ D₀`, the semantic rate--distortion function vanishes. -/
theorem semanticRateDistortion_eq_zero_of_threshold_le {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hNe : hatS.Nonempty) {D : ℝ}
    (hD : zeroRateDistortionThreshold P₀ cn hatS hNe ≤ D) :
    semanticRateDistortion P₀ cn hatS D = 0 := by
  obtain ⟨s', hs'⟩ := exists_pure_eq_zeroRateDistortionThreshold P₀ cn hatS hNe
  rw [semanticRateDistortion_def]
  exact InformationTheory.erateDistortion_eq_zero_of_const_le ⟨s', hs'.le.trans hD⟩

end ZeroDistAndRD

/-! ### 2. Active-Core Rate--Distortion Factorization and Zero-Distortion Hypergraph Bridge -/

section ActiveCoreAndZeroDistBridge

private lemma exists_preimage_map_ne_zero {α β : Type*} {p : PMF α} {f : α → β} {b : β}
    (hb : p.map f b ≠ 0) : ∃ a : α, p a ≠ 0 ∧ f a = b := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff f p b).mp (((p.map f).mem_support_iff b).mpr hb)
  exact ⟨a, (p.mem_support_iff a).mp ha, rfl⟩

private lemma expectedDistortion_const_pure {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (y₀ : Y) (d : X → Y → ℝ) :
    InformationTheory.expectedDistortion p (fun _ ↦ PMF.pure y₀) d =
      ∑ x : X, (p x).toReal * d x y₀ := by
  classical
  rw [InformationTheory.expectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y₀]
  · simp
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · exact fun h ↦ False.elim (h (Finset.mem_univ y₀))

private lemma sum_toReal_condFinset_pos {X : Type*} (p : PMF X) (C : Finset X)
    (hC : ∑ x ∈ C, p x ≠ 0) : 0 < ∑ x ∈ C, (p x).toReal := by
  have hle : ∑ x ∈ C, p x ≤ 1 :=
    (CompleteLattice.summable.sum_le_tsum C fun _ _ ↦ zero_le).trans_eq p.tsum_coe
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x]
  exact ENNReal.toReal_pos hC (ne_top_of_le_ne_top ENNReal.one_ne_top hle)

/-- **Active-core rate--distortion factorization (zero core-mass case)**: if `0 ≤ D`,
`d x y = 0` for all `x ∉ C`, and `∑ x ∈ C, p x = 0`, then `erateDistortion p d D = 0`. -/
theorem activeCore_erateDistortion_eq_zero {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty Y] (p : PMF X) (C : Finset X) (d : X → Y → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hd_out : ∀ x ∉ C, ∀ y, d x y = 0) (hC0 : ∑ x ∈ C, p x = 0) :
    InformationTheory.erateDistortion p d D = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine InformationTheory.erateDistortion_eq_zero_of_const_le ⟨y₀, ?_⟩
  rw [expectedDistortion_const_pure]
  have hzero : ∑ x : X, (p x).toReal * d x y₀ = 0 := Finset.sum_eq_zero fun x _ ↦ by
    by_cases hxC : x ∈ C
    · simp [(Finset.sum_eq_zero_iff.mp hC0) x hxC]
    · simp [hd_out x hxC y₀]
  exact hzero.le.trans hD

/-- **Active-core rate--distortion factorization (positive core-mass case)**:
if `d x y ≤ M`, `d x y = 0` for all `x ∉ C`, and `hC : ∑ x ∈ C, p x ≠ 0`, then
`erateDistortion p d D` factors as `p(C) * erateDistortion p_C d|_C (min (D / p(C)) M)`. -/
theorem activeCore_erateDistortion_eq_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (C : Finset X) (d : X → Y → ℝ) (D M : ℝ) (hd_le : ∀ x y, d x y ≤ M)
    (hd_out : ∀ x ∉ C, ∀ y, d x y = 0) (hC : ∑ x ∈ C, p x ≠ 0) :
    InformationTheory.erateDistortion p d D =
      ENNReal.ofReal (∑ x ∈ C, (p x).toReal) *
        InformationTheory.erateDistortion (InformationTheory.condFinsetPMF p C hC)
          (fun a y ↦ d a.1 y) (min (D / ∑ x ∈ C, (p x).toReal) M) := by
  classical
  let pC := InformationTheory.condFinsetPMF p C hC
  let dC : ↥C → Y → ℝ := fun a y ↦ d a.1 y
  let mC : ℝ := ∑ x ∈ C, (p x).toReal
  have hmC_pos : 0 < mC := sum_toReal_condFinset_pos p C hC
  have hdist_eq (W : InformationTheory.DiscreteChannel X Y) :
      InformationTheory.expectedDistortion p W d =
        mC * InformationTheory.expectedDistortion pC (fun a ↦ W a.1) dC := by
    rw [InformationTheory.expectedDistortion_def, InformationTheory.expectedDistortion_def,
      ← Finset.sum_sdiff (Finset.subset_univ C)]
    have hout : ∑ x ∈ Finset.univ \ C, ∑ y : Y, (p x).toReal * (W x y).toReal * d x y = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ by
        simp [hd_out x (Finset.mem_sdiff.mp hx).2 y]
    rw [hout, zero_add, Finset.mul_sum, ← Finset.sum_coe_sort C
      (fun x ↦ ∑ y : Y, (p x).toReal * (W x y).toReal * d x y)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [InformationTheory.toReal_condFinsetPMF_apply]
    change (p a.1).toReal * (W a.1 y).toReal * d a.1 y =
      mC * ((p a.1).toReal / mC * (W a.1 y).toReal * d a.1 y)
    field_simp [hmC_pos.ne']
  have hfeasC_iff (W_C : InformationTheory.DiscreteChannel ↥C Y) :
      InformationTheory.expectedDistortion pC W_C dC ≤ min (D / mC) M ↔
        InformationTheory.expectedDistortion pC W_C dC ≤ D / mC :=
    ⟨fun h ↦ h.trans (min_le_left _ _),
      fun h ↦ le_min h (InformationTheory.expectedDistortion_le_const pC W_C fun a y ↦ hd_le a.1 y)⟩
  have hfeas_ext (W_C : InformationTheory.DiscreteChannel ↥C Y)
      (hWC : W_C ∈ InformationTheory.rdFeasibleChannels pC dC (min (D / mC) M)) :
      (fun x ↦ if hx : x ∈ C then W_C ⟨x, hx⟩ else InformationTheory.channelOutputPMF pC W_C) ∈
        InformationTheory.rdFeasibleChannels p d D := by
    rw [InformationTheory.mem_rdFeasibleChannels_iff, hdist_eq]
    have hres : (fun a : ↥C ↦ if hx : a.1 ∈ C then W_C ⟨a.1, hx⟩
      else InformationTheory.channelOutputPMF pC W_C) = W_C := funext fun a ↦ by simp [a.2]
    rw [hres, mul_comm]; exact (le_div_iff₀ hmC_pos).mp ((hfeasC_iff W_C).mp hWC)
  have hfeas_iff : (InformationTheory.rdFeasibleChannels p d D).Nonempty ↔
      (InformationTheory.rdFeasibleChannels pC dC (min (D / mC) M)).Nonempty :=
    ⟨fun ⟨W, hW⟩ ↦ ⟨fun a ↦ W a.1, (hfeasC_iff _).mpr
        ((le_div_iff₀ hmC_pos).mpr (by rw [mul_comm, ← hdist_eq]; exact hW))⟩,
      fun ⟨W_C, hWC⟩ ↦ ⟨_, hfeas_ext W_C hWC⟩⟩
  by_cases hfeas : (InformationTheory.rdFeasibleChannels p d D).Nonempty
  · obtain ⟨W, hW_d, hW_r⟩ := InformationTheory.erateDistortion_attained hfeas
    obtain ⟨W_C, hWC_d, hWC_r⟩ := InformationTheory.erateDistortion_attained (hfeas_iff.mp hfeas)
    have hupper : InformationTheory.erateDistortion p d D ≤
        ENNReal.ofReal mC * InformationTheory.erateDistortion pC dC (min (D / mC) M) := by
      have hmi := InformationTheory.channelMutualInfo_extend_core_eq p C hC W_C id
        Function.injective_id
      simp only [PMF.map_id] at hmi
      rw [← hWC_r, ← ENNReal.ofReal_mul hmC_pos.le, ← hmi]
      exact InformationTheory.erateDistortion_le_of_mem_rdFeasibleChannels (hfeas_ext W_C hWC_d)
    have hlower : ENNReal.ofReal mC * InformationTheory.erateDistortion pC dC (min (D / mC) M) ≤
        InformationTheory.erateDistortion p d D := by
      have hW_res_d : (fun a ↦ W a.1) ∈
          InformationTheory.rdFeasibleChannels pC dC (min (D / mC) M) := by
        rw [InformationTheory.mem_rdFeasibleChannels_iff, hfeasC_iff, le_div_iff₀ hmC_pos, mul_comm]
        exact (hdist_eq W) ▸ hW_d
      calc ENNReal.ofReal mC * InformationTheory.erateDistortion pC dC (min (D / mC) M)
          ≤ ENNReal.ofReal mC * ENNReal.ofReal
              (InformationTheory.channelMutualInfo pC (fun a ↦ W a.1)) :=
            mul_le_mul_of_nonneg_left
              (InformationTheory.erateDistortion_le_of_mem_rdFeasibleChannels hW_res_d) zero_le
        _ = ENNReal.ofReal (mC * InformationTheory.channelMutualInfo pC (fun a ↦ W a.1)) :=
            (ENNReal.ofReal_mul hmC_pos.le).symm
        _ ≤ ENNReal.ofReal (InformationTheory.channelMutualInfo p W) :=
            ENNReal.ofReal_le_ofReal
              (InformationTheory.condFinsetPMF_mul_channelMutualInfo_le_id p C hC W)
        _ = InformationTheory.erateDistortion p d D := hW_r
    exact le_antisymm hupper hlower
  · have hemp : ∀ W, D < InformationTheory.expectedDistortion p W d :=
      fun W ↦ not_le.mp fun hle ↦ hfeas ⟨W, hle⟩
    have hempC : ∀ W_C, min (D / mC) M < InformationTheory.expectedDistortion pC W_C dC :=
      fun W_C ↦ not_le.mp fun hle ↦ hfeas (hfeas_iff.mpr ⟨W_C, hle⟩)
    rw [(InformationTheory.erateDistortion_eq_top_iff p d D).mpr hemp,
      (InformationTheory.erateDistortion_eq_top_iff pC dC (min (D / mC) M)).mpr hempC,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hmC_pos).ne']

/-- Zero-distortion ambiguity hypergraph `zeroDistHypergraph d` associated to a distortion
function `d : X → Y → ℝ`, whose hyperedges are subsets `e ⊆ X` admitting no common zero-distortion
reconstruction `y ∈ Y`. -/
def zeroDistHypergraph {X Y : Type*} (d : X → Y → ℝ) : Hypergraph X where
  vertexSet := Set.univ
  edgeSet := {e : Set X | ¬ ∃ y : Y, ∀ x ∈ e, d x y = 0}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Vertex set of `zeroDistHypergraph d`. -/
@[simp] theorem zeroDistHypergraph_vertexSet {X Y : Type*} (d : X → Y → ℝ) :
    V(zeroDistHypergraph d) = Set.univ := rfl

/-- Edge set of `zeroDistHypergraph d`. -/
theorem zeroDistHypergraph_edgeSet {X Y : Type*} (d : X → Y → ℝ) :
    E(zeroDistHypergraph d) = {e : Set X | ¬ ∃ y : Y, ∀ x ∈ e, d x y = 0} := rfl

/-- Edge membership characterization for `zeroDistHypergraph d`. -/
@[simp, grind =] theorem mem_zeroDistHypergraph_edgeSet_iff {X Y : Type*} {d : X → Y → ℝ}
    {e : Set X} : e ∈ E(zeroDistHypergraph d) ↔ ¬ ∃ y : Y, ∀ x ∈ e, d x y = 0 := Iff.rfl

/-- Independent sets of `zeroDistHypergraph d` are precisely nonempty subsets `S` having a common
zero-distortion reconstruction symbol `y ∈ Y`. -/
@[grind =] theorem mem_indepFinsets_zeroDistHypergraph_iff {X Y : Type*} [Fintype X]
    {d : X → Y → ℝ} {S : Finset X} :
    S ∈ InformationTheory.indepFinsets (zeroDistHypergraph d) ↔
      S.Nonempty ∧ ∃ y : Y, ∀ x ∈ S, d x y = 0 := by
  rw [InformationTheory.mem_indepFinsets_iff]
  exact ⟨fun ⟨hS, hno⟩ ↦ ⟨hS, by by_contra hnone; exact hno (S : Set X) hnone Set.Subset.rfl⟩,
    fun ⟨hS, y, hy⟩ ↦ ⟨hS, fun e he hes ↦ he ⟨y, fun x hx ↦ hy x (hes hx)⟩⟩⟩

/-- **Zero-distortion rate--distortion equals hypergraph entropy of `zeroDistHypergraph d`**:
for any nonnegative `d`, `erateDistortion p d 0 = hypergraphEntropy (zeroDistHypergraph d) p`. -/
theorem erateDistortion_zero_eq_hypergraphEntropy {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (hd : ∀ x y, 0 ≤ d x y) :
    InformationTheory.erateDistortion p d 0 =
      InformationTheory.hypergraphEntropy (zeroDistHypergraph d) p := by
  classical
  refine le_antisymm ?_ ?_
  · refine InformationTheory.le_hypergraphEntropy fun W_H hWH ↦ ?_
    let g : ↥(InformationTheory.indepFinsets (zeroDistHypergraph d)) → Y := fun S ↦
      (mem_indepFinsets_zeroDistHypergraph_iff.mp S.2).2.choose
    have hW_d : (fun x ↦ (W_H x).map g) ∈ InformationTheory.rdFeasibleChannels p d 0 := by
      rw [InformationTheory.mem_rdFeasibleChannels_iff, InformationTheory.expectedDistortion_def]
      refine le_of_eq (Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_)
      by_cases hpx : p x = 0; · simp [hpx]
      by_cases hwy : (W_H x).map g y = 0; · simp [hwy]
      obtain ⟨S, hS_ne, rfl⟩ := exists_preimage_map_ne_zero hwy
      have hd0 : d x (g S) = 0 :=
        (mem_indepFinsets_zeroDistHypergraph_iff.mp S.2).2.choose_spec x (hWH x S hpx hS_ne)
      simp [hd0]
    exact (InformationTheory.erateDistortion_le_of_mem_rdFeasibleChannels hW_d).trans
      (ENNReal.ofReal_le_ofReal (InformationTheory.channelMutualInfo_map_le p W_H g))
  · refine InformationTheory.le_erateDistortion fun W hW ↦ ?_
    have hterm0 : ∀ x y, p x ≠ 0 → W x y ≠ 0 → d x y = 0 := by
      have hnn (x : X) (y : Y) : 0 ≤ (p x).toReal * (W x y).toReal * d x y :=
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd x y)
      have heq0 : InformationTheory.expectedDistortion p W d = 0 :=
        le_antisymm hW (InformationTheory.expectedDistortion_nonneg p W hd)
      rw [InformationTheory.expectedDistortion_def,
        Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y] at heq0
      intro x y hpx hwy
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hnn x y').mp
        (heq0 x (Finset.mem_univ x)) y (Finset.mem_univ y)
      exact (mul_eq_zero.mp h0).resolve_left (mul_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
        (ENNReal.toReal_pos hwy ((W x).apply_ne_top y))).ne'
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty; obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
    have hS₀ : (Finset.univ.filter fun x ↦ d x y₀ = 0) ∈
        InformationTheory.indepFinsets (zeroDistHypergraph d) :=
      mem_indepFinsets_zeroDistHypergraph_iff.mpr ⟨⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀,
        hterm0 x₀ y₀ ((p.mem_support_iff x₀).mp hx₀) (((W x₀).mem_support_iff y₀).mp hy₀)⟩⟩,
        y₀, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
    let h : Y → ↥(InformationTheory.indepFinsets (zeroDistHypergraph d)) := fun y ↦
      if hne : (Finset.univ.filter fun x ↦ d x y = 0).Nonempty then
        ⟨Finset.univ.filter fun x ↦ d x y = 0, mem_indepFinsets_zeroDistHypergraph_iff.mpr
          ⟨hne, y, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩⟩
      else ⟨Finset.univ.filter fun x ↦ d x y₀ = 0, hS₀⟩
    have hW_faith : InformationTheory.IsHypergraphFaithful (zeroDistHypergraph d) p
        (fun x ↦ (W x).map h) := fun x T hpx hWT ↦ by
      obtain ⟨y, hy_ne, rfl⟩ := exists_preimage_map_ne_zero hWT
      have hd0 := hterm0 x y hpx hy_ne
      have hne : (Finset.univ.filter fun x' ↦ d x' y = 0).Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hd0⟩⟩
      dsimp only [h]; split_ifs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hd0⟩
    exact (InformationTheory.hypergraphEntropy_le_of_faithful hW_faith).trans
      (ENNReal.ofReal_le_ofReal (InformationTheory.channelMutualInfo_map_le p W h))

/-- When zero-distortion regions of distinct input symbols are disjoint and every symbol in
`supp(p)` admits a zero-distortion reconstruction, `hypergraphEntropy (zeroDistHypergraph d) p`
equals the full Shannon source entropy `ENNReal.ofReal (pmfEntropyBase 2 p)`. -/
theorem hypergraphEntropy_zeroDistHypergraph_eq_pmfEntropyBase_of_disjoint {X Y : Type*}
    [Fintype X] (p : PMF X) (d : X → Y → ℝ)
    (hdisj : ∀ x₁ x₂ y, x₁ ≠ x₂ → ¬(d x₁ y = 0 ∧ d x₂ y = 0))
    (hcov : ∀ x, p x ≠ 0 → ∃ y, d x y = 0) :
    InformationTheory.hypergraphEntropy (zeroDistHypergraph d) p =
      ENNReal.ofReal (InformationTheory.pmfEntropyBase 2 p) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty; obtain ⟨y₀, _⟩ := hcov x₀ ((p.mem_support_iff x₀).mp hx₀)
  refine le_antisymm (InformationTheory.hypergraphEntropy_le_pmfEntropyBase_two _ p
    (fun h ↦ h ⟨y₀, fun _ ↦ False.elim⟩) fun x hpx h ↦ by
      obtain ⟨y, hy⟩ := hcov x hpx
      exact h ⟨y, fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hy⟩) ?_
  rw [← InformationTheory.hypergraphEntropy_completePairHypergraph p]
  refine InformationTheory.hypergraphEntropy_mono ?_ p
  rintro _ ⟨x₁, x₂, hne, rfl⟩ ⟨y, hy⟩
  exact hdisj x₁ x₂ y hne ⟨hy x₁ (Set.mem_insert _ _), hy x₂ (Set.mem_insert_of_mem _ rfl)⟩

/-- Expected distortion transforms covariantly under pushing a source PMF forward along an
equivalence `e : X ≃ X'`. -/
theorem expectedDist_map_equiv {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    (e : X ≃ X') (p : PMF X) (d' : X' → Y → ℝ) (W' : InformationTheory.DiscreteChannel X' Y) :
    InformationTheory.expectedDistortion (p.map e) W' d' =
      InformationTheory.expectedDistortion p (W' ∘ e) (fun x y ↦ d' (e x) y) := by
  classical
  rw [InformationTheory.expectedDistortion_def, InformationTheory.expectedDistortion_def]
  symm
  refine Fintype.sum_equiv e
    (fun x ↦ ∑ y : Y, (p x).toReal * (W' (e x) y).toReal * d' (e x) y)
    (fun x' ↦ ∑ y : Y, ((p.map e) x').toReal * (W' x' y).toReal * d' x' y) fun x ↦ ?_
  have hmap : (p.map e) (e x) = p x := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x]
    · simp
    · intro x₁ _ hne; simp [hne.symm]
    · exact fun h ↦ False.elim (h (Finset.mem_univ x))
  rw [hmap]

/-- Extended rate--distortion is invariant under relabeling the source alphabet along `e : X ≃ X'`.
-/
theorem rateDistortion_map_equiv {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    (e : X ≃ X') (p : PMF X) (d' : X' → Y → ℝ) (D : ℝ) :
    InformationTheory.erateDistortion (p.map e) d' D =
      InformationTheory.erateDistortion p (fun x y ↦ d' (e x) y) D := by
  refine le_antisymm ?_ ?_
  · refine InformationTheory.le_erateDistortion fun W hW ↦ ?_
    have hcomp : (W ∘ e.symm) ∘ e = W := by ext x y; simp
    have hdist : W ∘ e.symm ∈ InformationTheory.rdFeasibleChannels (p.map e) d' D := by
      rw [InformationTheory.mem_rdFeasibleChannels_iff, expectedDist_map_equiv, hcomp]; exact hW
    have hmi : InformationTheory.channelMutualInfo (p.map e) (W ∘ e.symm) =
        InformationTheory.channelMutualInfo p W := by
      rw [← InformationTheory.channelMutualInfo_comp_left p (W ∘ e.symm) e, hcomp]
    exact (InformationTheory.erateDistortion_le_of_mem_rdFeasibleChannels hdist).trans_eq
      (congrArg ENNReal.ofReal hmi)
  · refine InformationTheory.le_erateDistortion fun W' hW' ↦ ?_
    have hdist : W' ∘ e ∈ InformationTheory.rdFeasibleChannels p (fun x y ↦ d' (e x) y) D := by
      rw [InformationTheory.mem_rdFeasibleChannels_iff, ← expectedDist_map_equiv]; exact hW'
    have hmi : InformationTheory.channelMutualInfo p (W' ∘ e) =
        InformationTheory.channelMutualInfo (p.map e) W' :=
      InformationTheory.channelMutualInfo_comp_left p W' e
    exact (InformationTheory.erateDistortion_le_of_mem_rdFeasibleChannels hdist).trans_eq
      (congrArg ENNReal.ofReal hmi)

end ActiveCoreAndZeroDistBridge

/-! ### 3. Zero-Distortion Confusability Hypergraph, Entropy Law, and Factorization -/

section HypergraphAndFactorization

variable {𝕊 : Type*} [LinearOrder 𝕊]

/-- Sub-finset of `↥S₀` corresponding to `semanticCore cn S₀`. -/
def coreSubset (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) : Finset ↥S₀ :=
  (semanticCore cn S₀).subtype (· ∈ S₀)

/-- Definitional unfolding of `coreSubset`. -/
theorem coreSubset_def (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) :
    coreSubset cn S₀ = (semanticCore cn S₀).subtype (· ∈ S₀) := rfl

/-- Membership characterization for `coreSubset`. -/
@[simp, grind =]
theorem mem_coreSubset_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ : Finset 𝕊} {a : ↥S₀} :
    a ∈ coreSubset cn S₀ ↔ a.1 ∈ semanticCore cn S₀ := Finset.mem_subtype

/-- An element `s : ↥S₀` lies outside `coreSubset cn S₀` iff `s.1 ∈ semanticRemainder cn S₀`. -/
theorem notMem_coreSubset_iff_mem_remainder {cn : ClosureOperator (Finset 𝕊)} {S₀ : Finset 𝕊}
    {s : ↥S₀} : s ∉ coreSubset cn S₀ ↔ s.1 ∈ semanticRemainder cn S₀ := by
  rw [mem_coreSubset_iff, mem_semanticRemainder_iff]; exact (and_iff_right s.2).symm

/-- Canonical equivalence between `↥(coreSubset cn S₀)` and `↥(semanticCore cn S₀)`. -/
def coreSubsetEquiv (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊) :
    ↥(coreSubset cn S₀) ≃ ↥(semanticCore cn S₀) where
  toFun a := ⟨a.1.1, mem_coreSubset_iff.mp a.2⟩
  invFun b := ⟨⟨b.1, semanticCore_subset cn S₀ b.2⟩, mem_coreSubset_iff.mpr b.2⟩
  left_inv a := by cases a; rfl
  right_inv b := by cases b; rfl

/-- Underlying atom of `coreSubsetEquiv cn S₀ a`. -/
@[simp]
theorem coreSubsetEquiv_apply_coe (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊)
    (a : ↥(coreSubset cn S₀)) : (coreSubsetEquiv cn S₀ a).1 = a.1.1 := rfl

/-- Underlying `↥S₀` element of `(coreSubsetEquiv cn S₀).symm b`. -/
@[simp]
theorem coreSubsetEquiv_symm_apply_coe (cn : ClosureOperator (Finset 𝕊)) (S₀ : Finset 𝕊)
    (b : ↥(semanticCore cn S₀)) :
    ((coreSubsetEquiv cn S₀).symm b).1 = ⟨b.1, semanticCore_subset cn S₀ b.2⟩ := rfl

/-- Core probability mass `P_A := P₀(A)`. -/
def coreMass {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) : ℝ≥0∞ :=
  ∑ a ∈ coreSubset cn S₀, P₀ a

/-- Definitional unfolding of `coreMass`. -/
theorem coreMass_def {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) :
    coreMass P₀ cn = ∑ a ∈ coreSubset cn S₀, P₀ a := rfl

/-- `coreMass P₀ cn ≤ 1`. -/
theorem coreMass_le_one {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) :
    coreMass P₀ cn ≤ 1 :=
  (CompleteLattice.summable.sum_le_tsum (coreSubset cn S₀) fun _ _ ↦ zero_le).trans_eq P₀.tsum_coe

/-- `coreMass P₀ cn ≠ ⊤`. -/
theorem coreMass_ne_top {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) :
    coreMass P₀ cn ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (coreMass_le_one P₀ cn)

/-- Real-valued core probability mass `(coreMass P₀ cn).toReal`. -/
theorem toReal_coreMass {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) :
    (coreMass P₀ cn).toReal = ∑ a ∈ coreSubset cn S₀, (P₀ a).toReal := by
  rw [coreMass_def, ENNReal.toReal_sum fun a _ ↦ P₀.apply_ne_top a]

/-- Conditional core distribution `π_A(·) := P₀(· | A)` on `↥(semanticCore cn S₀)` when
`coreMass P₀ cn ≠ 0`. -/
def coreDist {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (hPA : coreMass P₀ cn ≠ 0) : PMF ↥(semanticCore cn S₀) :=
  (InformationTheory.condFinsetPMF P₀ (coreSubset cn S₀) hPA).map (coreSubsetEquiv cn S₀)

/-- Definitional unfolding of `coreDist`. -/
theorem coreDist_def {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (hPA : coreMass P₀ cn ≠ 0) :
    coreDist P₀ cn hPA =
      (InformationTheory.condFinsetPMF P₀ (coreSubset cn S₀) hPA).map (coreSubsetEquiv cn S₀) := rfl

/-- Pointwise evaluation of `coreDist P₀ cn hPA a`. -/
@[simp, grind =]
theorem coreDist_apply {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (hPA : coreMass P₀ cn ≠ 0) (a : ↥(semanticCore cn S₀)) :
    coreDist P₀ cn hPA a = P₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ / coreMass P₀ cn := by
  have hPA' : ∑ x ∈ coreSubset cn S₀, P₀ x ≠ 0 := hPA
  change (InformationTheory.condFinsetPMF P₀ (coreSubset cn S₀) hPA').map
    (coreSubsetEquiv cn S₀) a = P₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ / coreMass P₀ cn
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ((coreSubsetEquiv cn S₀).symm a)]
  · rw [Equiv.apply_symm_apply]; simp [InformationTheory.condFinsetPMF_apply]; rfl
  · intro x _ hx
    have hne : a ≠ coreSubsetEquiv cn S₀ x := fun h ↦
      hx ((coreSubsetEquiv cn S₀).symm_apply_eq.mpr h).symm
    simp [hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Real-valued pointwise evaluation of `coreDist P₀ cn hPA a`. -/
theorem toReal_coreDist_apply {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊))
    (hPA : coreMass P₀ cn ≠ 0) (a : ↥(semanticCore cn S₀)) :
    (coreDist P₀ cn hPA a).toReal =
      (P₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩).toReal / (coreMass P₀ cn).toReal := by
  rw [coreDist_apply, ENNReal.toReal_div]

/-- Zero-distortion confusability hypergraph `Γ₀` on vertex set `↥(semanticCore cn S₀)`. -/
def semanticConfusabilityHypergraph (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) :
    Hypergraph ↥(semanticCore cn S₀) :=
  zeroDistHypergraph fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
    semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s'

/-- Definitional unfolding of `semanticConfusabilityHypergraph`. -/
theorem semanticConfusabilityHypergraph_def (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) :
    semanticConfusabilityHypergraph cn S₀ hatS =
      zeroDistHypergraph fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
        semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' := rfl

/-- Witness hyperedge `W_{s'} := {a ∈ A : s' ∈ R₀(a)}` induced by a reconstruction symbol `s'`. -/
def witnessHyperedge (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) (s' : ↥hatS) :
    Finset ↥(semanticCore cn S₀) := by
  classical
  exact Finset.univ.filter fun a : ↥(semanticCore cn S₀) ↦
    semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0

/-- Definitional unfolding of `witnessHyperedge`. -/
theorem witnessHyperedge_def (cn : ClosureOperator (Finset 𝕊)) (S₀ hatS : Finset 𝕊) (s' : ↥hatS)
    [DecidablePred fun a : ↥(semanticCore cn S₀) ↦
      semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0] :
    witnessHyperedge cn S₀ hatS s' =
      Finset.univ.filter fun a : ↥(semanticCore cn S₀) ↦
        semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0 := by
  classical ext a; simp [witnessHyperedge]

/-- Membership characterization for `witnessHyperedge`. -/
@[simp, grind =]
theorem mem_witnessHyperedge_iff {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    {s' : ↥hatS} {a : ↥(semanticCore cn S₀)} :
    a ∈ witnessHyperedge cn S₀ hatS s' ↔
      semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s' = 0 := by
  classical simp [witnessHyperedge]

/-- Membership in `witnessHyperedge cn S₀ hatS s'` is equivalent to `s'.1 ∈ R₀(a)`. -/
theorem mem_witnessHyperedge_iff_mem_zeroDistSet {cn : ClosureOperator (Finset 𝕊)}
    {S₀ hatS : Finset 𝕊} {s' : ↥hatS} {a : ↥(semanticCore cn S₀)} :
    a ∈ witnessHyperedge cn S₀ hatS s' ↔
      s'.1 ∈ zeroDistSet cn S₀ hatS ⟨a.1, semanticCore_subset cn S₀ a.2⟩ :=
  mem_witnessHyperedge_iff.trans coe_mem_zeroDistSet_iff.symm

/-- Every nonempty `witnessHyperedge cn S₀ hatS s'` is an independent set of
`semanticConfusabilityHypergraph cn S₀ hatS`. -/
theorem witnessHyperedge_mem_indepFinsets {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    {s' : ↥hatS} (hne : (witnessHyperedge cn S₀ hatS s').Nonempty) :
    witnessHyperedge cn S₀ hatS s' ∈
      InformationTheory.indepFinsets (semanticConfusabilityHypergraph cn S₀ hatS) := by
  rw [semanticConfusabilityHypergraph_def, mem_indepFinsets_zeroDistHypergraph_iff]
  exact ⟨hne, s', fun _ ha ↦ mem_witnessHyperedge_iff.mp ha⟩

/-- Independent subsets of `semanticConfusabilityHypergraph cn S₀ hatS` are precisely nonempty
subsets contained in some `witnessHyperedge cn S₀ hatS s'`. -/
theorem mem_indepFinsets_semanticConfusabilityHypergraph_iff {cn : ClosureOperator (Finset 𝕊)}
    {S₀ hatS : Finset 𝕊} {W : Finset ↥(semanticCore cn S₀)} :
    W ∈ InformationTheory.indepFinsets (semanticConfusabilityHypergraph cn S₀ hatS) ↔
      W.Nonempty ∧ ∃ s' : ↥hatS, W ⊆ witnessHyperedge cn S₀ hatS s' := by
  rw [semanticConfusabilityHypergraph_def, mem_indepFinsets_zeroDistHypergraph_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨s', hs'⟩ ↦ ⟨s', fun a ha ↦ mem_witnessHyperedge_iff.mpr (hs' a ha)⟩,
      fun ⟨s', hs'⟩ ↦ ⟨s', fun a ha ↦ mem_witnessHyperedge_iff.mp (hs' ha)⟩⟩

/-- Independent subsets of `semanticConfusabilityHypergraph cn S₀ hatS` are precisely nonempty
subsets `W` whose zero-distortion sets `R₀(a)` have nonempty common intersection. -/
theorem mem_indepFinsets_semanticConfusabilityHypergraph_iff_inter
    {cn : ClosureOperator (Finset 𝕊)} {S₀ hatS : Finset 𝕊}
    {W : Finset ↥(semanticCore cn S₀)} :
    W ∈ InformationTheory.indepFinsets (semanticConfusabilityHypergraph cn S₀ hatS) ↔
      W.Nonempty ∧
        ∃ s' ∈ hatS, ∀ a ∈ W,
          s' ∈ zeroDistSet cn S₀ hatS ⟨a.1, semanticCore_subset cn S₀ a.2⟩ := by
  rw [mem_indepFinsets_semanticConfusabilityHypergraph_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨s', hs'⟩ ↦ ⟨s'.1, s'.2, fun a ha ↦ mem_witnessHyperedge_iff_mem_zeroDistSet.mp (hs' ha)⟩,
      fun ⟨s', hs', hmem⟩ ↦
        ⟨⟨s', hs'⟩, fun a ha ↦ mem_witnessHyperedge_iff_mem_zeroDistSet.mpr (hmem a ha)⟩⟩

/-- `semanticConfusabilityHypergraph cn S₀ hatS` is downward closed on nonempty subsets. -/
theorem semanticConfusabilityHypergraph_indep_downward {cn : ClosureOperator (Finset 𝕊)}
    {S₀ hatS : Finset 𝕊} {W₁ W₂ : Finset ↥(semanticCore cn S₀)}
    (hW₂ : W₂ ∈ InformationTheory.indepFinsets (semanticConfusabilityHypergraph cn S₀ hatS))
    (hW₁ne : W₁.Nonempty) (hsub : W₁ ⊆ W₂) :
    W₁ ∈ InformationTheory.indepFinsets (semanticConfusabilityHypergraph cn S₀ hatS) := by
  obtain ⟨_, s', hs'⟩ := mem_indepFinsets_semanticConfusabilityHypergraph_iff.mp hW₂
  exact mem_indepFinsets_semanticConfusabilityHypergraph_iff.mpr ⟨hW₁ne, s', hsub.trans hs'⟩

/-- Finiteness characterization of `hypergraphEntropy (semanticConfusabilityHypergraph cn S₀ hatS)
(coreDist P₀ cn hPA)`: finite iff `hatS` is nonempty and every core atom in the support of
`coreDist P₀ cn hPA` has a nonempty zero-distortion set `R₀(a)`. -/
theorem hypergraphEntropy_semanticConfusabilityHypergraph_lt_top_iff {S₀ : Finset 𝕊}
    (P₀ : PMF ↥S₀) (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊)
    (hPA : coreMass P₀ cn ≠ 0) :
    InformationTheory.hypergraphEntropy (semanticConfusabilityHypergraph cn S₀ hatS)
        (coreDist P₀ cn hPA) < ⊤ ↔
      hatS.Nonempty ∧
        ∀ a : ↥(semanticCore cn S₀), coreDist P₀ cn hPA a ≠ 0 →
          (zeroDistSet cn S₀ hatS ⟨a.1, semanticCore_subset cn S₀ a.2⟩).Nonempty := by
  rw [InformationTheory.hypergraphEntropy_lt_top_iff, semanticConfusabilityHypergraph_def]
  simp only [mem_zeroDistHypergraph_edgeSet_iff, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.mem_singleton_iff, forall_eq, not_not]
  refine and_congr ?_ (forall₂_congr fun a _ ↦ ?_)
  · exact ⟨fun ⟨s', _⟩ ↦ ⟨s'.1, s'.2⟩, fun ⟨s', hs'⟩ ↦ ⟨⟨s', hs'⟩, trivial⟩⟩
  · constructor
    · rintro ⟨s', hs'⟩; exact ⟨s'.1, coe_mem_zeroDistSet_iff.mpr hs'⟩
    · rintro ⟨s', hs'⟩
      exact ⟨⟨s', (mem_zeroDistSet_iff.mp hs').1⟩, coe_mem_zeroDistSet_iff.mp hs'⟩

/-- Core sub-source rate--distortion function `R_A(δ)` for `coreDist P₀ cn hPA` under the same
reference log `S₀`. -/
def semanticCoreRateDistortion {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hPA : coreMass P₀ cn ≠ 0) (δ : ℝ) :
    ℝ≥0∞ :=
  InformationTheory.erateDistortion (coreDist P₀ cn hPA)
    (fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
      semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s')
    δ

/-- Definitional unfolding of `semanticCoreRateDistortion`. -/
theorem semanticCoreRateDistortion_def {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hPA : coreMass P₀ cn ≠ 0) (δ : ℝ) :
    semanticCoreRateDistortion P₀ cn hatS hPA δ =
      InformationTheory.erateDistortion (coreDist P₀ cn hPA)
        (fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
          semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s')
        δ := rfl

/-- **Zero-distortion hypergraph entropy law**: under `IsAdmissible cn S₀ hatS`,
`semanticRateDistortion P₀ cn hatS 0` equals `0` when `coreMass P₀ cn = 0`, and
`coreMass P₀ cn * hypergraphEntropy (semanticConfusabilityHypergraph cn S₀ hatS)
(coreDist P₀ cn hPA)` otherwise. -/
theorem semanticRateDistortion_zero {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS) :
    semanticRateDistortion P₀ cn hatS 0 =
      if hPA : coreMass P₀ cn = 0 then 0
      else coreMass P₀ cn *
        InformationTheory.hypergraphEntropy (semanticConfusabilityHypergraph cn S₀ hatS)
          (coreDist P₀ cn hPA) := by
  rw [semanticRateDistortion_def]
  split_ifs with hPA
  · obtain ⟨s₀, hs₀⟩ := hAdm.1
    have : Nonempty ↥hatS := ⟨⟨s₀, hs₀⟩⟩
    exact activeCore_erateDistortion_eq_zero P₀ (coreSubset cn S₀)
      (semanticDist cn S₀ (hatS := hatS)) 0 le_rfl
      (fun s hs ↦ semanticDist_redundant_eq_zero hAdm s (notMem_coreSubset_iff_mem_remainder.mp hs))
      hPA
  · have hPA' : ∑ a ∈ coreSubset cn S₀, P₀ a ≠ 0 := hPA
    rw [activeCore_erateDistortion_eq_mul P₀ (coreSubset cn S₀)
      (semanticDist cn S₀ (hatS := hatS)) 0 1 (fun s s' ↦ semanticDist_le_one cn S₀ s s')
      (fun s hs ↦ semanticDist_redundant_eq_zero hAdm s (notMem_coreSubset_iff_mem_remainder.mp hs))
      hPA']
    have hmass : ENNReal.ofReal (∑ x ∈ coreSubset cn S₀, (P₀ x).toReal) = coreMass P₀ cn := by
      rw [← toReal_coreMass P₀ cn, ENNReal.ofReal_toReal (coreMass_ne_top P₀ cn)]
    have hmin : min (0 / ∑ x ∈ coreSubset cn S₀, (P₀ x).toReal) 1 = 0 := by simp
    let pC : PMF ↥(coreSubset cn S₀) := InformationTheory.condFinsetPMF P₀ (coreSubset cn S₀) hPA'
    let dC : ↥(coreSubset cn S₀) → ↥hatS → ℝ := fun a s' ↦ semanticDist cn S₀ a.1 s'
    have hzeroEnt :
        InformationTheory.erateDistortion pC dC 0 =
          InformationTheory.hypergraphEntropy (zeroDistHypergraph dC) pC :=
      erateDistortion_zero_eq_hypergraphEntropy pC dC
        (fun a s' ↦ semanticDist_nonneg cn S₀ a.1 s')
    have hpull :
        zeroDistHypergraph dC =
          Hypergraph.pullbackHypergraph (coreSubsetEquiv cn S₀)
            (semanticConfusabilityHypergraph cn S₀ hatS) := by
      ext v
      · simp
      · simp only [mem_zeroDistHypergraph_edgeSet_iff,
          Hypergraph.mem_pullbackHypergraph_edgeSet_iff,
          semanticConfusabilityHypergraph_def, Set.mem_image]
        refine not_congr (exists_congr fun s' ↦ ⟨?_, ?_⟩)
        · rintro h a ⟨a₁, ha₁, rfl⟩; exact h a₁ ha₁
        · intro h a₁ ha₁; exact h (coreSubsetEquiv cn S₀ a₁) ⟨a₁, ha₁, rfl⟩
    rw [hmass, hmin]
    change coreMass P₀ cn * InformationTheory.erateDistortion pC dC 0 = _
    rw [hzeroEnt, hpull, InformationTheory.hypergraphEntropy_pullbackHypergraph]; rfl

/-- **Disjoint-core specialization**: under `IsAdmissible cn S₀ hatS`, if distinct core atoms have
disjoint zero-distortion reconstruction sets and `semanticCore cn S₀ ⊆ hatS`, then
`semanticRateDistortion P₀ cn hatS 0` equals `coreMass P₀ cn * ENNReal.ofReal (pmfEntropyBase 2
(coreDist P₀ cn hPA))` when `coreMass P₀ cn ≠ 0` (and `0` otherwise). -/
theorem semanticRateDistortion_zero_of_disjoint {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    (hDisj : ∀ a₁ a₂ (ha₁ : a₁ ∈ semanticCore cn S₀) (ha₂ : a₂ ∈ semanticCore cn S₀),
      a₁ ≠ a₂ →
      Disjoint (zeroDistSet cn S₀ hatS ⟨a₁, semanticCore_subset cn S₀ ha₁⟩)
        (zeroDistSet cn S₀ hatS ⟨a₂, semanticCore_subset cn S₀ ha₂⟩))
    (hCoreSub : semanticCore cn S₀ ⊆ hatS) :
    semanticRateDistortion P₀ cn hatS 0 =
      if hPA : coreMass P₀ cn = 0 then 0
      else coreMass P₀ cn *
        ENNReal.ofReal (InformationTheory.pmfEntropyBase 2 (coreDist P₀ cn hPA)) := by
  rw [semanticRateDistortion_zero P₀ cn hatS hAdm]
  split_ifs with hPA
  · rfl
  · congr 1
    rw [semanticConfusabilityHypergraph_def]
    refine hypergraphEntropy_zeroDistHypergraph_eq_pmfEntropyBase_of_disjoint
      (coreDist P₀ cn hPA) _ ?_ ?_
    · intro a₁ a₂ s' hne ⟨hd₁, hd₂⟩
      exact Finset.disjoint_left.mp (hDisj a₁.1 a₂.1 a₁.2 a₂.2 (Subtype.coe_ne_coe.mpr hne))
        (coe_mem_zeroDistSet_iff.mpr hd₁) (coe_mem_zeroDistSet_iff.mpr hd₂)
    · intro a _
      exact ⟨⟨a.1, hCoreSub a.2⟩,
        semanticDist_self cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ (hCoreSub a.2)⟩

/-- Under admissibility, the expected single-symbol distortion of any test channel is bounded
above by `(coreMass P₀ cn).toReal`. -/
theorem expectedDist_semanticDist_le_coreMass {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) :
    InformationTheory.expectedDistortion P₀ W (semanticDist cn S₀ (hatS := hatS)) ≤
      (coreMass P₀ cn).toReal := by
  rw [InformationTheory.expectedDistortion_def, toReal_coreMass,
    ← Finset.sum_sdiff (Finset.subset_univ (coreSubset cn S₀))]
  have hrem : ∑ s ∈ Finset.univ \ coreSubset cn S₀, ∑ s' : ↥hatS,
      (P₀ s).toReal * (W s s').toReal * semanticDist cn S₀ s s' = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    have hsRem : s.1 ∈ semanticRemainder cn S₀ :=
      notMem_coreSubset_iff_mem_remainder.mp (Finset.mem_sdiff.mp hs).2
    rw [semanticDist_redundant_eq_zero hAdm s hsRem s', mul_zero]
  rw [hrem, zero_add]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  calc ∑ s' : ↥hatS, (P₀ s).toReal * (W s s').toReal * semanticDist cn S₀ s s'
      ≤ ∑ s' : ↥hatS, (P₀ s).toReal * (W s s').toReal * 1 :=
        Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (semanticDist_le_one cn S₀ s s')
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = (P₀ s).toReal * ∑ s' : ↥hatS, (W s s').toReal := by simp_rw [mul_one, ← Finset.mul_sum]
    _ = (P₀ s).toReal := by rw [PMF.sum_toReal_eq_one (W s), mul_one]

/-- Under admissibility, `semanticRateDistortion P₀ cn hatS D = 0` whenever
`(coreMass P₀ cn).toReal ≤ D`. -/
theorem semanticRateDistortion_eq_zero_of_coreMass_le {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    {D : ℝ} (hD : (coreMass P₀ cn).toReal ≤ D) :
    semanticRateDistortion P₀ cn hatS D = 0 := by
  obtain ⟨s₀, hs₀⟩ := hAdm.1
  rw [semanticRateDistortion_def]
  exact InformationTheory.erateDistortion_eq_zero_of_const_le
    ⟨⟨s₀, hs₀⟩, (expectedDist_semanticDist_le_coreMass P₀ cn hatS hAdm _).trans hD⟩

/-- Under admissibility, `zeroRateDistortionThreshold P₀ cn hatS hAdm.1 ≤ (coreMass P₀ cn).toReal`.
-/
theorem zeroRateDistortionThreshold_le_coreMass {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS) :
    zeroRateDistortionThreshold P₀ cn hatS hAdm.1 ≤ (coreMass P₀ cn).toReal := by
  obtain ⟨s₀, hs₀⟩ := hAdm.1
  exact (zeroRateDistortionThreshold_le_expectedDist_pure P₀ cn hatS hAdm.1 ⟨s₀, hs₀⟩).trans
    (expectedDist_semanticDist_le_coreMass P₀ cn hatS hAdm _)

/-- **Core factorization for all `D ≥ 0`**: under `IsAdmissible cn S₀ hatS`,
`semanticRateDistortion P₀ cn hatS D` vanishes when `coreMass P₀ cn = 0` and equals
`coreMass P₀ cn * semanticCoreRateDistortion P₀ cn hatS hPA (min (D / (coreMass P₀ cn).toReal) 1)`
when `coreMass P₀ cn ≠ 0`. -/
theorem semanticRateDistortion_factorization {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊) (hAdm : IsAdmissible cn S₀ hatS)
    {D : ℝ} (hD : 0 ≤ D) :
    semanticRateDistortion P₀ cn hatS D =
      if hPA : coreMass P₀ cn = 0 then 0
      else coreMass P₀ cn *
        semanticCoreRateDistortion P₀ cn hatS hPA (min (D / (coreMass P₀ cn).toReal) 1) := by
  rw [semanticRateDistortion_def]
  split_ifs with hPA
  · obtain ⟨s₀, hs₀⟩ := hAdm.1
    have : Nonempty ↥hatS := ⟨⟨s₀, hs₀⟩⟩
    exact activeCore_erateDistortion_eq_zero P₀ (coreSubset cn S₀)
      (semanticDist cn S₀ (hatS := hatS)) D hD
      (fun s hs ↦ semanticDist_redundant_eq_zero hAdm s (notMem_coreSubset_iff_mem_remainder.mp hs))
      hPA
  · have hPA' : ∑ a ∈ coreSubset cn S₀, P₀ a ≠ 0 := hPA
    rw [activeCore_erateDistortion_eq_mul P₀ (coreSubset cn S₀)
      (semanticDist cn S₀ (hatS := hatS)) D 1 (fun s s' ↦ semanticDist_le_one cn S₀ s s')
      (fun s hs ↦ semanticDist_redundant_eq_zero hAdm s (notMem_coreSubset_iff_mem_remainder.mp hs))
      hPA']
    have hmass : ENNReal.ofReal (∑ x ∈ coreSubset cn S₀, (P₀ x).toReal) = coreMass P₀ cn := by
      rw [← toReal_coreMass P₀ cn, ENNReal.ofReal_toReal (coreMass_ne_top P₀ cn)]
    have hsum : ∑ x ∈ coreSubset cn S₀, (P₀ x).toReal = (coreMass P₀ cn).toReal :=
      (toReal_coreMass P₀ cn).symm
    rw [hmass, hsum, semanticCoreRateDistortion_def, coreDist_def]
    congr 1
    exact (rateDistortion_map_equiv (coreSubsetEquiv cn S₀)
      (InformationTheory.condFinsetPMF P₀ (coreSubset cn S₀) hPA')
      (fun (a : ↥(semanticCore cn S₀)) (s' : ↥hatS) ↦
        semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s')
      (min (D / (coreMass P₀ cn).toReal) 1)).symm

end HypergraphAndFactorization

/-! ### 4. Intended-Domain Non-Vacuity Witness on `RevAtom (Fin 2)` -/

section Witnesses

/-- Reference log `{Occurs(0), Prevent(0, 1), Blocked(1)}` on `RevAtom (Fin 2)`. -/
def witnessLogFin2 : Finset (RevAtom (Fin 2)) :=
  {RevAtom.occurs 0, RevAtom.prevent 0 1, RevAtom.blocked 1}

/-- Uniform source distribution over `witnessLogFin2`. -/
def witnessSourcePMF : PMF ↥witnessLogFin2 :=
  let _ : Nonempty ↥witnessLogFin2 := ⟨⟨RevAtom.occurs 0, by simp [witnessLogFin2]⟩⟩
  PMF.uniformFintype ↥witnessLogFin2

private lemma preventBlockingRule_premises (e u : Fin 2) :
    (preventBlockingRule (Fin 2) e u).premises = {RevAtom.occurs e, RevAtom.prevent e u} := rfl

private lemma preventBlockingRule_conclusion (e u : Fin 2) :
    (preventBlockingRule (Fin 2) e u).conclusion = RevAtom.blocked u := rfl

private lemma witnessClosure_eq_self_of (T : Finset (RevAtom (Fin 2)))
    (h : ∀ e u : Fin 2, RevAtom.occurs e ∈ T → RevAtom.prevent e u ∈ T → RevAtom.blocked u ∈ T) :
    hornClosure (preventBlockingRules (Fin 2)) T = T := by
  refine (hornClosure (preventBlockingRules (Fin 2))).isClosed_iff.mp ?_
  rw [isClosed_hornClosure_iff]
  intro r hr hprem
  rcases Finset.mem_image.mp hr with ⟨⟨e, u⟩, _, rfl⟩
  rw [preventBlockingRule_premises] at hprem; rw [preventBlockingRule_conclusion]
  exact h e u (hprem (by simp)) (hprem (by simp))

private lemma witnessClosure_witnessLogFin2 :
    hornClosure (preventBlockingRules (Fin 2)) witnessLogFin2 = witnessLogFin2 := by
  refine witnessClosure_eq_self_of witnessLogFin2 fun e u he hpu ↦ ?_
  simp only [witnessLogFin2, Finset.mem_insert, Finset.mem_singleton, RevAtom.occurs.injEq,
    RevAtom.prevent.injEq, reduceCtorEq, or_false, false_or] at he hpu
  rcases he with rfl; rcases hpu with ⟨_, rfl⟩; simp [witnessLogFin2]

private lemma witnessClosure_occurs_blocked :
    hornClosure (preventBlockingRules (Fin 2))
        ({RevAtom.occurs 0, RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) =
      {RevAtom.occurs 0, RevAtom.blocked 1} := by
  refine witnessClosure_eq_self_of _ fun e u _ hpu ↦ ?_; simp at hpu

private lemma witnessClosure_prevent_blocked :
    hornClosure (preventBlockingRules (Fin 2))
        ({RevAtom.prevent 0 1, RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) =
      {RevAtom.prevent 0 1, RevAtom.blocked 1} := by
  refine witnessClosure_eq_self_of _ fun e u he _ ↦ ?_; simp at he

private lemma witnessClosure_occurs_prevent :
    hornClosure (preventBlockingRules (Fin 2))
        ({RevAtom.occurs 0, RevAtom.prevent 0 1} : Finset (RevAtom (Fin 2))) =
      witnessLogFin2 := by
  let rules := preventBlockingRules (Fin 2)
  let S : Finset (RevAtom (Fin 2)) := {RevAtom.occurs 0, RevAtom.prevent 0 1}
  have hsub : hornClosure rules S ⊆ witnessLogFin2 :=
    (hornClosure rules).closure_min (by simp [S, witnessLogFin2])
      ((hornClosure rules).isClosed_iff.mpr witnessClosure_witnessLogFin2)
  have hsup : witnessLogFin2 ⊆ hornClosure rules S := by
    intro x hx
    simp only [witnessLogFin2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hornClosure rules).le_closure S (by simp [S])
    · exact (hornClosure rules).le_closure S (by simp [S])
    · have hclosed :=
        (isClosed_hornClosure_iff rules (hornClosure rules S)).mp
          ((hornClosure rules).isClosed_closure S)
      have hconcl := hclosed (preventBlockingRule (Fin 2) 0 1)
        (Finset.mem_image_of_mem _ (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
      rw [preventBlockingRule_premises, preventBlockingRule_conclusion] at hconcl
      refine hconcl fun p hp ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact (hornClosure rules).le_closure S (by simp [S])
  exact Finset.Subset.antisymm hsub hsup

private lemma semanticCore_witnessLogFin2 :
    semanticCore (hornClosure (preventBlockingRules (Fin 2))) witnessLogFin2 =
      {RevAtom.occurs 0, RevAtom.prevent 0 1} := by
  let cn := hornClosure (preventBlockingRules (Fin 2))
  let l : List (RevAtom (Fin 2)) := [RevAtom.occurs 0, RevAtom.prevent 0 1, RevAtom.blocked 1]
  have hfold : deletionScanFold cn witnessLogFin2 l = semanticCore cn witnessLogFin2 :=
    deletionScanFold_eq_semanticCore_of_nodup_pairwise cn (by decide) (by decide) (by decide)
  rw [← hfold]; simp only [l, deletionScanFold_cons, deletionScanFold_nil]
  have he1 : witnessLogFin2.erase (RevAtom.occurs 0) =
      {RevAtom.prevent 0 1, RevAtom.blocked 1} := by decide
  have he2 : witnessLogFin2.erase (RevAtom.prevent 0 1) =
      {RevAtom.occurs 0, RevAtom.blocked 1} := by decide
  have he3 : witnessLogFin2.erase (RevAtom.blocked 1) =
      {RevAtom.occurs 0, RevAtom.prevent 0 1} := by decide
  have hs1 : deletionScanStep cn witnessLogFin2 (RevAtom.occurs 0) = witnessLogFin2 := by
    rw [deletionScanStep_def, he1, witnessClosure_prevent_blocked]
    split_ifs with h
    · simp at h
    · rfl
  have hs2 : deletionScanStep cn witnessLogFin2 (RevAtom.prevent 0 1) = witnessLogFin2 := by
    rw [deletionScanStep_def, he2, witnessClosure_occurs_blocked]
    split_ifs with h
    · simp at h
    · rfl
  have hs3 : deletionScanStep cn witnessLogFin2 (RevAtom.blocked 1) =
      {RevAtom.occurs 0, RevAtom.prevent 0 1} := by
    rw [deletionScanStep_def, he3, witnessClosure_occurs_prevent]
    split_ifs with h
    · exact he3
    · exact False.elim (h (by simp [witnessLogFin2]))
  rw [hs1, hs2, hs3]

private lemma semanticRemainder_witnessLogFin2 :
    semanticRemainder (hornClosure (preventBlockingRules (Fin 2))) witnessLogFin2 =
      {RevAtom.blocked 1} := by
  rw [semanticRemainder_def, semanticCore_witnessLogFin2]; decide

private lemma witnessSourcePMF_apply (a : ↥witnessLogFin2) :
    witnessSourcePMF a = (3 : ℝ≥0∞)⁻¹ := by
  let _ : Nonempty ↥witnessLogFin2 := ⟨⟨RevAtom.occurs 0, by simp [witnessLogFin2]⟩⟩
  change PMF.uniformFintype ↥witnessLogFin2 a = (3 : ℝ≥0∞)⁻¹
  have hcardLog : Fintype.card ↥witnessLogFin2 = 3 := by rw [Fintype.card_coe]; decide
  rw [PMF.uniformFintype_apply, hcardLog, Nat.cast_ofNat]

private lemma coreMass_witnessSourcePMF :
    coreMass witnessSourcePMF (hornClosure (preventBlockingRules (Fin 2))) = 2 / 3 := by
  let cn := hornClosure (preventBlockingRules (Fin 2))
  rw [coreMass_def]
  calc ∑ a ∈ coreSubset cn witnessLogFin2, witnessSourcePMF a
      = ∑ _a ∈ coreSubset cn witnessLogFin2, (3 : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun a _ ↦ witnessSourcePMF_apply a
    _ = ((coreSubset cn witnessLogFin2).card : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 / 3 := by
        have hcardCore : (coreSubset cn witnessLogFin2).card = 2 := by
          rw [← Fintype.card_coe (coreSubset cn witnessLogFin2),
            Fintype.card_congr (coreSubsetEquiv cn witnessLogFin2), Fintype.card_coe,
            semanticCore_witnessLogFin2]
          decide
        rw [hcardCore, Nat.cast_ofNat, div_eq_mul_inv]

private lemma coreDist_witnessSourcePMF_apply
    (hPA : coreMass witnessSourcePMF (hornClosure (preventBlockingRules (Fin 2))) ≠ 0)
    (a : ↥(semanticCore (hornClosure (preventBlockingRules (Fin 2))) witnessLogFin2)) :
    coreDist witnessSourcePMF (hornClosure (preventBlockingRules (Fin 2))) hPA a =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [coreDist_apply, witnessSourcePMF_apply, coreMass_witnessSourcePMF, div_eq_mul_inv,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inl (by norm_num)),
    inv_inv, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- **Intended-domain non-vacuity witness on `RevAtom (Fin 2)`**: under `hornClosure
(preventBlockingRules (Fin 2))` and the uniform distribution `witnessSourcePMF` on
`witnessLogFin2 = {Occurs(0), Prevent(0, 1), Blocked(1)}` with `hatS = witnessLogFin2`:
1. `IsAdmissible` holds, the core is `{Occurs(0), Prevent(0, 1)}`, and the remainder is
   `{Blocked(1)}`.
2. The core probability mass equals `2 / 3`, satisfying `0 < coreMass < 1`.
3. Every admissible edit of the remainder atom `Blocked(1)` has distortion `0`, whereas replacing
   the core atom `Occurs(0)` by `Blocked(1)` yields distortion `1 / 3 > 0`.
4. Both `semanticRateDistortion_zero` and `semanticRateDistortion_zero_of_disjoint` apply,
   evaluating `semanticRateDistortion witnessSourcePMF cn witnessLogFin2 0 = 2 / 3`.
5. `semanticRateDistortion_factorization` applies for every `D ≥ 0`, and
   `semanticRateDistortion witnessSourcePMF cn witnessLogFin2 (2 / 3) = 0`. -/
theorem semantic_rd_witness_fin2 :
    let cn := hornClosure (preventBlockingRules (Fin 2))
    let S₀ := witnessLogFin2
    let P₀ := witnessSourcePMF
    IsAdmissible cn S₀ S₀ ∧
      semanticCore cn S₀ = {RevAtom.occurs 0, RevAtom.prevent 0 1} ∧
      semanticRemainder cn S₀ = {RevAtom.blocked 1} ∧
      (0 < coreMass P₀ cn ∧ coreMass P₀ cn < 1) ∧
      (∀ s' : ↥S₀,
        semanticDist cn S₀ ⟨RevAtom.blocked 1, by simp [S₀, witnessLogFin2]⟩ s' = 0) ∧
      semanticDist cn S₀ (hatS := S₀) ⟨RevAtom.occurs 0, by simp [S₀, witnessLogFin2]⟩
          ⟨RevAtom.blocked 1, by simp [S₀, witnessLogFin2]⟩ = 1 / 3 ∧
      (∃ hPA : coreMass P₀ cn ≠ 0,
        semanticRateDistortion P₀ cn S₀ 0 =
          coreMass P₀ cn *
            InformationTheory.hypergraphEntropy (semanticConfusabilityHypergraph cn S₀ S₀)
              (coreDist P₀ cn hPA)) ∧
      semanticRateDistortion P₀ cn S₀ 0 = 2 / 3 ∧
      (∀ D : ℝ, 0 ≤ D → ∃ hPA : coreMass P₀ cn ≠ 0,
        semanticRateDistortion P₀ cn S₀ D =
          coreMass P₀ cn *
            semanticCoreRateDistortion P₀ cn S₀ hPA (min (D / (coreMass P₀ cn).toReal) 1)) ∧
      semanticRateDistortion P₀ cn S₀ (2 / 3) = 0 := by
  dsimp only
  let cn := hornClosure (preventBlockingRules (Fin 2))
  let S₀ := witnessLogFin2
  let P₀ := witnessSourcePMF
  have hAdm : IsAdmissible cn S₀ S₀ := by
    refine ⟨⟨RevAtom.occurs 0, by simp [S₀, witnessLogFin2]⟩, ?_⟩
    rw [show cn S₀ = S₀ from witnessClosure_witnessLogFin2]
  have hCore : semanticCore cn S₀ = {RevAtom.occurs 0, RevAtom.prevent 0 1} :=
    semanticCore_witnessLogFin2
  have hRem : semanticRemainder cn S₀ = {RevAtom.blocked 1} := semanticRemainder_witnessLogFin2
  have hMass : coreMass P₀ cn = 2 / 3 := coreMass_witnessSourcePMF
  have hPA : coreMass P₀ cn ≠ 0 := by rw [hMass]; norm_num
  have hZeroLaw :
      semanticRateDistortion P₀ cn S₀ 0 =
        coreMass P₀ cn *
          InformationTheory.hypergraphEntropy (semanticConfusabilityHypergraph cn S₀ S₀)
            (coreDist P₀ cn hPA) := by
    have hz := semanticRateDistortion_zero P₀ cn S₀ hAdm; simpa [hPA] using hz
  have hZero : semanticRateDistortion P₀ cn S₀ 0 = 2 / 3 := by
    have hdisj : ∀ a₁ a₂ (ha₁ : a₁ ∈ semanticCore cn S₀) (ha₂ : a₂ ∈ semanticCore cn S₀),
        a₁ ≠ a₂ →
        Disjoint (zeroDistSet cn S₀ S₀ ⟨a₁, semanticCore_subset cn S₀ ha₁⟩)
          (zeroDistSet cn S₀ S₀ ⟨a₂, semanticCore_subset cn S₀ ha₂⟩) := by
      have hbadO : ∀ s' ∈ ({RevAtom.prevent 0 1, RevAtom.blocked 1} : Finset (RevAtom (Fin 2))),
          cn (editReplace witnessLogFin2 (RevAtom.occurs 0) s') ≠ witnessLogFin2 := by
        intro s' hs' heq
        have hrep : editReplace witnessLogFin2 (RevAtom.occurs 0) s' =
            {RevAtom.prevent 0 1, RevAtom.blocked 1} := by
          rw [editReplace_def, show witnessLogFin2.erase (RevAtom.occurs 0) =
              {RevAtom.prevent 0 1, RevAtom.blocked 1} by decide]
          exact Finset.insert_eq_of_mem hs'
        rw [hrep, witnessClosure_prevent_blocked] at heq
        have hmem : RevAtom.occurs (0 : Fin 2) ∈ witnessLogFin2 := by simp [witnessLogFin2]
        rw [← heq] at hmem; simp at hmem
      have hbadP : cn (editReplace witnessLogFin2 (RevAtom.prevent 0 1) (RevAtom.occurs 0)) ≠
          witnessLogFin2 := by
        intro heq
        have hrep : editReplace witnessLogFin2 (RevAtom.prevent 0 1) (RevAtom.occurs 0) =
            {RevAtom.occurs 0, RevAtom.blocked 1} := by decide
        rw [hrep, witnessClosure_occurs_blocked] at heq
        have hmem : RevAtom.prevent (0 : Fin 2) 1 ∈ witnessLogFin2 := by simp [witnessLogFin2]
        rw [← heq] at hmem; simp at hmem
      intro a₁ a₂ ha₁ ha₂ hne
      rw [Finset.disjoint_left]; intro s' hs₁ hs₂
      have hs₁' := mem_zeroDistSet_iff.mp hs₁
      have hs₂' := mem_zeroDistSet_iff.mp hs₂
      have hd₁ : cn (editReplace witnessLogFin2 a₁ s') = witnessLogFin2 := by
        have h := (semanticFidelity_eq_one_iff.mp (sub_eq_zero.mp hs₁'.2).symm).symm
        rwa [witnessClosure_witnessLogFin2] at h
      have hd₂ : cn (editReplace witnessLogFin2 a₂ s') = witnessLogFin2 := by
        have h := (semanticFidelity_eq_one_iff.mp (sub_eq_zero.mp hs₂'.2).symm).symm
        rwa [witnessClosure_witnessLogFin2] at h
      rw [hCore] at ha₁ ha₂; simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
      have hs'_mem : s' = RevAtom.occurs 0 ∨
          s' ∈ ({RevAtom.prevent 0 1, RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
        simpa [S₀, witnessLogFin2] using hs₁'.1
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
      · exact hne rfl
      · rcases hs'_mem with rfl | hs_pb
        · exact hbadP hd₂
        · exact hbadO s' hs_pb hd₁
      · rcases hs'_mem with rfl | hs_pb
        · exact hbadP hd₁
        · exact hbadO s' hs_pb hd₂
      · exact hne rfl
    have hr := semanticRateDistortion_zero_of_disjoint P₀ cn S₀ hAdm hdisj
      (semanticCore_subset cn S₀)
    have hr' : semanticRateDistortion P₀ cn S₀ 0 =
        coreMass P₀ cn *
          ENNReal.ofReal (InformationTheory.pmfEntropyBase 2 (coreDist P₀ cn hPA)) := by
      simpa [hPA] using hr
    let _ : Nonempty ↥(semanticCore cn S₀) := ⟨⟨RevAtom.occurs 0, by rw [hCore]; simp⟩⟩
    have hcardCore : Fintype.card ↥(semanticCore cn S₀) = 2 := by
      rw [Fintype.card_coe, hCore]; decide
    have hcoreUnif : coreDist P₀ cn hPA = PMF.uniformFintype ↥(semanticCore cn S₀) := by
      ext a
      rw [coreDist_witnessSourcePMF_apply hPA a, PMF.uniformFintype_apply, hcardCore,
        Nat.cast_ofNat]
    have hent : InformationTheory.pmfEntropyBase 2
        (PMF.uniformFintype ↥(semanticCore cn S₀)) = 1 := by
      have hshan : InformationTheory.pmfShannonEntropyReal
          (PMF.uniformFintype ↥(semanticCore cn S₀)) = Real.log 2 := by
        have h := (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
          (PMF.uniformFintype ↥(semanticCore cn S₀))).mpr rfl
        rwa [hcardCore, Nat.cast_ofNat] at h
      rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
        hshan, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne']
    rw [hr', hMass, hcoreUnif, hent, ENNReal.ofReal_one, mul_one]
  refine ⟨hAdm, hCore, hRem, ?_, ?_, ?_, ⟨hPA, hZeroLaw⟩, hZero, ?_, ?_⟩
  · rw [hMass]; refine ⟨by norm_num, ?_⟩
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  · intro s'; exact semanticDist_redundant_eq_zero hAdm _ (by rw [hRem]; simp) s'
  · have he : S₀.erase (RevAtom.occurs 0) = {RevAtom.prevent 0 1, RevAtom.blocked 1} := by decide
    have hins :
        insert (RevAtom.blocked 1)
            ({RevAtom.prevent 0 1, RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) =
          {RevAtom.prevent 0 1, RevAtom.blocked 1} := by decide
    rw [semanticDist_def, semanticFidelity_def, editReplace_def, he, hins,
      witnessClosure_witnessLogFin2, witnessClosure_prevent_blocked]
    have hcardU : (witnessLogFin2 ∪
        ({RevAtom.prevent 0 1, RevAtom.blocked 1} : Finset (RevAtom (Fin 2)))).card = 3 := by decide
    have hcardI : (witnessLogFin2 ∩
        ({RevAtom.prevent 0 1, RevAtom.blocked 1} : Finset (RevAtom (Fin 2)))).card = 2 := by decide
    rw [hcardU, hcardI]; norm_num
  · intro D hD; refine ⟨hPA, ?_⟩
    have hfac := semanticRateDistortion_factorization P₀ cn S₀ hAdm hD; simpa [hPA] using hfac
  · refine semanticRateDistortion_eq_zero_of_coreMass_le P₀ cn S₀ hAdm ?_
    rw [hMass, ENNReal.toReal_div]; norm_num

end Witnesses

end Papers.arxiv_2606_16592

end
