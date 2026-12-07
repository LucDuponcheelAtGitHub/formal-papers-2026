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

public import Papers.arxiv_2606_16592.RcnCore
public import Papers.arxiv_2606_16592.RollbackSafety

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# RCN Safety Rates, Pair Summaries, and Blahut--Arimoto Computability

This module formalizes Section 5.3 of Jianfeng Xu's preprint
*"Closure-Preserving Rate--Distortion for Reversible Logging"* (`arXiv:2606.16592v2`) in Lean with
standard Lean axioms (Section 6 log-level metrics, baseline channels, and set-valued lifting reside
in `Papers.arxiv_2606_16592.LogEvaluation`):

1. **Discipline-indexed RCN safety and rollback-task rates**: specializations of the perfect
rollback-observable theorem
   (`rcn_perfect_safety_rate`), conservative approximate safety rule (`rcn_approx_rb_safety`),
   core rollback-task rate--distortion factorization (`rcn_rbRateDistortion_factorization`), and
   perfect-rollback hypergraph entropy law (`rcn_perfect_rollback_hypergraph`) to `rcnClosure` and
   `rcnQuerySet`.
2. **Summary-augmented RCN closure, sum alphabet, and pair-summary gain**: `(Summ)`-augmented
closure operator `rcnSummClosure`,
   admissible pair-summary reconstruction alphabet `sumAlphabet` (`isAdmissible_sumAlphabet`), the
   3-uniform single-edge hypergraph `pairSummaryHypergraphFin3` and its exact entropy
   `log₂ 3 - 1` (`pairSummaryHypergraphFin3_entropy`, `pairSummary_zero_distortion_gain_toy`), and
   a concrete 3-transition concurrent RCN witness `concNetFin3`
   (`concNetFin3_pair_summary_witness`).
3. **Finite-alphabet computability via Lagrangian duality and Blahut--Arimoto**: strong duality
and global $O(1/N)$ Lagrangian convergence for
   both `semanticCoreRateDistortion` (`finite_alphabet_core_rateDistortion_blahutArimoto`) and
   `rbCoreRateDistortion` (`finite_alphabet_rbCore_rateDistortion_blahutArimoto`).

Note: Section 5.1.5 defers formal rPES proofs to a subsequent
version.

## Main declarations

- `Papers.arxiv_2606_16592.rcn_perfect_safety_rate`,
  `Papers.arxiv_2606_16592.rcn_approx_rb_safety`,
  `Papers.arxiv_2606_16592.rcn_rbRateDistortion_factorization`,
  `Papers.arxiv_2606_16592.rcn_perfect_rollback_hypergraph`
- `Papers.arxiv_2606_16592.rcnSummClosure`, `Papers.arxiv_2606_16592.sumAlphabet`,
  `Papers.arxiv_2606_16592.summ_mem_rcnSummClosure_of_conc`,
  `Papers.arxiv_2606_16592.isAdmissible_sumAlphabet`,
  `Papers.arxiv_2606_16592.pairSummaryHypergraphFin3`,
  `Papers.arxiv_2606_16592.pairSummaryHypergraphFin3_entropy`,
  `Papers.arxiv_2606_16592.pairSummary_zero_distortion_gain_toy`,
  `Papers.arxiv_2606_16592.concNetFin3`,
  `Papers.arxiv_2606_16592.concNetFin3_pair_summary_witness`
- `Papers.arxiv_2606_16592.finite_alphabet_core_rateDistortion_blahutArimoto`,
  `Papers.arxiv_2606_16592.finite_alphabet_rbCore_rateDistortion_blahutArimoto`

## Source correspondence

Corresponds to `main.tex`, Section `\label{sec:rcn-safety-rates}`
(`arXiv:2606.16592v2`):

- `\label{prop:rcn-perfect-safety-rate}`: `rcn_perfect_safety_rate`
- `\label{sec:rcn-safety-rates}`: `rcn_approx_rb_safety`
- `\label{cor:rcn-Rrb-factorization}`: `rcn_rbRateDistortion_factorization`
- `\label{cor:rcn-perfect-rollback-hypergraph}`: `rcn_perfect_rollback_hypergraph`
- `\label{sec:rcn-nontrivial-gamma0}`: `rcnSummClosure`, `sumAlphabet`,
  `summ_mem_rcnSummClosure_of_conc`, `isAdmissible_sumAlphabet`
- `\label{lem:pair-summary-gain-toy}`: `pairSummaryHypergraphFin3`,
  `pairSummaryHypergraphFin3_entropy`, `pairSummary_zero_distortion_gain_toy`, `concNetFin3`,
  `concNetFin3_pair_summary_witness`
- `\label{prop:finite-compute-again}`: `finite_alphabet_core_rateDistortion_blahutArimoto`,
  `finite_alphabet_rbCore_rateDistortion_blahutArimoto`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Hypergraph

namespace Papers.arxiv_2606_16592

/-! ### 1. Discipline-Indexed RCN Safety and Rollback-Task Rates -/

section RcnSafetyRates

variable {P T B : Type*} [Fintype P] [Fintype T] [Fintype B]
  [DecidableEq P] [DecidableEq T] [DecidableEq B] [LinearOrder (RcnAtom P T B)]

/-- **Perfect rollback safety under an RCN reversing discipline**: under admissibility for
`rcnClosure net disc`, any test channel achieving zero expected semantic distortion guarantees
zero rollback violation, almost-sure rollback-equivalence for `rcnQuerySet P T B disc`, and
almost-sure preservation of every adequate rollback judgment map, while the optimal rate equals the
core-scaled hypergraph entropy. -/
theorem rcn_perfect_safety_rate (net : RcnNet P T B) (disc : RcnDiscipline)
    {S₀ : Finset (RcnAtom P T B)} (P₀ : PMF ↥S₀) (hatS : Finset (RcnAtom P T B))
    (hAdm : IsAdmissible (rcnClosure net disc) S₀ hatS) :
    (∀ W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS,
      InformationTheory.expectedDistortion P₀ W (semanticDist (rcnClosure net disc) S₀) = 0 →
      InformationTheory.expectedDistortion P₀ W
          (rbViolIndicator (rcnClosure net disc) (rcnQuerySet P T B disc) S₀) = 0 ∧
        (∀ s s', P₀ s ≠ 0 → W s s' ≠ 0 →
          RollbackEquiv (rcnClosure net disc) (rcnQuerySet P T B disc)
            (editedLog S₀ s s') S₀) ∧
        (∀ {J : Type*} {judgments : Finset (RcnAtom P T B) → J},
          IsRbAdequate (rcnClosure net disc) (rcnQuerySet P T B disc) judgments →
          ∀ s s', P₀ s ≠ 0 → W s s' ≠ 0 →
            judgments (editedLog S₀ s s') = judgments S₀)) ∧
      semanticRateDistortion P₀ (rcnClosure net disc) hatS 0 =
        if hPA : coreMass P₀ (rcnClosure net disc) = 0 then 0
        else coreMass P₀ (rcnClosure net disc) *
          InformationTheory.hypergraphEntropy
            (semanticConfusabilityHypergraph (rcnClosure net disc) S₀ hatS)
            (coreDist P₀ (rcnClosure net disc) hPA) := by
  obtain ⟨h1, h2⟩ := perfect_rb_observable_from_Rsem P₀ (rcnClosure net disc)
    (rcnQuerySet P T B disc) hatS hAdm
  refine ⟨fun W hW ↦ ?_, by convert h2⟩
  obtain ⟨ha, hb, hc⟩ := h1 W (by convert hW)
  refine ⟨by convert ha, fun s s' hs hs' ↦ by convert hb s s' hs hs',
    fun hAdeq s s' hs hs' ↦ ?_⟩
  convert hc (by convert hAdeq) s s' hs hs'

/-- **Conservative approximate rollback-safety design rule for RCN**: under admissibility for
`rcnClosure net disc`, expected semantic distortion at most `ε / |(rcnClosure net disc S₀)|` (for
`0 ≤ ε`) ensures expected rollback violation at most `ε` under `rcnQuerySet P T B disc` and
bounds the required mutual information rate by the core-factored semantic rate--distortion
function. -/
theorem rcn_approx_rb_safety (net : RcnNet P T B) (disc : RcnDiscipline)
    {S₀ : Finset (RcnAtom P T B)} (P₀ : PMF ↥S₀) (hatS : Finset (RcnAtom P T B))
    (hAdm : IsAdmissible (rcnClosure net disc) S₀ hatS) :
    (∀ (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) (D : ℝ),
      InformationTheory.expectedDistortion P₀ W (semanticDist (rcnClosure net disc) S₀) ≤ D →
      InformationTheory.expectedDistortion P₀ W
          (rbViolIndicator (rcnClosure net disc) (rcnQuerySet P T B disc) S₀) ≤
        (((rcnClosure net disc) S₀).card : ℝ) * D) ∧
    (∀ (W : InformationTheory.DiscreteChannel ↥S₀ ↥hatS) {D ε : ℝ},
      0 ≤ ε →
      InformationTheory.expectedDistortion P₀ W (semanticDist (rcnClosure net disc) S₀) ≤ D →
      D ≤ ε / (((rcnClosure net disc) S₀).card : ℝ) →
      InformationTheory.expectedDistortion P₀ W
          (rbViolIndicator (rcnClosure net disc) (rcnQuerySet P T B disc) S₀) ≤ ε ∧
        semanticRateDistortion P₀ (rcnClosure net disc) hatS
            (ε / (((rcnClosure net disc) S₀).card : ℝ)) ≤
          ENNReal.ofReal (InformationTheory.channelMutualInfo P₀ W) ∧
        semanticRateDistortion P₀ (rcnClosure net disc) hatS
            (ε / (((rcnClosure net disc) S₀).card : ℝ)) =
          if hPA : coreMass P₀ (rcnClosure net disc) = 0 then 0
          else coreMass P₀ (rcnClosure net disc) *
            semanticCoreRateDistortion P₀ (rcnClosure net disc) hatS hPA
              (min ((ε / (((rcnClosure net disc) S₀).card : ℝ)) /
                (coreMass P₀ (rcnClosure net disc)).toReal) 1)) := by
  obtain ⟨h1, h2⟩ := approx_rb_safety_from_Rsem P₀ (rcnClosure net disc)
    (rcnQuerySet P T B disc) hatS hAdm
  refine ⟨fun W D hWD ↦ by convert h1 W D (by convert hWD), fun W D ε hε hWD hDε ↦ ?_⟩
  obtain ⟨ha, hb, hc⟩ := h2 W hε (by convert hWD) hDε
  exact ⟨by convert ha, by convert hb, by convert hc⟩

/-- **RCN rollback-task rate--distortion factorization**: under admissibility for
`rcnClosure net disc` and `0 ≤ L`, `rbRateDistortion` factors across the discipline-induced core
and scales by `coreMass`. -/
theorem rcn_rbRateDistortion_factorization (net : RcnNet P T B) (disc : RcnDiscipline)
    {S₀ : Finset (RcnAtom P T B)} (P₀ : PMF ↥S₀) (hatS : Finset (RcnAtom P T B))
    (hAdm : IsAdmissible (rcnClosure net disc) S₀ hatS) {L : ℝ} (hL : 0 ≤ L) :
    rbRateDistortion P₀ (rcnClosure net disc) (rcnQuerySet P T B disc) hatS L =
      if hPA : coreMass P₀ (rcnClosure net disc) = 0 then 0
      else coreMass P₀ (rcnClosure net disc) *
        rbCoreRateDistortion P₀ (rcnClosure net disc) (rcnQuerySet P T B disc) hatS hPA
          (min (L / (coreMass P₀ (rcnClosure net disc)).toReal)
            ((rcnQuerySet P T B disc).card : ℝ)) := by
  convert rbRateDistortion_factorization P₀ (rcnClosure net disc)
    (rcnQuerySet P T B disc) hatS hAdm hL

/-- **Perfect-rollback hypergraph entropy law for RCN**: under admissibility for
`rcnClosure net disc`, the zero-loss rollback-task rate equals `0` when the core mass vanishes and
equals `coreMass * hypergraphEntropy` of the rollback confusability hypergraph otherwise. -/
theorem rcn_perfect_rollback_hypergraph (net : RcnNet P T B) (disc : RcnDiscipline)
    {S₀ : Finset (RcnAtom P T B)} (P₀ : PMF ↥S₀) (hatS : Finset (RcnAtom P T B))
    (hAdm : IsAdmissible (rcnClosure net disc) S₀ hatS) :
    rbRateDistortion P₀ (rcnClosure net disc) (rcnQuerySet P T B disc) hatS 0 =
      if hPA : coreMass P₀ (rcnClosure net disc) = 0 then 0
      else coreMass P₀ (rcnClosure net disc) *
        InformationTheory.hypergraphEntropy
          (rbConfusabilityHypergraph (rcnClosure net disc) (rcnQuerySet P T B disc) S₀ hatS)
          (coreDist P₀ (rcnClosure net disc) hPA) := by
  convert rbRateDistortion_zero P₀ (rcnClosure net disc) (rcnQuerySet P T B disc) hatS hAdm

end RcnSafetyRates

/-! ### 2. Summary-Augmented RCN Closure, Sum Alphabet, and Pair-Summary Gain -/

section SumAlphabet

variable {P T B : Type*} [DecidableEq P] [LinearOrder T] [DecidableEq B]

/-- Admissible sum reconstruction alphabet combining concrete `In(t)` facts of `X` with pair
summaries `Summ(t, u)` over statically concurrent ordered pairs `t < u` with `u ∈ net.conc t`. -/
def sumAlphabet (net : RcnNet P T B) (X : Finset T) : Finset (RcnAtom P T B) :=
  rcnLogFactBase X ∪
    ((X ×ˢ X).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ net.conc p.1).image
      fun p ↦ RcnAtom.summ p.1 p.2

/-- Definitional unfolding of `sumAlphabet`. -/
theorem sumAlphabet_def (net : RcnNet P T B) (X : Finset T) :
    sumAlphabet net X =
      rcnLogFactBase X ∪
        ((X ×ˢ X).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ net.conc p.1).image
          fun p ↦ RcnAtom.summ p.1 p.2 := rfl

/-- Membership characterization for `sumAlphabet net X`. -/
@[simp, grind =]
theorem mem_sumAlphabet_iff {net : RcnNet P T B} {X : Finset T} {a : RcnAtom P T B} :
    a ∈ sumAlphabet net X ↔
      (∃ t ∈ X, a = RcnAtom.in_ t) ∨
      (∃ t ∈ X, ∃ u ∈ X, t < u ∧ u ∈ net.conc t ∧ a = RcnAtom.summ t u) := by
  simp only [sumAlphabet_def, Finset.mem_union, mem_rcnLogFactBase_iff, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Prod.exists]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨t, u, ⟨⟨ht, hu⟩, htu, hconc⟩, rfl⟩; exact ⟨t, ht, u, hu, htu, hconc, rfl⟩
  · rintro ⟨t, ht, u, hu, htu, hconc, rfl⟩; exact ⟨t, u, ⟨⟨ht, hu⟩, htu, hconc⟩, rfl⟩

/-- The concrete fact base `rcnLogFactBase X` is contained in `sumAlphabet net X`. -/
theorem rcnLogFactBase_subset_sumAlphabet (net : RcnNet P T B) (X : Finset T) :
    rcnLogFactBase X ⊆ sumAlphabet net X := Finset.subset_union_left

end SumAlphabet

section SummaryClosure

variable {P T B : Type*} [Fintype P] [Fintype T] [Fintype B]
  [DecidableEq P] [LinearOrder T] [DecidableEq B]

/-- Discipline-indexed RCN semantic closure augmented with the `(Summ)` pair-summary Horn schema.
-/
def rcnSummClosure (net : RcnNet P T B) (disc : RcnDiscipline) :
    ClosureOperator (Finset (RcnAtom P T B)) :=
  backgroundClosure (hornClosure (rcnRules P T B disc ∪ summRules P T B)) (rcnBackground net)

/-- Definitional unfolding of `rcnSummClosure`. -/
theorem rcnSummClosure_def (net : RcnNet P T B) (disc : RcnDiscipline) :
    rcnSummClosure net disc =
      backgroundClosure (hornClosure (rcnRules P T B disc ∪ summRules P T B))
        (rcnBackground net) := rfl

/-- Applying `rcnSummClosure net disc` evaluates to `hornClosure` over `rcnRules ∪ summRules`
with background `rcnBackground net`. -/
@[simp, grind =]
theorem rcnSummClosure_apply (net : RcnNet P T B) (disc : RcnDiscipline)
    (S : Finset (RcnAtom P T B)) :
    rcnSummClosure net disc S =
      hornClosure (rcnRules P T B disc ∪ summRules P T B) (rcnBackground net ∪ S) := rfl

/-- Every statically concurrent ordered pair `t < u` in `X` derives its pair-summary atom
`Summ(t, u)` inside `rcnSummClosure net disc (rcnLogFactBase X)`. -/
theorem summ_mem_rcnSummClosure_of_conc (net : RcnNet P T B) (disc : RcnDiscipline)
    {X : Finset T} {t u : T} (ht : t ∈ X) (hu : u ∈ X) (htu : t < u) (hconc : u ∈ net.conc t) :
    RcnAtom.summ t u ∈ rcnSummClosure net disc (rcnLogFactBase X) := by
  let rules := rcnRules P T B disc ∪ summRules P T B
  let base := rcnBackground net ∪ rcnLogFactBase X
  rw [rcnSummClosure_apply]
  have hclosed := (isClosed_hornClosure_iff rules _).mp ((hornClosure rules).isClosed_closure base)
  have hRule : ⟨{RcnAtom.in_ t, RcnAtom.in_ u, RcnAtom.conc t u}, RcnAtom.summ t u⟩ ∈ rules :=
    Finset.mem_union_right _ (mem_summRules_iff.mpr (Or.inl ⟨t, u, htu, rfl⟩))
  refine hclosed _ hRule ?_
  intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact (hornClosure rules).le_closure base
      (Finset.mem_union_right _ (in_mem_rcnLogFactBase_iff.mpr ht))
  · exact (hornClosure rules).le_closure base
      (Finset.mem_union_right _ (in_mem_rcnLogFactBase_iff.mpr hu))
  · exact (hornClosure rules).le_closure base
      (Finset.mem_union_left _ (mem_rcnBackground_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, u, rfl, hconc⟩))))))

/-- From `Summ(t, u)` (`t < u`) in `rcnSummClosure net disc S`, `(Summ)` derives `In(t)`. -/
theorem in_fst_mem_rcnSummClosure_of_summ (net : RcnNet P T B) (disc : RcnDiscipline)
    {S : Finset (RcnAtom P T B)} {t u : T} (htu : t < u)
    (hsumm : RcnAtom.summ t u ∈ rcnSummClosure net disc S) :
    RcnAtom.in_ t ∈ rcnSummClosure net disc S := by
  let rules := rcnRules P T B disc ∪ summRules P T B
  let base := rcnBackground net ∪ S
  rw [rcnSummClosure_apply] at hsumm ⊢
  have hclosed := (isClosed_hornClosure_iff rules _).mp ((hornClosure rules).isClosed_closure base)
  have hRule : ⟨{RcnAtom.summ t u}, RcnAtom.in_ t⟩ ∈ rules :=
    Finset.mem_union_right _ (mem_summRules_iff.mpr (Or.inr (Or.inl ⟨t, u, htu, rfl⟩)))
  refine hclosed _ hRule ?_
  intro p hp; simp only [Finset.mem_singleton] at hp; exact hp ▸ hsumm

/-- From `Summ(t, u)` (`t < u`) in `rcnSummClosure net disc S`, `(Summ)` derives `In(u)`. -/
theorem in_snd_mem_rcnSummClosure_of_summ (net : RcnNet P T B) (disc : RcnDiscipline)
    {S : Finset (RcnAtom P T B)} {t u : T} (htu : t < u)
    (hsumm : RcnAtom.summ t u ∈ rcnSummClosure net disc S) :
    RcnAtom.in_ u ∈ rcnSummClosure net disc S := by
  let rules := rcnRules P T B disc ∪ summRules P T B
  let base := rcnBackground net ∪ S
  rw [rcnSummClosure_apply] at hsumm ⊢
  have hclosed := (isClosed_hornClosure_iff rules _).mp ((hornClosure rules).isClosed_closure base)
  have hRule : ⟨{RcnAtom.summ t u}, RcnAtom.in_ u⟩ ∈ rules :=
    Finset.mem_union_right _ (mem_summRules_iff.mpr (Or.inr (Or.inr ⟨t, u, htu, rfl⟩)))
  refine hclosed _ hRule ?_
  intro p hp; simp only [Finset.mem_singleton] at hp; exact hp ▸ hsumm

/-- **Admissibility of `sumAlphabet net X`**: whenever `X` is nonempty, `sumAlphabet net X` is
nonempty and contained in `rcnSummClosure net disc (rcnLogFactBase X)`. -/
theorem isAdmissible_sumAlphabet (net : RcnNet P T B) (disc : RcnDiscipline)
    {X : Finset T} (hX : X.Nonempty) :
    IsAdmissible (rcnSummClosure net disc) (rcnLogFactBase X) (sumAlphabet net X) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := hX
    exact ⟨RcnAtom.in_ t, rcnLogFactBase_subset_sumAlphabet net X
      (in_mem_rcnLogFactBase_iff.mpr ht)⟩
  · intro a ha
    rcases mem_sumAlphabet_iff.mp ha with ⟨t, ht, rfl⟩ | ⟨t, ht, u, hu, htu, hconc, rfl⟩
    · exact (rcnSummClosure net disc).le_closure (rcnLogFactBase X)
        (in_mem_rcnLogFactBase_iff.mpr ht)
    · exact summ_mem_rcnSummClosure_of_conc net disc ht hu htu hconc

end SummaryClosure

section PairSummaryGain

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma single_toReal_mul_le_output {X Z : Type*} (p : PMF X)
    (W : InformationTheory.DiscreteChannel X Z) (x : X) (z : Z) :
    (p x).toReal * (W x z).toReal ≤ (InformationTheory.channelOutputPMF p W z).toReal := by
  rw [← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono ((InformationTheory.channelOutputPMF p W).apply_ne_top z) ?_
  rw [InformationTheory.channelOutputPMF_def, PMF.bind_apply]
  exact le_tsum (fun x' ↦ p x' * W x' z) x

/-- Three-element `3`-uniform single-edge hypergraph on `Fin 3` (`E = {Set.univ}`), whose maximal
independent sets are the three `2`-element pairs `{0, 1}`, `{0, 2}`, `{1, 2}`. -/
def pairSummaryHypergraphFin3 : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

private lemma mem_indepFinsets_pairSummaryFin3_iff {S : Finset (Fin 3)} :
    S ∈ InformationTheory.indepFinsets pairSummaryHypergraphFin3 ↔ S.Nonempty ∧ S.card ≤ 2 := by
  rw [InformationTheory.mem_indepFinsets_iff]
  simp only [pairSummaryHypergraphFin3, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨hS, hnot⟩
    refine ⟨hS, Nat.le_of_lt_succ ?_⟩
    by_contra! hge
    have hcard : S.card = 3 := le_antisymm (Finset.card_le_univ S |>.trans_eq (by decide)) hge
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    exact hnot (fun x _ ↦ by simp [huniv])
  · rintro ⟨hS, hcard⟩; refine ⟨hS, fun hsub ↦ ?_⟩
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
      simpa using hsub (Set.mem_univ x)
    rw [huniv] at hcard; simp at hcard

/-- **Three-element pair-summary hypergraph entropy**:
`hypergraphEntropy pairSummaryHypergraphFin3 (PMF.uniformFintype (Fin 3)) =
  ENNReal.ofReal (Real.logb 2 3 - 1)`. -/
theorem pairSummaryHypergraphFin3_entropy :
    InformationTheory.hypergraphEntropy pairSummaryHypergraphFin3 (PMF.uniformFintype (Fin 3)) =
      ENNReal.ofReal (Real.logb 2 3 - 1) := by
  classical
  let u₃ : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let s01 : ↥(InformationTheory.indepFinsets pairSummaryHypergraphFin3) :=
    ⟨{0, 1}, mem_indepFinsets_pairSummaryFin3_iff.mpr (by decide)⟩
  let s02 : ↥(InformationTheory.indepFinsets pairSummaryHypergraphFin3) :=
    ⟨{0, 2}, mem_indepFinsets_pairSummaryFin3_iff.mpr (by decide)⟩
  let s12 : ↥(InformationTheory.indepFinsets pairSummaryHypergraphFin3) :=
    ⟨{1, 2}, mem_indepFinsets_pairSummaryFin3_iff.mpr (by decide)⟩
  have hne01_02 : s01 ≠ s02 := ne_of_apply_ne Subtype.val (by decide)
  have hne01_12 : s01 ≠ s12 := ne_of_apply_ne Subtype.val (by decide)
  have hne02_12 : s02 ≠ s12 := ne_of_apply_ne Subtype.val (by decide)
  let half : ℝ≥0 := ⟨2⁻¹, by norm_num⟩
  have hhalf : half + half = 1 := Subtype.ext (by change (2⁻¹ : ℝ) + 2⁻¹ = 1; norm_num)
  let W_star : InformationTheory.DiscreteChannel (Fin 3)
      ↥(InformationTheory.indepFinsets pairSummaryHypergraphFin3) := fun x ↦
    match x with
    | 0 => (PMF.pure s01).mix hhalf (PMF.pure s02)
    | 1 => (PMF.pure s01).mix hhalf (PMF.pure s12)
    | 2 => (PMF.pure s02).mix hhalf (PMF.pure s12)
  have hW_star_faith : InformationTheory.IsHypergraphFaithful pairSummaryHypergraphFin3 u₃ W_star :=
    fun x S _ hWS ↦ by
      fin_cases x <;> (simp only [W_star, PMF.mix_apply, PMF.pure_apply] at hWS
                       split_ifs at hWS <;> simp_all [s01, s02, s12])
  have hu₃_apply (x : Fin 3) : u₃ x = (3 : ℝ≥0∞)⁻¹ := by simp [u₃, PMF.uniformFintype_apply]
  have hW_star_ent (x : Fin 3) : InformationTheory.pmfShannonEntropyReal (W_star x) = Real.log 2 :=
    by
    have hmix {A B : ↥(InformationTheory.indepFinsets pairSummaryHypergraphFin3)} (hAB : A ≠ B) :
        InformationTheory.pmfShannonEntropyReal ((PMF.pure A).mix hhalf (PMF.pure B)) =
          Real.log 2 := by
      have hhalf_r : (half : ℝ) = 2⁻¹ := rfl
      rw [InformationTheory.pmfShannonEntropyReal_def, Finset.sum_eq_add A B hAB]
      · simp only [PMF.mix_apply, PMF.pure_apply, hAB, hAB.symm, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add, ENNReal.coe_toReal, hhalf_r, Real.negMulLog_def]
        rw [Real.log_inv]; ring
      · intro C _ hC; simp [PMF.mix_apply, PMF.pure_apply, hC.1, hC.2]
      · exact fun h ↦ False.elim (h (Finset.mem_univ A))
      · exact fun h ↦ False.elim (h (Finset.mem_univ B))
    fin_cases x; exacts [hmix hne01_02, hmix hne01_12, hmix hne02_12]
  have hq_star (S) : InformationTheory.channelOutputPMF u₃ W_star S =
      if S ∈ ({s01, s02, s12} : Finset _) then (3 : ℝ≥0∞)⁻¹ else 0 := by
    have h2inv : (half : ℝ≥0∞) + half = 1 := by rw [← ENNReal.coe_add, hhalf, ENNReal.coe_one]
    rw [InformationTheory.channelOutputPMF_apply_fintype, Fin.sum_univ_three]
    simp only [hu₃_apply, W_star, PMF.mix_apply, PMF.pure_apply]
    rcases eq_or_ne S s01 with rfl | h1
    · simp [hne01_02, hne01_12, ← mul_add, h2inv]
    · rcases eq_or_ne S s02 with rfl | h2
      · simp [h1, hne02_12, ← mul_add, h2inv]
      · rcases eq_or_ne S s12 with rfl | h3
        · simp [h1, h2, ← mul_add, h2inv]
        · simp [h1, h2, h3]
  have hmi_star : InformationTheory.channelMutualInfo u₃ W_star = Real.logb 2 3 - 1 := by
    let T3 : Finset ↥(InformationTheory.indepFinsets pairSummaryHypergraphFin3) := {s01, s02, s12}
    have hq_ent :
        InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF u₃ W_star) =
          Real.log 3 := by
      rw [InformationTheory.pmfShannonEntropyReal_def,
        ← Finset.sum_subset (Finset.subset_univ T3) fun S _ hS ↦ by
          have hS' : S ∉ ({s01, s02, s12} : Finset _) := hS; simp [hq_star S, hS']]
      rw [Finset.sum_insert (by simp [hne01_02, hne01_12]),
        Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton]
      simp only [hq_star, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.negMulLog_def, Real.log_inv]; ring
    have hcond : ∑ x : Fin 3, (u₃ x).toReal * InformationTheory.pmfShannonEntropyReal (W_star x) =
        Real.log 2 := by
      simp_rw [hW_star_ent, ← Finset.sum_mul, u₃.sum_toReal_eq_one, one_mul]
    rw [InformationTheory.channelMutualInfo_def, hq_ent, hcond, sub_div, div_self log_two_pos.ne',
      Real.logb]
  refine le_antisymm
    ((InformationTheory.hypergraphEntropy_le_of_faithful hW_star_faith).trans_eq
      (by rw [hmi_star])) ?_
  refine InformationTheory.le_hypergraphEntropy fun W hW ↦ ENNReal.ofReal_le_ofReal ?_
  let q := InformationTheory.channelOutputPMF u₃ W
  have hcond_bound :
      InformationTheory.pmfShannonEntropyReal (InformationTheory.channelJointPMF u₃ W) -
        InformationTheory.pmfShannonEntropyReal q ≤ Real.log 2 := by
    have hterm (S : ↥(InformationTheory.indepFinsets pairSummaryHypergraphFin3)) :
        (∑ x : Fin 3, Real.negMulLog ((u₃ x).toReal * (W x S).toReal)) ≤
          Real.negMulLog (q S).toReal + (q S).toReal * Real.log 2 := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q S)) with hq0 | hq_pos
      · have hx0 (x : Fin 3) : (u₃ x).toReal * (W x S).toReal = 0 :=
          le_antisymm ((single_toReal_mul_le_output u₃ W x S).trans_eq hq0.symm)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        simp [← hq0, hx0]
      · let r : Fin 3 → ℝ := fun x ↦ (u₃ x).toReal * (W x S).toReal / (q S).toReal
        have hsub_zero (x : Fin 3) (hxS : x ∉ S.1) : r x = 0 := by
          have hwx0 : W x S = 0 := by
            by_contra hne; exact hxS (hW x S (by rw [hu₃_apply]; simp) hne)
          simp [r, hwx0]
        have hr_tot : ∑ x : Fin 3, r x = 1 := by
          dsimp [r]
          rw [← Finset.sum_div, ← InformationTheory.toReal_channelOutputPMF_apply,
            div_self hq_pos.ne']
        have hr_sum : ∑ x ∈ S.1, r x = 1 :=
          (Finset.sum_subset (Finset.subset_univ S.1) fun x _ ↦ hsub_zero x).trans hr_tot
        have hjensen : ∑ x ∈ S.1, Real.negMulLog (r x) ≤ Real.log 2 := by
          have hS_pos : (0 : ℝ) < S.1.card :=
            Nat.cast_pos.mpr (mem_indepFinsets_pairSummaryFin3_iff.mp S.2).1.card_pos
          have hconc := Real.concaveOn_negMulLog.le_map_sum
            (t := S.1) (w := fun _ ↦ (S.1.card : ℝ)⁻¹) (p := r)
            (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, nsmul_eq_mul, hS_pos.ne'])
            fun x _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hq_pos.le
          have havg : ∑ x ∈ S.1, (S.1.card : ℝ)⁻¹ • r x = (S.1.card : ℝ)⁻¹ := by
            simp_rw [smul_eq_mul, ← Finset.mul_sum, hr_sum, mul_one]
          rw [havg] at hconc; simp_rw [smul_eq_mul, ← Finset.mul_sum] at hconc
          have hcard_mul : ∑ x ∈ S.1, Real.negMulLog (r x) ≤
              (S.1.card : ℝ) * Real.negMulLog ((S.1.card : ℝ)⁻¹) :=
            calc ∑ x ∈ S.1, Real.negMulLog (r x)
                = (S.1.card : ℝ) * ((S.1.card : ℝ)⁻¹ * ∑ x ∈ S.1, Real.negMulLog (r x)) := by
                  field_simp [hS_pos.ne']
              _ ≤ (S.1.card : ℝ) * Real.negMulLog ((S.1.card : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_left hconc hS_pos.le
          have hlogS : (S.1.card : ℝ) * Real.negMulLog ((S.1.card : ℝ)⁻¹) = Real.log S.1.card := by
            rw [Real.negMulLog_def]; dsimp only; rw [Real.log_inv]; field_simp [hS_pos.ne']
          exact hcard_mul.trans (hlogS ▸ Real.log_le_log hS_pos
            (Nat.cast_le.mpr (mem_indepFinsets_pairSummaryFin3_iff.mp S.2).2))
        have hsplit_S : ∑ x : Fin 3, Real.negMulLog ((u₃ x).toReal * (W x S).toReal) =
            Real.negMulLog (q S).toReal + (q S).toReal * ∑ x ∈ S.1, Real.negMulLog (r x) := by
          have hmul (x : Fin 3) : Real.negMulLog ((u₃ x).toReal * (W x S).toReal) =
              r x * Real.negMulLog (q S).toReal + (q S).toReal * Real.negMulLog (r x) := by
            rw [show (u₃ x).toReal * (W x S).toReal = (q S).toReal * r x from
              (mul_div_cancel₀ _ hq_pos.ne').symm, Real.negMulLog_mul]
          simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          have hsub_sum : ∑ x : Fin 3, Real.negMulLog (r x) = ∑ x ∈ S.1, Real.negMulLog (r x) :=
            (Finset.sum_subset (Finset.subset_univ S.1) fun x _ hx ↦ by simp [hsub_zero x hx]).symm
          rw [hr_tot, one_mul, hsub_sum]
        rw [hsplit_S]; exact add_le_add_right (mul_le_mul_of_nonneg_left hjensen hq_pos.le) _
    rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [InformationTheory.channelJointPMF_apply, ENNReal.toReal_mul]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun S _ ↦ hterm S
    rw [Finset.sum_add_distrib, ← InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_mul,
      q.sum_toReal_eq_one, one_mul] at hsum; linarith
  have hu₃_ent : InformationTheory.pmfShannonEntropyReal u₃ = Real.log 3 := by
    simpa using (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff u₃).mpr rfl
  have hmi_eq : Real.log 2 * InformationTheory.channelMutualInfo u₃ W =
      InformationTheory.pmfShannonEntropyReal u₃ + InformationTheory.pmfShannonEntropyReal q -
        InformationTheory.pmfShannonEntropyReal (InformationTheory.channelJointPMF u₃ W) := by
    rw [InformationTheory.channelMutualInfo_def, mul_div_cancel₀ _ log_two_pos.ne',
      InformationTheory.pmfShannonEntropyReal_channelJointPMF]; ring
  refine le_of_mul_le_mul_left ?_ log_two_pos
  calc Real.log 2 * (Real.logb 2 3 - 1)
      = Real.log 3 - Real.log 2 := by rw [Real.logb]; field_simp [log_two_pos.ne']
    _ ≤ Real.log 2 * InformationTheory.channelMutualInfo u₃ W := by rw [hmi_eq, hu₃_ent]; linarith

/-- **Toy strict zero-distortion gain from pair summaries**: on any 3-element vertex type `V`
equipped with `e : V ≃ Fin 3`, the pullback of `pairSummaryHypergraphFin3` under the uniform
distribution has hypergraph entropy `log₂ 3 - 1`, which is strictly below the Shannon entropy
`log₂ 3`. -/
theorem pairSummary_zero_distortion_gain_toy {V : Type*} [Fintype V] (e : V ≃ Fin 3) :
    InformationTheory.hypergraphEntropy
        (Hypergraph.pullbackHypergraph e pairSummaryHypergraphFin3)
        ((PMF.uniformFintype (Fin 3)).map e.symm) =
      ENNReal.ofReal (Real.logb 2 3 - 1) ∧
    InformationTheory.pmfEntropyBase 2 ((PMF.uniformFintype (Fin 3)).map e.symm) =
      Real.logb 2 3 ∧
    InformationTheory.hypergraphEntropy
        (Hypergraph.pullbackHypergraph e pairSummaryHypergraphFin3)
        ((PMF.uniformFintype (Fin 3)).map e.symm) <
      ENNReal.ofReal
        (InformationTheory.pmfEntropyBase 2 ((PMF.uniformFintype (Fin 3)).map e.symm)) := by
  have hMapComp : ((PMF.uniformFintype (Fin 3)).map e.symm).map e =
      PMF.uniformFintype (Fin 3) := by
    rw [PMF.map_comp, show e ∘ e.symm = id from funext e.apply_symm_apply, PMF.map_id]
  have hHyp : InformationTheory.hypergraphEntropy
      (Hypergraph.pullbackHypergraph e pairSummaryHypergraphFin3)
      ((PMF.uniformFintype (Fin 3)).map e.symm) =
      ENNReal.ofReal (Real.logb 2 3 - 1) := by
    rw [InformationTheory.hypergraphEntropy_pullbackHypergraph, hMapComp,
      pairSummaryHypergraphFin3_entropy]
  have hShan : InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype (Fin 3)).map e.symm) = Real.log 3 := by
    rw [InformationTheory.pmfShannonEntropyReal_map_of_injective _ e.symm.injective]
    simpa using (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
      (PMF.uniformFintype (Fin 3))).mpr rfl
  have hEnt : InformationTheory.pmfEntropyBase 2 ((PMF.uniformFintype (Fin 3)).map e.symm) =
      Real.logb 2 3 := by
    rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
      hShan, Nat.cast_ofNat, Real.logb]
  have hlog23 : 1 < Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.strictMonoOn_logb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hHyp, hEnt, ?_⟩
  rw [hHyp, hEnt]
  exact ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hlog23) |>.mpr (by linarith)

/-- Concrete 3-transition concurrent RCN on `P = Fin 1`, `T = Fin 3`, `B = Fin 3` with pairwise
distinct transitions statically concurrent and empty presets, inhibitor arcs, and sustained
causation. -/
def concNetFin3 : RcnNet (Fin 1) (Fin 3) (Fin 3) where
  pair := id
  pre _ := ∅
  inhib _ := ∅
  sust _ := ∅
  conc t := Finset.univ.erase t

private def concNetHasIn (T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))) (t : Fin 3) : Prop :=
  RcnAtom.in_ t ∈ T ∨
    (∃ u : Fin 3, t < u ∧ RcnAtom.summ t u ∈ T) ∨
    (∃ u : Fin 3, u < t ∧ RcnAtom.summ u t ∈ T)

private def concNetModel (T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))) :
    Set (RcnAtom (Fin 1) (Fin 3) (Fin 3)) := {a |
  match a with
  | .pair b t => b = t
  | .conc t u => t ≠ u
  | .in_ t => concNetHasIn T t
  | .summ t u => RcnAtom.summ t u ∈ T ∨ (t < u ∧ concNetHasIn T t ∧ concNetHasIn T u)
  | _ => False}

private lemma hornDerivable_concNetFin3_imp
    {T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))}
    (hT : T ⊆ sumAlphabet concNetFin3 Finset.univ)
    {a : RcnAtom (Fin 1) (Fin 3) (Fin 3)}
    (ha : @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      ((rcnRules (Fin 1) (Fin 3) (Fin 3) .causal ∪ summRules (Fin 1) (Fin 3) (Fin 3) :
        Finset (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3)))) :
        Set (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3))))
      ((rcnBackground concNetFin3 ∪ T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))) :
        Set (RcnAtom (Fin 1) (Fin 3) (Fin 3)))
      a) :
    a ∈ concNetModel T := by
  rw [hornDerivable_iff_forall_satisfiedBy] at ha
  refine ha (concNetModel T) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hxBg | hxT
    · rw [mem_rcnBackground_iff] at hxBg
      rcases hxBg with ⟨p, t, rfl, hp⟩ | ⟨p, t, rfl, hp⟩ | ⟨b, rfl⟩ |
        ⟨t, u, rfl, hu⟩ | ⟨t, u, rfl, hu⟩
      · simp [concNetFin3] at hp
      · simp [concNetFin3] at hp
      · rfl
      · simp [concNetFin3] at hu
      · simp only [concNetFin3, Finset.mem_erase, Finset.mem_univ, and_true] at hu
        exact hu.symm
    · rcases mem_sumAlphabet_iff.mp (hT hxT) with ⟨t, _, rfl⟩ | ⟨t, _, u, _, _, _, rfl⟩
      · exact Or.inl hxT
      · exact Or.inl hxT
  · intro r hr hprem
    rw [Finset.mem_coe, Finset.mem_union] at hr
    rcases hr with hrRcn | hrSumm
    · rw [rcnRules_causal] at hrRcn
      simp only [Finset.mem_union] at hrRcn
      rcases hrRcn with ((hr1 | hr2) | hrcc1) | hrcc2
      · rcases mem_r1Rules_iff.mp hr1 with ⟨p, t, t', rfl⟩ | ⟨t, t', rfl⟩ | ⟨t, u, t', rfl⟩
        · exact False.elim (hprem (by simp : (RcnAtom.pre p t : RcnAtom _ _ _) ∈ _))
        · exact False.elim (hprem (by simp : (RcnAtom.cause t t' : RcnAtom _ _ _) ∈ _))
        · exact False.elim (hprem (by simp : (RcnAtom.causeStar t u : RcnAtom _ _ _) ∈ _))
      · rcases mem_r2Rules_iff.mp hr2 with ⟨p, t, t', _, rfl⟩
        exact False.elim (hprem (by simp : (RcnAtom.pre p t : RcnAtom _ _ _) ∈ _))
      · rcases mem_cc1Rules_iff.mp hrcc1 with ⟨t, u, rfl⟩
        exact False.elim (hprem (by simp : (RcnAtom.causeStar u t : RcnAtom _ _ _) ∈ _))
      · rcases mem_cc2Rules_iff.mp hrcc2 with
          ⟨t, u, rfl⟩ | ⟨b, t, rfl⟩ | ⟨t, u, b₁, b₂, rfl⟩
        · exact False.elim (hprem (by simp : (RcnAtom.causeStar t u : RcnAtom _ _ _) ∈ _))
        · exact False.elim (hprem (by simp : (RcnAtom.nonMax t : RcnAtom _ _ _) ∈ _))
        · exact False.elim (hprem (by simp : (RcnAtom.causeStar t u : RcnAtom _ _ _) ∈ _))
    · rcases mem_summRules_iff.mp hrSumm with
        ⟨t, u, htu, rfl⟩ | ⟨t, u, htu, rfl⟩ | ⟨t, u, htu, rfl⟩
      · exact Or.inr ⟨htu,
          hprem (by simp : (RcnAtom.in_ t : RcnAtom _ _ _) ∈ _),
          hprem (by simp : (RcnAtom.in_ u : RcnAtom _ _ _) ∈ _)⟩
      · have hs : RcnAtom.summ t u ∈ concNetModel T :=
          hprem (by simp : (RcnAtom.summ t u : RcnAtom _ _ _) ∈ _)
        rcases hs with hsT | ⟨_, ht, _⟩
        · exact Or.inr (Or.inl ⟨u, htu, hsT⟩)
        · exact ht
      · have hs : RcnAtom.summ t u ∈ concNetModel T :=
          hprem (by simp : (RcnAtom.summ t u : RcnAtom _ _ _) ∈ _)
        rcases hs with hsT | ⟨_, _, hu⟩
        · exact Or.inr (Or.inr ⟨t, htu, hsT⟩)
        · exact hu

private lemma hornDerivable_concNetFin3_subset_base
    {T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))}
    (hT : T ⊆ sumAlphabet concNetFin3 Finset.univ)
    {a : RcnAtom (Fin 1) (Fin 3) (Fin 3)}
    (ha : @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      ((rcnRules (Fin 1) (Fin 3) (Fin 3) .causal ∪ summRules (Fin 1) (Fin 3) (Fin 3) :
        Finset (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3)))) :
        Set (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3))))
      ((rcnBackground concNetFin3 ∪ T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))) :
        Set (RcnAtom (Fin 1) (Fin 3) (Fin 3)))
      a) :
    @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      ((rcnRules (Fin 1) (Fin 3) (Fin 3) .causal ∪ summRules (Fin 1) (Fin 3) (Fin 3) :
        Finset (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3)))) :
        Set (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3))))
      ((rcnBackground concNetFin3 ∪
          rcnLogFactBase (P := Fin 1) (B := Fin 3) Finset.univ :
        Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))) :
        Set (RcnAtom (Fin 1) (Fin 3) (Fin 3)))
      a := by
  rw [hornDerivable_iff_forall_satisfiedBy] at ha ⊢
  intro I hSeed hSat
  refine ha I ?_ hSat
  intro x hx
  rw [Finset.mem_coe, Finset.mem_union] at hx
  rcases hx with hxBg | hxT
  · exact hSeed (Finset.mem_coe.mpr (Finset.mem_union_left _ hxBg))
  · rcases mem_sumAlphabet_iff.mp (hT hxT) with ⟨t, _, rfl⟩ | ⟨t, _, u, _, htu, hconc, rfl⟩
    · exact hSeed (Finset.mem_coe.mpr (Finset.mem_union_right _
        (in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ t))))
    · refine hSat ⟨{RcnAtom.in_ t, RcnAtom.in_ u, RcnAtom.conc t u}, RcnAtom.summ t u⟩
        (Finset.mem_coe.mpr (Finset.mem_union_right _
          (mem_summRules_iff.mpr (Or.inl ⟨t, u, htu, rfl⟩)))) ?_
      intro p hp; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hSeed (Finset.mem_coe.mpr (Finset.mem_union_right _
          (in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ t))))
      · exact hSeed (Finset.mem_coe.mpr (Finset.mem_union_right _
          (in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ u))))
      · exact hSeed (Finset.mem_coe.mpr (Finset.mem_union_left _
          (mem_rcnBackground_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, u, rfl, hconc⟩)))))))

private lemma hornDerivable_concNetFin3_of_hasIn
    {T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))}
    (hAll : ∀ t : Fin 3, concNetHasIn T t)
    {a : RcnAtom (Fin 1) (Fin 3) (Fin 3)}
    (ha : @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      ((rcnRules (Fin 1) (Fin 3) (Fin 3) .causal ∪ summRules (Fin 1) (Fin 3) (Fin 3) :
        Finset (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3)))) :
        Set (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3))))
      ((rcnBackground concNetFin3 ∪
          rcnLogFactBase (P := Fin 1) (B := Fin 3) Finset.univ :
        Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))) :
        Set (RcnAtom (Fin 1) (Fin 3) (Fin 3)))
      a) :
    @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      ((rcnRules (Fin 1) (Fin 3) (Fin 3) .causal ∪ summRules (Fin 1) (Fin 3) (Fin 3) :
        Finset (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3)))) :
        Set (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3))))
      ((rcnBackground concNetFin3 ∪ T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))) :
        Set (RcnAtom (Fin 1) (Fin 3) (Fin 3)))
      a := by
  rw [hornDerivable_iff_forall_satisfiedBy] at ha ⊢
  intro I hSeed hSat
  refine ha I ?_ hSat
  intro x hx
  rw [Finset.mem_coe, Finset.mem_union] at hx
  rcases hx with hxBg | hxS₀
  · exact hSeed (Finset.mem_coe.mpr (Finset.mem_union_left _ hxBg))
  · rcases mem_rcnLogFactBase_iff.mp hxS₀ with ⟨t, _, rfl⟩
    rcases hAll t with ht | ⟨u, htu, hmem⟩ | ⟨u, hut, hmem⟩
    · exact hSeed (Finset.mem_coe.mpr (Finset.mem_union_right _ ht))
    · have hsumm : RcnAtom.summ t u ∈ I :=
        hSeed (Finset.mem_coe.mpr (Finset.mem_union_right _ hmem))
      exact hSat ⟨{RcnAtom.summ t u}, RcnAtom.in_ t⟩
        (Finset.mem_coe.mpr (Finset.mem_union_right _
          (mem_summRules_iff.mpr (Or.inr (Or.inl ⟨t, u, htu, rfl⟩)))))
        (fun p hp ↦ by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp; exact hp ▸ hsumm)
    · have hsumm : RcnAtom.summ u t ∈ I :=
        hSeed (Finset.mem_coe.mpr (Finset.mem_union_right _ hmem))
      exact hSat ⟨{RcnAtom.summ u t}, RcnAtom.in_ t⟩
        (Finset.mem_coe.mpr (Finset.mem_union_right _
          (mem_summRules_iff.mpr (Or.inr (Or.inr ⟨u, t, hut, rfl⟩)))))
        (fun p hp ↦ by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp; exact hp ▸ hsumm)

private lemma concNetFin3_closure_eq_iff
    {T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))}
    (hT : T ⊆ sumAlphabet concNetFin3 Finset.univ) :
    rcnSummClosure concNetFin3 .causal T =
        rcnSummClosure concNetFin3 .causal (rcnLogFactBase Finset.univ) ↔
      ∀ t : Fin 3, concNetHasIn T t := by
  constructor
  · intro hEq t
    refine hornDerivable_concNetFin3_imp (a := RcnAtom.in_ t) hT ?_
    rw [← mem_hornClosure_iff_hornDerivable, ← rcnSummClosure_apply, hEq,
      rcnSummClosure_apply, mem_hornClosure_iff_hornDerivable]
    exact HornDerivable.base (Finset.mem_coe.mpr (Finset.mem_union_right _
      (in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ t))))
  · intro hAll
    ext a
    rw [rcnSummClosure_apply, rcnSummClosure_apply,
      mem_hornClosure_iff_hornDerivable, mem_hornClosure_iff_hornDerivable]
    exact ⟨hornDerivable_concNetFin3_subset_base hT, hornDerivable_concNetFin3_of_hasIn hAll⟩

private lemma concNetFin3_finset_erase_congr
    (d₁ d₂ : DecidableEq (RcnAtom (Fin 1) (Fin 3) (Fin 3)))
    (S : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3))) (x : RcnAtom (Fin 1) (Fin 3) (Fin 3)) :
    @Finset.erase _ d₁ S x = @Finset.erase _ d₂ S x := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma concNetFin3_semanticCore :
    semanticCore (rcnSummClosure concNetFin3 .causal) (rcnLogFactBase Finset.univ) =
      rcnLogFactBase (P := Fin 1) (B := Fin 3) Finset.univ := by
  refine Finset.Subset.antisymm (semanticCore_subset (rcnSummClosure concNetFin3 .causal) _) ?_
  intro a ha
  rcases mem_rcnLogFactBase_iff.mp ha with ⟨t, _, rfl⟩
  have hT : (rcnLogFactBase (P := Fin 1) (B := Fin 3) Finset.univ).erase (RcnAtom.in_ t) ⊆
      sumAlphabet concNetFin3 Finset.univ :=
    (Finset.erase_subset _ _).trans (rcnLogFactBase_subset_sumAlphabet concNetFin3 Finset.univ)
  have hnot :
      RcnAtom.in_ t ∉
        rcnSummClosure concNetFin3 .causal
          ((rcnLogFactBase (P := Fin 1) (B := Fin 3) Finset.univ).erase (RcnAtom.in_ t)) := by
    rw [rcnSummClosure_apply, mem_hornClosure_iff_hornDerivable]
    intro hmem
    have hHas := hornDerivable_concNetFin3_imp hT hmem
    rcases hHas with ht | ⟨u, _, hsumm⟩ | ⟨u, _, hsumm⟩
    · exact (Finset.mem_erase.mp ht).1 rfl
    · rcases mem_rcnLogFactBase_iff.mp (Finset.erase_subset _ _ hsumm) with ⟨_, _, hEq⟩; cases hEq
    · rcases mem_rcnLogFactBase_iff.mp (Finset.erase_subset _ _ hsumm) with ⟨_, _, hEq⟩; cases hEq
  refine mem_semanticCore_of_notMem_closure_erase (rcnSummClosure concNetFin3 .causal) ha ?_
  rw [concNetFin3_finset_erase_congr _ (@instDecidableEqRcnAtom (Fin 1) (Fin 3) (Fin 3) _ _ _)]
  exact hnot

private lemma concNetFin3_semanticDist_zero_iff
    (a : ↥(semanticCore (rcnSummClosure concNetFin3 .causal) (rcnLogFactBase Finset.univ)))
    (t : Fin 3) (ha : a.1 = RcnAtom.in_ t)
    (s' : ↥(sumAlphabet concNetFin3 Finset.univ)) :
    semanticDist (rcnSummClosure concNetFin3 .causal) (rcnLogFactBase Finset.univ)
        ⟨a.1, semanticCore_subset (rcnSummClosure concNetFin3 .causal) _ a.2⟩ s' = 0 ↔
      s'.1 = RcnAtom.in_ t ∨
        (∃ u : Fin 3, t < u ∧ s'.1 = RcnAtom.summ t u) ∨
        (∃ u : Fin 3, u < t ∧ s'.1 = RcnAtom.summ u t) := by
  let S₀ : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3)) := rcnLogFactBase Finset.univ
  let T : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3)) := editReplace S₀ (RcnAtom.in_ t) s'.1
  have hT : T ⊆ sumAlphabet concNetFin3 Finset.univ := by
    intro x hx; rw [mem_editReplace_iff] at hx
    rcases hx with rfl | ⟨_, hxS⟩
    · exact s'.2
    · exact rcnLogFactBase_subset_sumAlphabet concNetFin3 Finset.univ hxS
  rw [semanticDist_eq_zero_iff]
  change (rcnSummClosure concNetFin3 .causal) S₀ =
    (rcnSummClosure concNetFin3 .causal) (editReplace S₀ a.1 s'.1) ↔ _
  rw [ha, eq_comm]
  change (rcnSummClosure concNetFin3 .causal) T = (rcnSummClosure concNetFin3 .causal) S₀ ↔ _
  rw [concNetFin3_closure_eq_iff hT]
  constructor
  · intro hAll
    rcases hAll t with ht | ⟨u, htu, hsumm⟩ | ⟨u, hut, hsumm⟩
    · rw [mem_editReplace_iff] at ht
      rcases ht with hEq | ⟨hne, _⟩
      · exact Or.inl hEq.symm
      · exact absurd rfl hne
    · rw [mem_editReplace_iff] at hsumm
      rcases hsumm with hEq | ⟨_, hS₀⟩
      · exact Or.inr (Or.inl ⟨u, htu, hEq.symm⟩)
      · rcases mem_rcnLogFactBase_iff.mp hS₀ with ⟨_, _, hEq⟩; cases hEq
    · rw [mem_editReplace_iff] at hsumm
      rcases hsumm with hEq | ⟨_, hS₀⟩
      · exact Or.inr (Or.inr ⟨u, hut, hEq.symm⟩)
      · rcases mem_rcnLogFactBase_iff.mp hS₀ with ⟨_, _, hEq⟩; cases hEq
  · intro hs' x
    by_cases hxt : x = t
    · subst hxt
      rcases hs' with hEq | ⟨u, htu, hEq⟩ | ⟨u, hut, hEq⟩
      · exact Or.inl (mem_editReplace_iff.mpr (Or.inl hEq.symm))
      · exact Or.inr (Or.inl ⟨u, htu, mem_editReplace_iff.mpr (Or.inl hEq.symm)⟩)
      · exact Or.inr (Or.inr ⟨u, hut, mem_editReplace_iff.mpr (Or.inl hEq.symm)⟩)
    · exact Or.inl (mem_editReplace_iff.mpr
        (Or.inr ⟨fun h ↦ hxt (RcnAtom.in_.inj h),
          in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ x)⟩))

/-- **Concrete RCN pair-summary witness on `concNetFin3`**: on the 3-transition concurrent net
`concNetFin3` under `rcnSummClosure concNetFin3 .causal` and `sumAlphabet concNetFin3 Finset.univ`:
1. `sumAlphabet concNetFin3 Finset.univ` is admissible.
2. The deletion-scan core equals the full log `rcnLogFactBase Finset.univ`.
3. `semanticRateDistortion P₀ cn hatS 0 = ENNReal.ofReal (Real.logb 2 3 - 1)`, achieving a strict
   rate reduction `0 < R_sem(0) < ENNReal.ofReal (pmfEntropyBase 2 P₀)`. -/
theorem concNetFin3_pair_summary_witness :
    let X : Finset (Fin 3) := Finset.univ
    let S₀ : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3)) := rcnLogFactBase X
    let P₀ : PMF ↥S₀ := @PMF.uniformFintype ↥S₀ _
      ⟨⟨RcnAtom.in_ 0, in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ 0)⟩⟩
    let hatS : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3)) := sumAlphabet concNetFin3 X
    let cn := rcnSummClosure concNetFin3 .causal
    IsAdmissible cn S₀ hatS ∧
      semanticCore cn S₀ = S₀ ∧
      semanticRateDistortion P₀ cn hatS 0 = ENNReal.ofReal (Real.logb 2 3 - 1) ∧
      0 < semanticRateDistortion P₀ cn hatS 0 ∧
      semanticRateDistortion P₀ cn hatS 0 <
        ENNReal.ofReal (InformationTheory.pmfEntropyBase 2 P₀) := by
  dsimp only
  let X : Finset (Fin 3) := Finset.univ
  let S₀ : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3)) := rcnLogFactBase X
  let _ : Nonempty ↥S₀ := ⟨⟨RcnAtom.in_ 0, in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ 0)⟩⟩
  let P₀ : PMF ↥S₀ := PMF.uniformFintype ↥S₀
  let hatS : Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3)) := sumAlphabet concNetFin3 X
  let cn := rcnSummClosure concNetFin3 .causal
  have hAdm : IsAdmissible cn S₀ hatS :=
    isAdmissible_sumAlphabet concNetFin3 .causal Finset.univ_nonempty
  have hCore : semanticCore cn S₀ = S₀ := concNetFin3_semanticCore
  have hCoreSubset : coreSubset cn S₀ = Finset.univ := by
    ext a; simp only [mem_coreSubset_iff, hCore, Finset.mem_univ, iff_true]; exact a.2
  have hMass : coreMass P₀ cn = 1 := by
    rw [coreMass_def, hCoreSubset]; exact (tsum_fintype _).symm.trans P₀.tsum_coe
  have hPA : coreMass P₀ cn ≠ 0 := by rw [hMass]; exact one_ne_zero
  have hCoreMem : ∀ a : ↥(semanticCore cn S₀), a.1 ∈ S₀ := fun a ↦ by simpa [hCore] using a.2
  let e : ↥(semanticCore cn S₀) ≃ Fin 3 :=
    { toFun := fun a ↦ Classical.choose (mem_rcnLogFactBase_iff.mp (hCoreMem a))
      invFun := fun t ↦ ⟨RcnAtom.in_ t, by
        rw [hCore]; exact in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ t)⟩
      left_inv := fun a ↦ Subtype.ext
        (Classical.choose_spec (mem_rcnLogFactBase_iff.mp (hCoreMem a))).2.symm
      right_inv := fun t ↦ by
        let y : ↥(semanticCore cn S₀) := ⟨RcnAtom.in_ t, by
          rw [hCore]; exact in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ t)⟩
        exact (RcnAtom.in_.inj
          (Classical.choose_spec (mem_rcnLogFactBase_iff.mp (hCoreMem y))).2).symm }
  have he_apply : ∀ a : ↥(semanticCore cn S₀), a.1 = RcnAtom.in_ (e a) := fun a ↦
    (Classical.choose_spec (mem_rcnLogFactBase_iff.mp (hCoreMem a))).2
  have hcardS₀ : Fintype.card ↥S₀ = 3 := by
    rw [Fintype.card_coe]
    have hEq : S₀ = Finset.univ.image RcnAtom.in_ := rfl
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ RcnAtom.in_.inj h), Finset.card_univ,
      Fintype.card_fin]
  have hCoreDist : coreDist P₀ cn hPA = (PMF.uniformFintype (Fin 3)).map e.symm := by
    ext a
    rw [coreDist_apply, hMass, div_one, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e a)]
    · rw [Equiv.symm_apply_apply]; dsimp only [P₀]; simp [PMF.uniformFintype_apply, hcardS₀]
    · intro t _ hne; exact ite_eq_right (fun heq ↦ False.elim (hne (e.symm_apply_eq.mp heq.symm)))
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hHypEq :
      semanticConfusabilityHypergraph cn S₀ hatS =
        Hypergraph.pullbackHypergraph e pairSummaryHypergraphFin3 := by
    have hE : E(pairSummaryHypergraphFin3) = {Set.univ} := rfl
    ext v
    · simp [semanticConfusabilityHypergraph_def]
    · simp only [semanticConfusabilityHypergraph_def, mem_zeroDistHypergraph_edgeSet_iff,
        Hypergraph.mem_pullbackHypergraph_edgeSet_iff, hE, Set.mem_singleton_iff]
      constructor
      · intro hNo; ext t; simp only [Set.mem_image, Set.mem_univ, iff_true]
        by_contra hnot; refine hNo ?_
        have hfin : ∀ t₀ : Fin 3,
            ∃ s' : ↥hatS, ∀ t' : Fin 3, t' ≠ t₀ →
              s'.1 = RcnAtom.in_ t' ∨
                (∃ u : Fin 3, t' < u ∧ s'.1 = RcnAtom.summ t' u) ∨
                (∃ u : Fin 3, u < t' ∧ s'.1 = RcnAtom.summ u t') := by
          intro t₀; fin_cases t₀
          · refine ⟨⟨RcnAtom.summ 1 2, mem_sumAlphabet_iff.mpr
              (Or.inr ⟨1, Finset.mem_univ _, 2, Finset.mem_univ _, by decide,
                by simp [concNetFin3], rfl⟩)⟩, fun t' ht' ↦ ?_⟩
            fin_cases t'
            · exact absurd rfl ht'
            · exact Or.inr (Or.inl ⟨2, by decide, rfl⟩)
            · exact Or.inr (Or.inr ⟨1, by decide, rfl⟩)
          · refine ⟨⟨RcnAtom.summ 0 2, mem_sumAlphabet_iff.mpr
              (Or.inr ⟨0, Finset.mem_univ _, 2, Finset.mem_univ _, by decide,
                by simp [concNetFin3], rfl⟩)⟩, fun t' ht' ↦ ?_⟩
            fin_cases t'
            · exact Or.inr (Or.inl ⟨2, by decide, rfl⟩)
            · exact absurd rfl ht'
            · exact Or.inr (Or.inr ⟨0, by decide, rfl⟩)
          · refine ⟨⟨RcnAtom.summ 0 1, mem_sumAlphabet_iff.mpr
              (Or.inr ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide,
                by simp [concNetFin3], rfl⟩)⟩, fun t' ht' ↦ ?_⟩
            fin_cases t'
            · exact Or.inr (Or.inl ⟨1, by decide, rfl⟩)
            · exact Or.inr (Or.inr ⟨0, by decide, rfl⟩)
            · exact absurd rfl ht'
        obtain ⟨s', hs'⟩ := hfin t
        refine ⟨s', fun a haE ↦ ?_⟩
        have hne : e a ≠ t := fun hEq ↦ hnot ⟨a, haE, hEq⟩
        exact (concNetFin3_semanticDist_zero_iff a (e a) (he_apply a) s').mpr (hs' (e a) hne)
      · intro hUniv ⟨s', hs'⟩
        have hAll : ∀ t : Fin 3,
            s'.1 = RcnAtom.in_ t ∨
              (∃ u : Fin 3, t < u ∧ s'.1 = RcnAtom.summ t u) ∨
              (∃ u : Fin 3, u < t ∧ s'.1 = RcnAtom.summ u t) := by
          intro t
          have htImg : t ∈ e '' v := by rw [hUniv]; exact Set.mem_univ t
          rcases htImg with ⟨a, haE, rfl⟩
          exact (concNetFin3_semanticDist_zero_iff a (e a) (he_apply a) s').mp (hs' a haE)
        rcases mem_sumAlphabet_iff.mp s'.2 with ⟨v', _, hv⟩ | ⟨u, _, v', _, huv, _, huvEq⟩
        · fin_cases v'
          · rcases hAll 1 with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [hv] at h <;> cases h
          · rcases hAll 0 with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [hv] at h <;> cases h
          · rcases hAll 0 with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [hv] at h <;> cases h
        · fin_cases u <;> fin_cases v'
          all_goals try exact absurd huv (by decide)
          · rcases hAll 2 with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [huvEq] at h <;> cases h
          · rcases hAll 1 with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [huvEq] at h <;> cases h
          · rcases hAll 0 with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [huvEq] at h <;> cases h
  have hZeroLaw :
      semanticRateDistortion P₀ cn hatS 0 =
        coreMass P₀ cn *
          InformationTheory.hypergraphEntropy (semanticConfusabilityHypergraph cn S₀ hatS)
            (coreDist P₀ cn hPA) := by
    have hz := semanticRateDistortion_zero P₀ cn hatS hAdm
    simp only [hPA, ↓reduceDIte] at hz; convert hz
  have hToy := pairSummary_zero_distortion_gain_toy e
  have hRsem : semanticRateDistortion P₀ cn hatS 0 = ENNReal.ofReal (Real.logb 2 3 - 1) := by
    rw [hZeroLaw, hMass, one_mul, hHypEq, hCoreDist, hToy.1]
  have hEntP₀ : InformationTheory.pmfEntropyBase 2 P₀ = Real.logb 2 3 := by
    have hshan : InformationTheory.pmfShannonEntropyReal P₀ = Real.log 3 := by
      have h := (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff P₀).mpr rfl
      rwa [hcardS₀, Nat.cast_ofNat] at h
    rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
      hshan, Nat.cast_ofNat, Real.logb]
  have hlog23 : 1 < Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.strictMonoOn_logb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hAdm, hCore, hRsem, ?_, ?_⟩
  · rw [hRsem]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlog23)
  · rw [hRsem, hEntP₀]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hlog23) |>.mpr (by linarith)

end PairSummaryGain

/-! ### 3. Finite-Alphabet Computability via Lagrangian Duality and Blahut--Arimoto -/

section FiniteComputability

/-- **Finite-alphabet Blahut--Arimoto computability of core semantic rate--distortion**: under
admissibility and nonzero core mass, `semanticCoreRateDistortion` satisfies strong Lagrangian
duality whenever a distortion threshold `δ` is feasible, and the Blahut--Arimoto sequence converges
globally at rate `log₂ |hatS| / (N + 1)` to `rdDualInf` for every `β : ℝ`. -/
theorem finite_alphabet_core_rateDistortion_blahutArimoto
    {𝕊 : Type*} [LinearOrder 𝕊] {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (hatS : Finset 𝕊)
    (hAdm : IsAdmissible cn S₀ hatS) (hPA : coreMass P₀ cn ≠ 0) :
    let _instNe : Nonempty ↥hatS := let ⟨s₀, hs₀⟩ := hAdm.1; ⟨⟨s₀, hs₀⟩⟩
    let pA := coreDist P₀ cn hPA
    let dA : ↥(semanticCore cn S₀) → ↥hatS → ℝ :=
      fun a s' ↦ semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s'
    (∀ δ : ℝ,
      (∃ W : InformationTheory.DiscreteChannel ↥(semanticCore cn S₀) ↥hatS,
        InformationTheory.expectedDistortion pA W dA ≤ δ) →
      (semanticCoreRateDistortion P₀ cn hatS hPA δ).toReal =
        sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧
          v = (InformationTheory.rdDualInf pA dA (β * Real.log 2) -
            (β * Real.log 2) * δ) / Real.log 2}) ∧
    (∀ (β : ℝ) (N : ℕ),
      let W := InformationTheory.blahutArimotoIter pA dA β
        (fun _ ↦ PMF.uniformFintype ↥hatS) (N + 1)
      0 ≤ (InformationTheory.rdLagrangian pA dA β W -
          InformationTheory.rdDualInf pA dA β) / Real.log 2 ∧
        (InformationTheory.rdLagrangian pA dA β W -
          InformationTheory.rdDualInf pA dA β) / Real.log 2 ≤
          Real.logb 2 hatS.card / ((N : ℝ) + 1)) ∧
    (∀ β : ℝ,
      Filter.Tendsto
        (fun N ↦ InformationTheory.rdLagrangian pA dA β
          (InformationTheory.blahutArimotoIter pA dA β
            (fun _ ↦ PMF.uniformFintype ↥hatS) N))
        Filter.atTop (nhds (InformationTheory.rdDualInf pA dA β))) := by
  dsimp only
  let _ : Nonempty ↥hatS := let ⟨s₀, hs₀⟩ := hAdm.1; ⟨⟨s₀, hs₀⟩⟩
  let pA := coreDist P₀ cn hPA
  let dA : ↥(semanticCore cn S₀) → ↥hatS → ℝ :=
    fun a s' ↦ semanticDist cn S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s'
  refine ⟨fun δ hfeas ↦ ?_, fun β N ↦ ?_, fun β ↦ ?_⟩
  · rw [semanticCoreRateDistortion_def]
    exact InformationTheory.toReal_erateDistortion_eq_iSup_dual hfeas
  · have hba := InformationTheory.blahutArimoto_lagrangian_bound_base_two pA dA β N
    rwa [Fintype.card_coe] at hba
  · exact InformationTheory.tendsto_rdLagrangian_blahutArimotoIter pA dA β

/-- **Finite-alphabet Blahut--Arimoto computability of core rollback-task rate--distortion**: under
admissibility and nonzero core mass, `rbCoreRateDistortion` satisfies strong Lagrangian duality
whenever a loss threshold `λ` is feasible, and the Blahut--Arimoto sequence converges globally at
rate `log₂ |hatS| / (N + 1)` to `rdDualInf` for every `β : ℝ`. -/
theorem finite_alphabet_rbCore_rateDistortion_blahutArimoto
    {𝕊 : Type*} [LinearOrder 𝕊] {S₀ : Finset 𝕊} (P₀ : PMF ↥S₀)
    (cn : ClosureOperator (Finset 𝕊)) (Qrb hatS : Finset 𝕊)
    (hAdm : IsAdmissible cn S₀ hatS) (hPA : coreMass P₀ cn ≠ 0) :
    let _instNe : Nonempty ↥hatS := let ⟨s₀, hs₀⟩ := hAdm.1; ⟨⟨s₀, hs₀⟩⟩
    let pA := coreDist P₀ cn hPA
    let dA : ↥(semanticCore cn S₀) → ↥hatS → ℝ :=
      fun a s' ↦ rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s'
    (∀ lam : ℝ,
      (∃ W : InformationTheory.DiscreteChannel ↥(semanticCore cn S₀) ↥hatS,
        InformationTheory.expectedDistortion pA W dA ≤ lam) →
      (rbCoreRateDistortion P₀ cn Qrb hatS hPA lam).toReal =
        sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧
          v = (InformationTheory.rdDualInf pA dA (β * Real.log 2) -
            (β * Real.log 2) * lam) / Real.log 2}) ∧
    (∀ (β : ℝ) (N : ℕ),
      let W := InformationTheory.blahutArimotoIter pA dA β
        (fun _ ↦ PMF.uniformFintype ↥hatS) (N + 1)
      0 ≤ (InformationTheory.rdLagrangian pA dA β W -
          InformationTheory.rdDualInf pA dA β) / Real.log 2 ∧
        (InformationTheory.rdLagrangian pA dA β W -
          InformationTheory.rdDualInf pA dA β) / Real.log 2 ≤
          Real.logb 2 hatS.card / ((N : ℝ) + 1)) ∧
    (∀ β : ℝ,
      Filter.Tendsto
        (fun N ↦ InformationTheory.rdLagrangian pA dA β
          (InformationTheory.blahutArimotoIter pA dA β
            (fun _ ↦ PMF.uniformFintype ↥hatS) N))
        Filter.atTop (nhds (InformationTheory.rdDualInf pA dA β))) := by
  dsimp only
  let _ : Nonempty ↥hatS := let ⟨s₀, hs₀⟩ := hAdm.1; ⟨⟨s₀, hs₀⟩⟩
  let pA := coreDist P₀ cn hPA
  let dA : ↥(semanticCore cn S₀) → ↥hatS → ℝ :=
    fun a s' ↦ rbTaskLoss cn Qrb S₀ ⟨a.1, semanticCore_subset cn S₀ a.2⟩ s'
  refine ⟨fun lam hfeas ↦ ?_, fun β N ↦ ?_, fun β ↦ ?_⟩
  · rw [rbCoreRateDistortion_def]
    exact InformationTheory.toReal_erateDistortion_eq_iSup_dual hfeas
  · have hba := InformationTheory.blahutArimoto_lagrangian_bound_base_two pA dA β N
    rwa [Fintype.card_coe] at hba
  · exact InformationTheory.tendsto_rdLagrangian_blahutArimotoIter pA dA β

end FiniteComputability

end Papers.arxiv_2606_16592

end
