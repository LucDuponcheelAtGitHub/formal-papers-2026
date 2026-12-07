module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "The Value of a Prompt: An
   LLM-Relative Kolmogorov-Complexity Approach", arXiv:2608.16438 (v2),
   https://arxiv.org/abs/2608.16438v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_16438.ThinkingDefs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Prompt Value and Token-Equivalent Reproduction Cost

This module formalizes Section 5 (`\label{sec:tokencost}`, lines 1269–1476) of Rafael Pass,
*"The Value of a Prompt: An LLM-Relative Kolmogorov-Complexity Approach"* (`arXiv:2608.16438v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16438.firstSuccessAttempt`, `ThinkingLLM.reproductionMeasure`,
  `ThinkingLLM.tokenCost`, `ThinkingLLM.bestPrefixTokenCost`: canonical i.i.d. infinite-product
  reproduction experiment (`Measure.infinitePi`), 1-indexed first-success stopping attempt `N`,
  token-equivalent reproduction cost `\TC_y(z; H) = \E[N · κ(|H|)]`, and best-prefix reproduction
  cost `\TC^*_y(z; H)`.
* `Papers.arxiv_2608_16438.ThinkingLLM.reproductionMeasure_firstSuccessAttempt_eq_coe_succ`,
  `ThinkingLLM.lintegral_firstSuccessAttempt`, `ThinkingLLM.thm_bill_tokenCost`: geometric law of
  `N` under `reproductionMeasure` and exact closed-form reproduction bill
  `\TC_y(z; H) = κ(|H|) / G_y(z | H)`.
* `Papers.arxiv_2608_16438.ThinkingLLM.prop_kttc`: exact correspondence
  `2^{\widetilde{Kt}^\kappa_M(z | y; H)} = \TC^*_y(z; H)`.
* `Papers.arxiv_2608_16438.ThinkingLLM.thm_pktcost`, `ThinkingLLM.thm_pktcost_ratio`:
  `2^{\pKtt^\kappa_{M,\delta}(z | y)} = \med_\delta[\TC^*_y(z; H^y)]` and prompt-value typical
  cost ratio.
* `Papers.arxiv_2608_16438.CostAggregator`, `levinCostAggregator`,
  `ThinkingLLM.generalizedAprioriKt`, `hybridExpectedCost`, `hybridCostAggregator`,
  `ThinkingLLM.lintegral_hybridReplayCost`: general cost aggregators `\widetilde{Kt}^{F,\kappa}_M`,
  finite-truncation reduction, Levin aggregator recovery, and Footnote 7 hybrid generation/prefill
  replay cost.

## Source correspondence

* `prompt_value_final.tex`, Definition `\label{def:tc}` (lines 1283–1304).
* `prompt_value_final.tex`, Theorem `\label{thm:bill}` (lines 1305–1329).
* `prompt_value_final.tex`, Proposition `\label{prop:kttc}` and `\label{eq:kttc}`
  (lines 1331–1354).
* `prompt_value_final.tex`, Theorem `\label{thm:pktcost}` (lines 1356–1403).
* `prompt_value_final.tex`, General cost aggregators and Footnote 7 (lines 1409–1476).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. First-Success Stopping Attempt and Reproduction Experiment -/

/-- The 1-indexed first-success attempt `N ∈ {1, 2, …} ∪ {⊤}` in an infinite
sequence `ω : ℕ → List Sigma` of output-stage attempts: the smallest `n + 1` with `ω n = z`, or
`⊤` if no attempt outputs `z`. -/
noncomputable def firstSuccessAttempt {Sigma : Type*} (z : List Sigma)
    (ω : ℕ → List Sigma) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = ((n + 1 : ℕ) : ℕ∞) ∧ ω n = z}

theorem firstSuccessAttempt_def {Sigma : Type*} (z : List Sigma) (ω : ℕ → List Sigma) :
    firstSuccessAttempt z ω = sInf {k : ℕ∞ | ∃ n : ℕ, k = ((n + 1 : ℕ) : ℕ∞) ∧ ω n = z} := by
  rfl

theorem one_le_firstSuccessAttempt {Sigma : Type*} (z : List Sigma) (ω : ℕ → List Sigma) :
    1 ≤ firstSuccessAttempt z ω := by
  rw [firstSuccessAttempt_def]
  refine le_sInf ?_
  rintro _ ⟨n, rfl, -⟩
  exact_mod_cast Nat.succ_pos n

theorem firstSuccessAttempt_ne_zero {Sigma : Type*} (z : List Sigma) (ω : ℕ → List Sigma) :
    firstSuccessAttempt z ω ≠ 0 :=
  ne_of_gt ( zero_lt_one.trans_le (one_le_firstSuccessAttempt z ω) )

theorem firstSuccessAttempt_eq_top_iff {Sigma : Type*} {z : List Sigma} {ω : ℕ → List Sigma} :
    firstSuccessAttempt z ω = ⊤ ↔ ∀ n : ℕ, ω n ≠ z := by
  rw [firstSuccessAttempt_def, sInf_eq_top]
  constructor
  · intro h n hn
    exact ENat.natCast_ne_top (n + 1) (h ((n + 1 : ℕ) : ℕ∞) ⟨n, rfl, hn⟩)
  · rintro h _ ⟨n, rfl, hn⟩
    exact (h n hn).elim

theorem firstSuccessAttempt_ne_top_iff {Sigma : Type*} {z : List Sigma} {ω : ℕ → List Sigma} :
    firstSuccessAttempt z ω ≠ ⊤ ↔ ∃ n : ℕ, ω n = z := by
  rw [Ne, firstSuccessAttempt_eq_top_iff]
  push Not
  rfl

theorem firstSuccessAttempt_eq_coe_succ_iff {Sigma : Type*} {z : List Sigma}
    {ω : ℕ → List Sigma} {n : ℕ} :
    firstSuccessAttempt z ω = ((n + 1 : ℕ) : ℕ∞) ↔ ω n = z ∧ ∀ j < n, ω j ≠ z := by
  classical
  constructor
  · intro h
    have hne : firstSuccessAttempt z ω ≠ ⊤ := by
      rw [h]
      exact ENat.natCast_ne_top (n + 1)
    obtain ⟨k, hk⟩ := firstSuccessAttempt_ne_top_iff.mp hne
    let m := Nat.find (⟨k, hk⟩ : ∃ j, ω j = z)
    have hm_eq : ω m = z := Nat.find_spec (⟨k, hk⟩ : ∃ j, ω j = z)
    have hm_min : ∀ j < m, ω j ≠ z :=
      fun j hj ↦ Nat.find_min (⟨k, hk⟩ : ∃ j, ω j = z) hj
    have hle : firstSuccessAttempt z ω ≤ ((m + 1 : ℕ) : ℕ∞) := by
      rw [firstSuccessAttempt_def]
      exact sInf_le ⟨m, rfl, hm_eq⟩
    have hge : ((m + 1 : ℕ) : ℕ∞) ≤ firstSuccessAttempt z ω := by
      rw [firstSuccessAttempt_def]
      refine le_sInf ?_
      rintro _ ⟨j, rfl, hj⟩
      have hmj : m ≤ j := Nat.find_min' (⟨k, hk⟩ : ∃ j, ω j = z) hj
      exact_mod_cast Nat.add_le_add_right hmj 1
    have hmn1 : m + 1 = n + 1 :=
      ENat.natCast_inj.mp (le_antisymm (hge.trans_eq h) (h ▸ hle))
    have hmn : m = n := Nat.succ.inj hmn1
    subst hmn
    exact ⟨hm_eq, hm_min⟩
  · rintro ⟨hn, hlt⟩
    rw [firstSuccessAttempt_def]
    apply le_antisymm
    · exact sInf_le ⟨n, rfl, hn⟩
    · refine le_sInf ?_
      rintro _ ⟨j, rfl, hj⟩
      by_contra hnj
      rw [not_le] at hnj
      have hjn : j < n := Nat.lt_of_succ_lt_succ (ENat.natCast_lt_natCast.mp hnj)
      exact hlt j hjn hj

private theorem exists_eq_coe_succ_of_firstSuccessAttempt_ne_top {Sigma : Type*} {z : List Sigma}
    {ω : ℕ → List Sigma} (h : firstSuccessAttempt z ω ≠ ⊤) :
    ∃ n : ℕ, firstSuccessAttempt z ω = ((n + 1 : ℕ) : ℕ∞) := by
  have h1 : 1 ≤ firstSuccessAttempt z ω := one_le_firstSuccessAttempt z ω
  lift firstSuccessAttempt z ω to ℕ using h with m hm
  have hm1 : 1 ≤ m := by exact_mod_cast (hm ▸ h1 : (1 : ℕ∞) ≤ (m : ℕ∞))
  refine ⟨m - 1, ?_⟩
  rw [Nat.sub_add_cancel hm1]

private theorem coe_firstSuccessAttempt_eq_iInf {Sigma : Type*} [DecidableEq Sigma]
    (z : List Sigma) (ω : ℕ → List Sigma) :
    (firstSuccessAttempt z ω : ℝ≥0∞) =
      ⨅ n : ℕ, if ω n = z then ((n + 1 : ℕ) : ℝ≥0∞) else ⊤ := by
  by_cases htop : firstSuccessAttempt z ω = ⊤
  · have hall : ∀ n : ℕ, ω n ≠ z := firstSuccessAttempt_eq_top_iff.mp htop
    simp [htop, hall]
  · obtain ⟨m, hm⟩ := exists_eq_coe_succ_of_firstSuccessAttempt_ne_top htop
    obtain ⟨hmz, hlt⟩ := firstSuccessAttempt_eq_coe_succ_iff.mp hm
    rw [hm, ENat.toENNReal_coe]
    apply le_antisymm
    · refine le_iInf fun n ↦ ?_
      by_cases hnz : ω n = z
      · simp only [hnz, ↓reduceIte]
        have hmn : m ≤ n := not_lt.mp fun hnm ↦ hlt n hnm hnz
        exact_mod_cast Nat.add_le_add_right hmn 1
      · simp [hnz]
    · refine (iInf_le _ m).trans ?_
      simp [hmz]

theorem measurable_coe_firstSuccessAttempt {Sigma : Type*} (z : List Sigma) :
    @Measurable (ℕ → List Sigma) ℝ≥0∞
      (let _ : MeasurableSpace (List Sigma) := ⊤; inferInstance) _
      (fun ω : ℕ → List Sigma ↦ (firstSuccessAttempt z ω : ℝ≥0∞)) := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  classical
  have heq :
      (fun ω : ℕ → List Sigma ↦ (firstSuccessAttempt z ω : ℝ≥0∞)) =
        fun ω ↦ ⨅ n : ℕ, if ω n = z then ((n + 1 : ℕ) : ℝ≥0∞) else ⊤ := by
    funext ω
    exact coe_firstSuccessAttempt_eq_iInf z ω
  rw [heq]
  refine Measurable.iInf fun n ↦ ?_
  have hset : MeasurableSet ((fun ω : ℕ → List Sigma ↦ ω n) ⁻¹' {z}) :=
    measurable_pi_apply n MeasurableSet.of_discrete
  exact Measurable.ite hset measurable_const measurable_const

theorem measurableSet_firstSuccessAttempt_eq_coe_succ {Sigma : Type*}
    (z : List Sigma) (n : ℕ) :
    @MeasurableSet (ℕ → List Sigma)
      (let _ : MeasurableSpace (List Sigma) := ⊤; inferInstance)
      {ω : ℕ → List Sigma | firstSuccessAttempt z ω = ((n + 1 : ℕ) : ℕ∞)} := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have heq :
      {ω : ℕ → List Sigma | firstSuccessAttempt z ω = ((n + 1 : ℕ) : ℕ∞)} =
        (fun ω : ℕ → List Sigma ↦ (firstSuccessAttempt z ω : ℝ≥0∞)) ⁻¹'
          {((n + 1 : ℕ) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [h, ENat.toENNReal_coe]
    · intro h
      cases hfs : firstSuccessAttempt z ω with
      | top =>
        rw [hfs, ENat.toENNReal_top] at h
        exact (ENNReal.natCast_ne_top (n + 1) h.symm).elim
      | coe m =>
        rw [hfs, ENat.toENNReal_coe] at h
        exact_mod_cast Nat.cast_injective (R := ℝ≥0∞) h
  rw [heq]
  exact measurable_coe_firstSuccessAttempt z (measurableSet_singleton _)

namespace ThinkingLLM

section ReproductionMeasure

variable {Sigma : Type*} [Fintype Sigma] (M : ThinkingLLM Sigma)

/-- Canonical infinite-product probability measure on `ℕ → List Sigma`
modeling independent, identically distributed output-stage runs in context `y H EOT`. -/
noncomputable def reproductionMeasure (y H : List Sigma) :
    @Measure (ℕ → List Sigma) (let _ : MeasurableSpace (List Sigma) := ⊤; inferInstance) :=
  let _ : MeasurableSpace (List Sigma) := ⊤
  Measure.infinitePi (fun _ : ℕ ↦ (M.model.seqPMF (M.outputContext y H)).toMeasure)

theorem reproductionMeasure_def (y H : List Sigma) :
    M.reproductionMeasure y H =
      (let _ : MeasurableSpace (List Sigma) := ⊤
       Measure.infinitePi (fun _ : ℕ ↦ (M.model.seqPMF (M.outputContext y H)).toMeasure)) := by
  rfl

instance instIsProbabilityMeasureReproduction (y H : List Sigma) :
    IsProbabilityMeasure (M.reproductionMeasure y H) := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  rw [M.reproductionMeasure_def]
  infer_instance

/-- Mutual independence of the output-stage attempts `ω ↦ ω i` (`i : ℕ`) under
`M.reproductionMeasure y H`. -/
theorem iIndepFun_reproductionMeasure (y H : List Sigma) :
    let _ : MeasurableSpace (List Sigma) := ⊤
    iIndepFun (fun i (ω : ℕ → List Sigma) ↦ ω i) (M.reproductionMeasure y H) := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  dsimp only
  rw [M.reproductionMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ (M.model.seqPMF (M.outputContext y H)).toMeasure)
    (X := fun _ (x : List Sigma) ↦ x) (fun _ ↦ measurable_id)

/-- Each individual attempt `ω ↦ ω n` under `M.reproductionMeasure y H` has marginal distribution
`(M.model.seqPMF (M.outputContext y H)).toMeasure`. -/
theorem map_eval_reproductionMeasure (y H : List Sigma) (n : ℕ) :
    (let _ : MeasurableSpace (List Sigma) := ⊤
     (M.reproductionMeasure y H).map (fun ω ↦ ω n) =
       (M.model.seqPMF (M.outputContext y H)).toMeasure) := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  dsimp only
  rw [M.reproductionMeasure_def]
  exact Measure.infinitePi_map_eval _ n

/-! ### 2. Geometric Law of `N` and Closed-Form Expectation -/

private theorem outputPMF_toMeasure_singleton (y H z : List Sigma) :
    let _ : MeasurableSpace (List Sigma) := ⊤
    (M.model.seqPMF (M.outputContext y H)).toMeasure {z} = M.outputStageProb y H z := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  dsimp only
  rw [(M.model.seqPMF (M.outputContext y H)).toMeasure_apply_singleton z MeasurableSet.of_discrete,
    AutoregressiveLLM.seqPMF_apply, ← M.outputStageProb_def]

private theorem outputPMF_toMeasure_compl_singleton (y H z : List Sigma) :
    let _ : MeasurableSpace (List Sigma) := ⊤
    (M.model.seqPMF (M.outputContext y H)).toMeasure ({z}ᶜ) =
      1 - M.outputStageProb y H z := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  dsimp only
  rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, M.outputPMF_toMeasure_singleton]

/-- Probability under `M.reproductionMeasure y H` that the first `n` output-stage attempts all
fail to produce `z`. -/
theorem reproductionMeasure_forall_lt_ne (y H z : List Sigma) (n : ℕ) :
    M.reproductionMeasure y H {ω | ∀ j < n, ω j ≠ z} =
      (1 - M.outputStageProb y H z) ^ n := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  have hset :
      {ω : ℕ → List Sigma | ∀ j < n, ω j ≠ z} =
        Set.pi (Finset.range n) (fun _ ↦ ({z} : Set (List Sigma))ᶜ) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, M.reproductionMeasure_def]
  dsimp only
  rw [Measure.infinitePi_pi
      (μ := fun _ : ℕ ↦ (M.model.seqPMF (M.outputContext y H)).toMeasure)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp [M.outputPMF_toMeasure_compl_singleton]

/-- Geometric distribution of the first-success attempt `N` (`\label{thm:bill}`, lines 1315–1318):
`\Pr[N = n + 1] = (1 - g)^n · g` where `g = G_y(z | H)`. -/
theorem reproductionMeasure_firstSuccessAttempt_eq_coe_succ (y H z : List Sigma) (n : ℕ) :
    M.reproductionMeasure y H {ω | firstSuccessAttempt z ω = ((n + 1 : ℕ) : ℕ∞)} =
      (1 - M.outputStageProb y H z) ^ n * M.outputStageProb y H z := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  classical
  let t : ℕ → Set (List Sigma) := fun j ↦ if j = n then {z} else {z}ᶜ
  have hset :
      {ω : ℕ → List Sigma | firstSuccessAttempt z ω = ((n + 1 : ℕ) : ℕ∞)} =
        Set.pi (Finset.range (n + 1)) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstSuccessAttempt_eq_coe_succ_iff, Set.mem_pi,
      Finset.mem_coe, Finset.mem_range, t]
    constructor
    · rintro ⟨hn, hlt⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | rfl
      · simp [ne_of_lt hjn, hlt j hjn]
      · simp [hn]
    · intro hall
      refine ⟨?_, fun j hjn ↦ ?_⟩
      · have h1 := hall n (Nat.lt_succ_self n)
        simpa using h1
      · have h2 := hall j (Nat.lt_succ_of_lt hjn)
        simpa [ne_of_lt hjn] using h2
  rw [hset, M.reproductionMeasure_def]
  dsimp only
  rw [Measure.infinitePi_pi
      (μ := fun _ : ℕ ↦ (M.model.seqPMF (M.outputContext y H)).toMeasure)
      (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_range_succ]
  have hinit :
      (∏ x ∈ Finset.range n, (M.model.seqPMF (M.outputContext y H)).toMeasure (t x)) =
        (1 - M.outputStageProb y H z) ^ n := by
    have hcongr :
        (∏ x ∈ Finset.range n, (M.model.seqPMF (M.outputContext y H)).toMeasure (t x)) =
          ∏ _x ∈ Finset.range n, (1 - M.outputStageProb y H z) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxn : x ≠ n := ne_of_lt (Finset.mem_range.mp hx)
      simp [t, hxn, M.outputPMF_toMeasure_compl_singleton]
    rw [hcongr, Finset.prod_const, Finset.card_range]
  have hlast :
      (M.model.seqPMF (M.outputContext y H)).toMeasure (t n) = M.outputStageProb y H z := by
    simp [t, M.outputPMF_toMeasure_singleton]
  rw [hinit, hlast]

/-- When `G_y(z | H) = 0`, the reproduction experiment almost surely never halts (`N = ⊤`). -/
theorem reproductionMeasure_firstSuccessAttempt_ne_top_of_eq_zero {y H z : List Sigma}
    (hg : M.outputStageProb y H z = 0) :
    M.reproductionMeasure y H {ω | firstSuccessAttempt z ω ≠ ⊤} = 0 := by
  have hUnion :
      {ω : ℕ → List Sigma | firstSuccessAttempt z ω ≠ ⊤} =
        ⋃ n : ℕ, {ω | firstSuccessAttempt z ω = ((n + 1 : ℕ) : ℕ∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨exists_eq_coe_succ_of_firstSuccessAttempt_ne_top,
      fun ⟨n, hn⟩ ↦ by rw [hn]; exact ENat.natCast_ne_top (n + 1)⟩
  rw [hUnion]
  refine measure_iUnion_null fun n ↦ ?_
  rw [M.reproductionMeasure_firstSuccessAttempt_eq_coe_succ, hg, mul_zero]

/-- When `0 < G_y(z | H)`, the reproduction experiment halts in finitely many attempts almost
surely (`\Pr[N = ⊤] = 0`). -/
theorem reproductionMeasure_firstSuccessAttempt_eq_top_of_pos {y H z : List Sigma}
    (hg : 0 < M.outputStageProb y H z) :
    M.reproductionMeasure y H {ω | firstSuccessAttempt z ω = ⊤} = 0 := by
  let s : ℝ≥0∞ := 1 - M.outputStageProb y H z
  have hs_lt : s < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hg.ne'
  have hle : ∀ m : ℕ, M.reproductionMeasure y H {ω | firstSuccessAttempt z ω = ⊤} ≤ s ^ m := by
    intro m
    have hsub :
        {ω : ℕ → List Sigma | firstSuccessAttempt z ω = ⊤} ⊆
          {ω | ∀ j < m, ω j ≠ z} := by
      intro ω hω j _
      exact (firstSuccessAttempt_eq_top_iff.mp hω) j
    exact (measure_mono hsub).trans_eq (M.reproductionMeasure_forall_lt_ne y H z m)
  have htend : Tendsto (fun m : ℕ ↦ s ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hs_lt
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)

private theorem tsum_succ_mul_pow_ennreal (s : ℝ≥0∞) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * s ^ n) = (1 - s)⁻¹ * (1 - s)⁻¹ := by
  have hcount :
      ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * s ^ n =
        ∑' k : ℕ, if k ≤ n then s ^ n else 0 := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · have hcongr :
          (∑ k ∈ Finset.range (n + 1), if k ≤ n then s ^ n else (0 : ℝ≥0∞)) =
            ∑ _k ∈ Finset.range (n + 1), s ^ n := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [hkn]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro k hk
      have hnot : ¬ (k ≤ n) := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [hnot]
  have hshift :
      ∀ k : ℕ, (∑' n : ℕ, if k ≤ n then s ^ n else (0 : ℝ≥0∞)) = s ^ k * (1 - s)⁻¹ := by
    intro k
    let f : ℕ → ℝ≥0∞ := fun n ↦ if k ≤ n then s ^ n else 0
    have hinj : Function.Injective (fun m : ℕ ↦ k + m) := add_right_injective k
    have htsum_eq : (∑' m : ℕ, f (k + m)) = ∑' n : ℕ, f n := by
      refine hinj.tsum_eq fun n hn ↦ ?_
      have hkn : k ≤ n := by
        by_contra hnot
        exact hn (by simp [f, hnot])
      exact ⟨n - k, Nat.add_sub_of_le hkn⟩
    rw [← htsum_eq]
    have hfun : (fun m : ℕ ↦ f (k + m)) = fun m : ℕ ↦ s ^ k * s ^ m := by
      funext m
      simp [f, pow_add]
    rw [hfun, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  simp_rw [hcount]
  rw [tsum_comm]
  simp_rw [hshift]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- Expected number of attempts `\E[N] = 1 / G_y(z | H)` under `M.reproductionMeasure y H`
(`\label{thm:bill}`, line 1318), equal to `⊤` when `G_y(z | H) = 0`. -/
theorem lintegral_firstSuccessAttempt (y H z : List Sigma) :
    (∫⁻ ω, (firstSuccessAttempt z ω : ℝ≥0∞) ∂M.reproductionMeasure y H) =
      1 / M.outputStageProb y H z := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  let μ := M.reproductionMeasure y H
  let g := M.outputStageProb y H z
  by_cases hg0 : g = 0
  · have hnull : μ {ω | ¬ ((firstSuccessAttempt z ω : ℝ≥0∞) = ⊤)} = 0 := by
      have hset :
          {ω : ℕ → List Sigma | ¬ ((firstSuccessAttempt z ω : ℝ≥0∞) = ⊤)} =
            {ω | firstSuccessAttempt z ω ≠ ⊤} := by
        ext ω
        simp
      rw [hset]
      exact M.reproductionMeasure_firstSuccessAttempt_ne_top_of_eq_zero hg0
    have hae : (fun ω : ℕ → List Sigma ↦ (firstSuccessAttempt z ω : ℝ≥0∞)) =ᵐ[μ] fun _ ↦ ⊤ :=
      ae_iff.mpr hnull
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one,
      show M.outputStageProb y H z = 0 from hg0, ENNReal.div_zero one_ne_zero]
  · have hg_pos : 0 < g := pos_iff_ne_zero.mpr hg0
    have hg_le_one : g ≤ 1 := M.outputStageProb_le_one y H z
    have hg_ne_top : g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hg_le_one
    let E : ℕ → Set (ℕ → List Sigma) :=
      fun n ↦ {ω | firstSuccessAttempt z ω = ((n + 1 : ℕ) : ℕ∞)}
    have hnull_top : μ {ω | firstSuccessAttempt z ω = ⊤} = 0 :=
      M.reproductionMeasure_firstSuccessAttempt_eq_top_of_pos hg_pos
    have hae_sum :
        (fun ω : ℕ → List Sigma ↦ (firstSuccessAttempt z ω : ℝ≥0∞)) =ᵐ[μ]
          fun ω ↦ ∑' n : ℕ, (E n).indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω := by
      have hfin : ∀ᵐ ω ∂μ, firstSuccessAttempt z ω ≠ ⊤ := by
        rw [ae_iff]
        simpa using hnull_top
      filter_upwards [hfin] with ω hω
      obtain ⟨n₀, hn₀⟩ := exists_eq_coe_succ_of_firstSuccessAttempt_ne_top hω
      rw [tsum_eq_single n₀]
      · rw [Set.indicator_of_mem hn₀, hn₀, ENat.toENNReal_coe]
      · intro n hne
        have hnot : ω ∉ E n := by
          intro hmem
          have heq : ((n₀ + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := hn₀.symm.trans hmem
          exact hne (Nat.succ.inj (ENat.natCast_inj.mp heq)).symm
        exact Set.indicator_of_notMem hnot _
    have hmeasE : ∀ n : ℕ, MeasurableSet (E n) :=
      fun n ↦ measurableSet_firstSuccessAttempt_eq_coe_succ z n
    rw [lintegral_congr_ae hae_sum,
      lintegral_tsum fun n ↦ (measurable_const.indicator (hmeasE n)).aemeasurable]
    have hterm :
        ∀ n : ℕ,
          (∫⁻ ω, (E n).indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω ∂μ) =
            (((n + 1 : ℕ) : ℝ≥0∞) * (1 - g) ^ n) * g := by
      intro n
      rw [lintegral_indicator (hmeasE n), lintegral_const, Measure.restrict_apply_univ,
        M.reproductionMeasure_firstSuccessAttempt_eq_coe_succ, mul_assoc]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, tsum_succ_mul_pow_ennreal,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hg_le_one, mul_assoc,
      ENNReal.inv_mul_cancel hg0 hg_ne_top, mul_one, one_div]

/-- Expected number of replay attempts `\E[N - 1] = 1 / G_y(z | H) - 1` under
`M.reproductionMeasure y H` (Footnote 7, lines 1461–1470). -/
theorem lintegral_firstSuccessAttempt_sub_one (y H z : List Sigma) :
    (∫⁻ ω, ((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞) ∂M.reproductionMeasure y H) =
      1 / M.outputStageProb y H z - 1 := by
  let μ := M.reproductionMeasure y H
  have hpunct :
      (fun ω : ℕ → List Sigma ↦ ((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞) + 1) =
        fun ω ↦ (firstSuccessAttempt z ω : ℝ≥0∞) := by
    funext ω
    have h1 : (1 : ℝ≥0∞) ≤ (firstSuccessAttempt z ω : ℝ≥0∞) := by
      exact_mod_cast one_le_firstSuccessAttempt z ω
    simpa using tsub_add_cancel_of_le h1
  have hadd :
      (∫⁻ ω, ((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞) ∂μ) + 1 =
        1 / M.outputStageProb y H z := by
    calc
      (∫⁻ ω, ((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞) ∂μ) + 1
          = (∫⁻ ω, ((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞) ∂μ) + ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ := by
            rw [lintegral_const, measure_univ, one_mul]
      _ = ∫⁻ ω, (((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞) + 1) ∂μ :=
            (lintegral_add_right _ measurable_const).symm
      _ = 1 / M.outputStageProb y H z := by
            rw [hpunct, M.lintegral_firstSuccessAttempt]
  rw [← hadd, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

end ReproductionMeasure

variable {Sigma : Type*} [Fintype Sigma] (M : ThinkingLLM Sigma)

/-- **Token-equivalent reproduction cost** `\TC_y(z; H) := \E[N · κ(|H|)]` (`\label{def:tc}`,
line 1295): expected total token-equivalent expenditure until the first output-stage run in
context `y H EOT` outputs `z`. -/
noncomputable def tokenCost (κ : TokenTimeFun Sigma) (y z H : List Sigma) : ℝ≥0∞ :=
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  ∫⁻ ω, (firstSuccessAttempt z ω : ℝ≥0∞) * κ.costENNReal y z H.length
    ∂M.reproductionMeasure y H

theorem tokenCost_def (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.tokenCost κ y z H =
      (let _ : MeasurableSpace (List Sigma) := ⊤
       have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
       ∫⁻ ω, (firstSuccessAttempt z ω : ℝ≥0∞) * κ.costENNReal y z H.length
         ∂M.reproductionMeasure y H) := by
  rfl

/-- **Best-prefix reproduction cost**
`\TC^*_y(z; H) := \min_{0 ≤ t ≤ |H|} \TC_y(z; H_{\le t})` (`\label{def:tc}`, line 1299). -/
noncomputable def bestPrefixTokenCost (κ : TokenTimeFun Sigma) (y z H : List Sigma) : ℝ≥0∞ :=
  (Finset.Iic H.length).inf (fun t ↦ M.tokenCost κ y z (routePrefix H t))

theorem bestPrefixTokenCost_def (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.bestPrefixTokenCost κ y z H =
      (Finset.Iic H.length).inf (fun t ↦ M.tokenCost κ y z (routePrefix H t)) := by
  rfl

/-- **Theorem `\label{thm:bill}` (Reproduction cost)** (`prompt_value_final.tex`, lines 1305–1329):
for every context `y`, artifact `z`, and thinking string `H`,
`\TC_y(z; H) = κ(|H|) / G_y(z | H)`, equal to `⊤` (`+∞`) when `G_y(z | H) = 0`. -/
theorem thm_bill_tokenCost (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.tokenCost κ y z H = κ.costENNReal y z H.length / M.outputStageProb y H z := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  rw [M.tokenCost_def]
  dsimp only
  rw [lintegral_mul_const _ (measurable_coe_firstSuccessAttempt z),
    M.lintegral_firstSuccessAttempt, one_div, mul_comm, ← div_eq_mul_inv]

theorem tokenCost_eq_lintegral (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    (∫⁻ ω, (firstSuccessAttempt z ω : ℝ≥0∞) * κ.costENNReal y z H.length
        ∂M.reproductionMeasure y H) =
      M.tokenCost κ y z H := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  rw [lintegral_mul_const _ (measurable_coe_firstSuccessAttempt z),
    M.lintegral_firstSuccessAttempt, one_div, mul_comm, ← div_eq_mul_inv, M.thm_bill_tokenCost]

theorem one_le_tokenCost (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    1 ≤ M.tokenCost κ y z H := by
  rw [M.thm_bill_tokenCost, div_eq_mul_inv]
  have hc : 1 ≤ κ.costENNReal y z H.length := κ.one_le_costENNReal y z H.length
  have hg : 1 ≤ (M.outputStageProb y H z)⁻¹ := by
    rw [← inv_one]
    exact ENNReal.inv_le_inv.mpr (M.outputStageProb_le_one y H z)
  simpa using mul_le_mul' hc hg

theorem one_le_bestPrefixTokenCost (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    1 ≤ M.bestPrefixTokenCost κ y z H := by
  rw [M.bestPrefixTokenCost_def]
  exact Finset.le_inf fun t _ ↦ M.one_le_tokenCost κ y z (routePrefix H t)

@[simp]
theorem tokenCost_eq_top_iff (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.tokenCost κ y z H = ⊤ ↔ M.outputStageProb y H z = 0 := by
  rw [M.thm_bill_tokenCost, div_eq_mul_inv, ENNReal.mul_eq_top]
  have hc0 : κ.costENNReal y z H.length ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (κ.one_le_costENNReal y z H.length))
  have hctop : κ.costENNReal y z H.length ≠ ⊤ := κ.costENNReal_ne_top y z H.length
  simp [hc0, hctop]

/-! ### 3. Realized-Thought Complexity as Reproduction Cost -/

private theorem map_finset_inf_of_monotone {α β : Type*} [LinearOrder β] [OrderTop β]
    {s : Finset α} (hs : s.Nonempty) {f : β → β} (hf : Monotone f) (g : α → β) :
    f (s.inf g) = s.inf (fun a ↦ f (g a)) := by
  obtain ⟨a₀, ha₀, heq⟩ := Finset.exists_mem_eq_inf s hs g
  apply le_antisymm
  · exact Finset.le_inf fun a ha ↦ hf (Finset.inf_le ha)
  · rw [heq]
    exact Finset.inf_le ha₀

/-- **Proposition `\label{prop:kttc}` (Realized-thought complexity as reproduction cost)**
(`\label{eq:kttc}`, `prompt_value_final.tex`, lines 1331–1354):
for every context `y`, artifact `z`, and thinking route `H`,
`2^{\widetilde{Kt}^\kappa_M(z | y; H)} = \TC^*_y(z; H)`. -/
theorem prop_kttc (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    exp2ENNRealFun (M.aprioriKt κ y z H) = M.bestPrefixTokenCost κ y z H := by
  have hne : (Finset.Iic H.length).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  rw [M.aprioriKt_eq_finset_inf_Iic,
    map_finset_inf_of_monotone hne exp2ENNRealFun_strictMono.monotone, M.bestPrefixTokenCost_def]
  refine Finset.inf_congr rfl fun t ht ↦ ?_
  have ht_le : t ≤ H.length := Finset.mem_Iic.mp ht
  have hlen : (routePrefix H t).length = t := by
    rw [length_routePrefix, Nat.min_eq_left ht_le]
  rw [M.aprioriKtTerm_def, M.model.aprioriK_def, ← M.outputStageProb_def, κ.logCostENNReal_def,
    exp2ENNRealFun_negLog2ENNReal_add_log2 (M.outputStageProb_le_one y (routePrefix H t) z)
      (κ.one_le_costENNReal y z t),
    M.thm_bill_tokenCost, hlen]

theorem aprioriKt_eq_log2_bestPrefixTokenCost (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.aprioriKt κ y z H = log2ENNRealFun (M.bestPrefixTokenCost κ y z H) := by
  rw [← M.prop_kttc, log2ENNRealFun_exp2ENNRealFun]

/-! ### 4. `\pKtt` and Prompt Value as Typical Token Costs -/

section TypicalTokenCost

variable [DecidableEq Sigma]

/-- **Theorem `\label{thm:pktcost}` (part 1: `\pKtt` as typical token cost)**
(`prompt_value_final.tex`, lines 1358–1366): for every `δ > 0` (in particular every `δ ∈ (0, 1]`),
context `y`, and artifact `z`,
`2^{\pKtt^\kappa_{M,\delta}(z | y)} = \med_\delta[\TC^*_y(z; H^y)]`. -/
theorem thm_pktcost (κ : TokenTimeFun Sigma) {δ : ℝ} (hδ0 : 0 < δ) (y z : List Sigma) :
    exp2ENNRealFun (M.pKtt κ δ y z) =
      pmfLowerQuantile (M.rolloutPMF y) δ (M.bestPrefixTokenCost κ y z) := by
  rw [M.pKtt_def, exp2ENNRealFun_pmfLowerQuantile (M.rolloutPMF y) hδ0]
  congr 1
  funext H
  exact M.prop_kttc κ y z H

theorem pKtt_eq_log2_pmfLowerQuantile_bestPrefixTokenCost (κ : TokenTimeFun Sigma) {δ : ℝ}
    (hδ0 : 0 < δ) (y z : List Sigma) :
    M.pKtt κ δ y z =
      log2ENNRealFun (pmfLowerQuantile (M.rolloutPMF y) δ (M.bestPrefixTokenCost κ y z)) := by
  rw [← M.thm_pktcost κ hδ0 y z, log2ENNRealFun_exp2ENNRealFun]

/-- Finiteness of `M.pKtt κ δ y z` automatically forces `δ ≤ 1`. -/
theorem le_one_of_pKtt_ne_top {κ : TokenTimeFun Sigma} {δ : ℝ} {y z : List Sigma}
    (hfin : M.pKtt κ δ y z ≠ ⊤) : δ ≤ 1 := by
  by_contra hgt
  rw [not_le] at hgt
  apply hfin
  rw [M.pKtt_def, pmfLowerQuantile_def, measureLowerQuantile_def]
  let _ : MeasurableSpace (List Sigma) := ⊤
  have hempty :
      {a : ℝ≥0∞ |
        ENNReal.ofReal δ ≤ (M.rolloutPMF y).toMeasure {H | M.aprioriKt κ y z H ≤ a}} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hgt)).mpr hgt
    exact (prob_le_one (μ := (M.rolloutPMF y).toMeasure)).trans_lt hgt1
  rw [hempty, sInf_empty]

/-- Sufficient condition for `M.pKtt κ δ y z ≠ ⊤`: when `δ ≤ 1` and `z` has positive zero-thought
output probability `0 < G_y(z | ε)` (`ε = []`), `\pKtt^\kappa_{M,\delta}(z | y)` is finite. -/
theorem pKtt_ne_top_of_outputStageProb_nil_pos (κ : TokenTimeFun Sigma) {δ : ℝ} (hδ1 : δ ≤ 1)
    {y z : List Sigma} (hpos : 0 < M.outputStageProb y [] z) :
    M.pKtt κ δ y z ≠ ⊤ := by
  let B : ℝ≥0∞ := negLog2ENNReal (M.outputStageProb y [] z) + κ.logCostENNReal y z 0
  have hB_top : B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨negLog2ENNReal_ne_top_iff.mpr hpos.ne', κ.logCostENNReal_ne_top y z 0⟩
  have hle_B : ∀ H : List Sigma, M.aprioriKt κ y z H ≤ B := by
    intro H
    have h0 : M.aprioriKt κ y z H ≤ M.aprioriKtTerm κ y z H 0 := by
      rw [M.aprioriKt_def]
      exact iInf_le _ 0
    refine h0.trans_eq ?_
    rw [M.aprioriKtTerm_def, routePrefix_zero, M.model.aprioriK_def, ← M.outputStageProb_def]
  have hq_le : M.pKtt κ δ y z ≤ B := by
    rw [M.pKtt_def, pmfLowerQuantile_def, measureLowerQuantile_def]
    let _ : MeasurableSpace (List Sigma) := ⊤
    refine sInf_le ?_
    simp only [Set.mem_ofPred_eq]
    have huniv : {H : List Sigma | M.aprioriKt κ y z H ≤ B} = Set.univ :=
      Set.eq_univ_of_forall hle_B
    rw [huniv, measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hδ1
  exact ne_top_of_le_ne_top hB_top hq_le

/-- Finiteness and lower bound `1 ≤ \med_\delta[\TC^*_y(z; H^y)] < ⊤` whenever `0 < δ` and
`\pKtt^\kappa_{M,\delta}(z | y) ≠ ⊤`. -/
theorem pmfLowerQuantile_bestPrefixTokenCost_bounds {κ : TokenTimeFun Sigma} {δ : ℝ}
    (hδ0 : 0 < δ) {y z : List Sigma} (hfin : M.pKtt κ δ y z ≠ ⊤) :
    1 ≤ pmfLowerQuantile (M.rolloutPMF y) δ (M.bestPrefixTokenCost κ y z) ∧
      pmfLowerQuantile (M.rolloutPMF y) δ (M.bestPrefixTokenCost κ y z) ≠ ⊤ ∧
      0 < (pmfLowerQuantile (M.rolloutPMF y) δ (M.bestPrefixTokenCost κ y z)).toReal := by
  rw [← M.thm_pktcost κ hδ0 y z]
  have h1 : 1 ≤ exp2ENNRealFun (M.pKtt κ δ y z) := one_le_exp2ENNRealFun _
  have htop : exp2ENNRealFun (M.pKtt κ δ y z) ≠ ⊤ := exp2ENNRealFun_ne_top_iff.mpr hfin
  refine ⟨h1, htop, ?_⟩
  exact ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le h1)) htop

/-- **Theorem `\label{thm:pktcost}` (part 2: prompt value as typical token-cost ratio, `ℝ` form)**
(`prompt_value_final.tex`, lines 1367–1375): for every `δ > 0` (note `hunp` automatically implies
`δ ≤ 1` by `le_one_of_pKtt_ne_top`), prompt `p`, and artifact `z` whose unprompted and prompted
`\pKtt` complexities are both finite,
`2^{\widetilde{Val}^\kappa_{M,\delta}(p; z)} =
  \med_\delta[\TC^*_\varepsilon(z; H^\varepsilon)] / \med_\delta[\TC^*_p(z; H^p)]`. -/
theorem thm_pktcost_ratio (κ : TokenTimeFun Sigma) {δ : ℝ} (hδ0 : 0 < δ) {p z : List Sigma}
    (hunp : M.unpromptedPKtt κ δ z ≠ ⊤) (hpr : M.pKtt κ δ p z ≠ ⊤) :
    (2 : ℝ) ^ (M.thinkingAprioriVal κ δ p z) =
      (pmfLowerQuantile (M.rolloutPMF []) δ (M.bestPrefixTokenCost κ [] z)).toReal /
        (pmfLowerQuantile (M.rolloutPMF p) δ (M.bestPrefixTokenCost κ p z)).toReal := by
  have hnum :
      (pmfLowerQuantile (M.rolloutPMF []) δ (M.bestPrefixTokenCost κ [] z)).toReal =
        (2 : ℝ) ^ (M.unpromptedPKtt κ δ z).toReal := by
    rw [← M.thm_pktcost κ hδ0 [] z, ← M.unpromptedPKtt_def, exp2ENNRealFun_of_ne_top hunp,
      ENNReal.toReal_ofReal (by positivity)]
  have hden :
      (pmfLowerQuantile (M.rolloutPMF p) δ (M.bestPrefixTokenCost κ p z)).toReal =
        (2 : ℝ) ^ (M.pKtt κ δ p z).toReal := by
    rw [← M.thm_pktcost κ hδ0 p z, exp2ENNRealFun_of_ne_top hpr,
      ENNReal.toReal_ofReal (by positivity)]
  rw [M.thinkingAprioriVal_def, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), hnum, hden]

/-- Extended non-negative real (`ℝ≥0∞`) ratio form of Theorem `\label{thm:pktcost}` (part 2). -/
theorem thm_pktcost_ratio_ennreal (κ : TokenTimeFun Sigma) {δ : ℝ} (hδ0 : 0 < δ)
    {p z : List Sigma} (hunp : M.unpromptedPKtt κ δ z ≠ ⊤) (hpr : M.pKtt κ δ p z ≠ ⊤) :
    ENNReal.ofReal ((2 : ℝ) ^ (M.thinkingAprioriVal κ δ p z)) =
      pmfLowerQuantile (M.rolloutPMF []) δ (M.bestPrefixTokenCost κ [] z) /
        pmfLowerQuantile (M.rolloutPMF p) δ (M.bestPrefixTokenCost κ p z) := by
  have hunp' : M.pKtt κ δ [] z ≠ ⊤ := by simpa [M.unpromptedPKtt_def] using hunp
  obtain ⟨_, htop_unp, _⟩ := M.pmfLowerQuantile_bestPrefixTokenCost_bounds hδ0 hunp'
  obtain ⟨_, htop_pr, hpos_pr⟩ := M.pmfLowerQuantile_bestPrefixTokenCost_bounds hδ0 hpr
  rw [M.thm_pktcost_ratio κ hδ0 hunp hpr, ENNReal.ofReal_div_of_pos hpos_pr,
    ENNReal.ofReal_toReal htop_unp, ENNReal.ofReal_toReal htop_pr]

end TypicalTokenCost

end ThinkingLLM

/-! ### 5. General Cost Aggregators and Footnote 7 Hybrid Replay Cost (lines 1409–1476) -/

private theorem log2ENNRealFun_monoOn_Ici : MonotoneOn log2ENNRealFun (Set.Ici (1 : ℝ≥0∞)) := by
  intro c₁ hc₁ c₂ hc₂ hle
  rw [← exp2ENNRealFun_strictMono.le_iff_le, exp2ENNRealFun_log2ENNRealFun hc₁,
    exp2ENNRealFun_log2ENNRealFun hc₂]
  exact hle

/-- A **general cost aggregator** `F : [0, 1] × [1, ∞) → [0, ∞]` (`prompt_value_final.tex`,
lines 1430–1435), combining output success probability `g ∈ [0, 1]` and computational charge
`c ∈ [1, ∞)` with `F(0, c) = +∞`, nonincreasing in `g`, and nondecreasing in `c`. -/
structure CostAggregator where
  /-- Cost combination rule `(g, c) ↦ F(g, c)` in `ℝ≥0∞`. -/
  fn : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞
  /-- Boundary condition `F(0, c) = +∞` for every finite charge `c ∈ [1, ∞)`. -/
  zero_prob : ∀ c : ℝ≥0∞, 1 ≤ c → c ≠ ⊤ → fn 0 c = ⊤
  /-- `g ↦ F(g, c)` is nonincreasing on `[0, 1]` for every finite charge `c ∈ [1, ∞)`. -/
  anti_prob : ∀ c : ℝ≥0∞, 1 ≤ c → c ≠ ⊤ → AntitoneOn (fun g ↦ fn g c) (Set.Icc 0 1)
  /-- `c ↦ F(g, c)` is nondecreasing on `[1, ∞)` (and `[1, ∞]`) for every `g ≤ 1`. -/
  mono_cost : ∀ g : ℝ≥0∞, g ≤ 1 → MonotoneOn (fn g) (Set.Ici 1)

/-- The **Levin cost aggregator** `F_{\mathrm{Lev}}(g, c) := -log₂ g + log₂ c = log₂(c / g)`
(`prompt_value_final.tex`, lines 1445–1452). -/
noncomputable def levinCostAggregator : CostAggregator where
  fn g c := negLog2ENNReal g + log2ENNRealFun c
  zero_prob _ _ _ := by simp
  anti_prob _ _ _ _ _ _ _ hg := by
    dsimp only
    have h := negLog2ENNReal_anti hg
    gcongr
  mono_cost _ _ _ hc₁ _ hc₂ hc := by
    dsimp only
    have h := log2ENNRealFun_monoOn_Ici hc₁ hc₂ hc
    gcongr

@[simp]
theorem levinCostAggregator_fn (g c : ℝ≥0∞) :
    levinCostAggregator.fn g c = negLog2ENNReal g + log2ENNRealFun c := by
  rfl

/-- Algebraic log-ratio identity `F_{\mathrm{Lev}}(g, c) = log₂(c / g)` for `g ≤ 1` and `1 ≤ c`
(`prompt_value_final.tex`, lines 1447–1451). -/
theorem levinCostAggregator_eq_log2_div {g c : ℝ≥0∞} (hg : g ≤ 1) (hc : 1 ≤ c) :
    levinCostAggregator.fn g c = log2ENNRealFun (c / g) := by
  rw [levinCostAggregator_fn, ← exp2ENNRealFun_negLog2ENNReal_add_log2 hg hc,
    log2ENNRealFun_exp2ENNRealFun]

/-- Expected token-equivalent expenditure `c_{\mathrm{gen}} + (1 / g - 1) · c_{\mathrm{pre}}` of
the hybrid generation-then-prefill-replay production procedure (`prompt_value_final.tex`,
Footnote 7, lines 1458–1472). -/
noncomputable def hybridExpectedCost (cGen g cPre : ℝ≥0∞) : ℝ≥0∞ :=
  cGen + (1 / g - 1) * cPre

theorem hybridExpectedCost_def (cGen g cPre : ℝ≥0∞) :
    hybridExpectedCost cGen g cPre = cGen + (1 / g - 1) * cPre := by
  rfl

theorem one_le_hybridExpectedCost {cGen : ℝ≥0∞} (hcGen : 1 ≤ cGen) (g cPre : ℝ≥0∞) :
    1 ≤ hybridExpectedCost cGen g cPre :=
  hcGen.trans le_self_add

/-- When the initial generation charge and replay charge coincide (`cGen = cPre = c`),
`hybridExpectedCost c g c = c / g` for all `g ≤ 1` and `1 ≤ c`. -/
theorem hybridExpectedCost_self {g c : ℝ≥0∞} (hg : g ≤ 1) (hc : 1 ≤ c) :
    hybridExpectedCost c g c = c / g := by
  rw [hybridExpectedCost_def]
  have hc0 : c ≠ 0 := ne_of_gt (zero_lt_one.trans_le hc)
  by_cases hg0 : g = 0
  · subst hg0
    simp [ENNReal.div_zero hc0, ENNReal.top_mul hc0]
  · have h1_le_inv : (1 : ℝ≥0∞) ≤ 1 / g := by
      rw [one_div, ← inv_one]
      exact ENNReal.inv_le_inv.mpr hg
    calc
      c + (1 / g - 1) * c = (1 + (1 / g - 1)) * c := by rw [add_mul, one_mul]
      _ = (1 / g) * c := by rw [add_tsub_cancel_of_le h1_le_inv]
      _ = c / g := by rw [one_div, mul_comm, ← div_eq_mul_inv]

/-- The **hybrid replay cost aggregator** `F(g, c) := log₂(cGen + (1 / g - 1) · c)` from
Footnote 7 (`prompt_value_final.tex`, lines 1458–1472), where the first attempt incurs initial
generation charge `cGen ∈ [1, ∞)` and each subsequent replay attempt incurs prefill charge
`c ∈ [1, ∞)`. -/
noncomputable def hybridCostAggregator (cGen : ℝ≥0∞) (hcGen : 1 ≤ cGen) : CostAggregator where
  fn g c := log2ENNRealFun (hybridExpectedCost cGen g c)
  zero_prob c hc1 _ := by
    have hc0 : c ≠ 0 := ne_of_gt (zero_lt_one.trans_le hc1)
    simp [hybridExpectedCost_def, ENNReal.div_zero one_ne_zero, ENNReal.top_mul hc0]
  anti_prob c _ _ g₁ _ g₂ _ hg := by
    apply log2ENNRealFun_monoOn_Ici (one_le_hybridExpectedCost hcGen g₂ c)
      (one_le_hybridExpectedCost hcGen g₁ c)
    rw [hybridExpectedCost_def, hybridExpectedCost_def]
    have hdiv : 1 / g₂ ≤ 1 / g₁ := ENNReal.div_le_div_left hg 1
    gcongr
  mono_cost g _ c₁ _ c₂ _ hc := by
    apply log2ENNRealFun_monoOn_Ici (one_le_hybridExpectedCost hcGen g c₁)
      (one_le_hybridExpectedCost hcGen g c₂)
    rw [hybridExpectedCost_def, hybridExpectedCost_def]
    gcongr

@[simp]
theorem hybridCostAggregator_fn (cGen : ℝ≥0∞) (hcGen : 1 ≤ cGen) (g c : ℝ≥0∞) :
    (hybridCostAggregator cGen hcGen).fn g c = log2ENNRealFun (hybridExpectedCost cGen g c) := by
  rfl

namespace ThinkingLLM

variable {Sigma : Type*} [Fintype Sigma] (M : ThinkingLLM Sigma)

/-- Step-`t` generalized realized-thought complexity objective
`F(G_y(z | H_{\le t}), κ_{y,z}(t))` (`prompt_value_final.tex`, lines 1437–1443). -/
noncomputable def generalizedAprioriKtTerm (F : CostAggregator) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) (t : ℕ) : ℝ≥0∞ :=
  F.fn (M.outputStageProb y (routePrefix H t) z) (κ.costENNReal y z t)

theorem generalizedAprioriKtTerm_def (F : CostAggregator) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) (t : ℕ) :
    M.generalizedAprioriKtTerm F κ y z H t =
      F.fn (M.outputStageProb y (routePrefix H t) z) (κ.costENNReal y z t) := by
  rfl

/-- Generalized realized-thought complexity `\widetilde{Kt}^{F,\kappa}_M(z | y; H) :=
\inf_{t ∈ ℕ} F(G_y(z | H_{\le t}), κ(t))` (`prompt_value_final.tex`, lines 1436–1444). -/
noncomputable def generalizedAprioriKt (F : CostAggregator) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) : ℝ≥0∞ :=
  ⨅ t : ℕ, M.generalizedAprioriKtTerm F κ y z H t

theorem generalizedAprioriKt_def (F : CostAggregator) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) :
    M.generalizedAprioriKt F κ y z H = ⨅ t : ℕ, M.generalizedAprioriKtTerm F κ y z H t := by
  rfl

/-- Exact finite-truncation reduction of `\widetilde{Kt}^{F,\kappa}_M(z | y; H)` to
`t ∈ {0, …, |H|}` using monotonicity of `F(g, ·)` on `[1, ∞)` and `κ`. -/
theorem generalizedAprioriKt_eq_finset_inf_Iic (F : CostAggregator) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) :
    M.generalizedAprioriKt F κ y z H =
      (Finset.Iic H.length).inf (M.generalizedAprioriKtTerm F κ y z H) := by
  rw [M.generalizedAprioriKt_def, Finset.inf_eq_iInf]
  apply le_antisymm
  · exact le_iInf fun t ↦ le_iInf fun _ ↦ iInf_le _ t
  · refine le_iInf fun t ↦ ?_
    by_cases ht : t ≤ H.length
    · exact iInf₂_le t (Finset.mem_Iic.mpr ht)
    · have hge : H.length ≤ t := Nat.le_of_not_le ht
      have hterm :
          M.generalizedAprioriKtTerm F κ y z H H.length ≤
            M.generalizedAprioriKtTerm F κ y z H t := by
        rw [M.generalizedAprioriKtTerm_def, M.generalizedAprioriKtTerm_def,
          routePrefix_of_le le_rfl, routePrefix_of_le hge]
        exact F.mono_cost _ (M.outputStageProb_le_one y H z)
          (κ.one_le_costENNReal y z H.length) (κ.one_le_costENNReal y z t)
          (κ.costENNReal_mono y z hge)
      exact (iInf₂_le H.length (Finset.mem_Iic.mpr le_rfl)).trans hterm

/-- Exact attainment of `\widetilde{Kt}^{F,\kappa}_M(z | y; H)` on `{0, …, |H|}`. -/
theorem exists_generalizedAprioriKt_eq_term (F : CostAggregator) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) :
    ∃ t ≤ H.length, M.generalizedAprioriKt F κ y z H = M.generalizedAprioriKtTerm F κ y z H t := by
  rw [M.generalizedAprioriKt_eq_finset_inf_Iic]
  have hne : (Finset.Iic H.length).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf (Finset.Iic H.length) hne
    (M.generalizedAprioriKtTerm F κ y z H)
  exact ⟨t, Finset.mem_Iic.mp ht, heq⟩

/-- Specializing `\widetilde{Kt}^{F,\kappa}_M` to `levinCostAggregator` recovers `aprioriKt`
(`prompt_value_final.tex`, lines 1445–1452). -/
theorem generalizedAprioriKt_levin (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.generalizedAprioriKt levinCostAggregator κ y z H = M.aprioriKt κ y z H := by
  rw [M.generalizedAprioriKt_def, M.aprioriKt_def]
  refine iInf_congr fun t ↦ ?_
  rw [M.generalizedAprioriKtTerm_def, levinCostAggregator_fn, M.aprioriKtTerm_def,
    M.model.aprioriK_def, ← M.outputStageProb_def, κ.logCostENNReal_def]

/-- **Footnote 7 hybrid replay expectation** (`prompt_value_final.tex`, lines 1458–1472):
under `M.reproductionMeasure y (routePrefix H t)`, if the first attempt incurs initial generation
charge `κGen(t)` and each subsequent attempt (`N - 1`) incurs prefill replay charge `κPre(t)`, the
expected total expenditure equals `κGen(t) + (1 / G_y(z | H_{\le t}) - 1) · κPre(t)`. -/
theorem lintegral_hybridReplayCost (κGen κPre : TokenTimeFun Sigma)
    (y z H : List Sigma) (t : ℕ) :
    (∫⁻ ω, (κGen.costENNReal y z t +
        ((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞) * κPre.costENNReal y z t)
        ∂M.reproductionMeasure y (routePrefix H t)) =
      hybridExpectedCost (κGen.costENNReal y z t)
        (M.outputStageProb y (routePrefix H t) z) (κPre.costENNReal y z t) := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have hmeas_sub :
      Measurable (fun ω : ℕ → List Sigma ↦ ((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞)) := by
    have heq :
        (fun ω : ℕ → List Sigma ↦ ((firstSuccessAttempt z ω - 1 : ℕ∞) : ℝ≥0∞)) =
          fun ω ↦ (firstSuccessAttempt z ω : ℝ≥0∞) - 1 := by
      funext ω
      simp
    rw [heq]
    exact (measurable_coe_firstSuccessAttempt z).sub measurable_const
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_mul_const _ hmeas_sub, M.lintegral_firstSuccessAttempt_sub_one,
    hybridExpectedCost_def]

/-- Two-cost Footnote 7 realized-thought complexity combining `κGen(t)` on the initial attempt and
`κPre(t)` on replay attempts (`prompt_value_final.tex`, lines 1458–1472). -/
noncomputable def hybridAprioriKt (κGen κPre : TokenTimeFun Sigma) (y z H : List Sigma) : ℝ≥0∞ :=
  ⨅ t : ℕ,
    log2ENNRealFun
      (hybridExpectedCost (κGen.costENNReal y z t) (M.outputStageProb y (routePrefix H t) z)
        (κPre.costENNReal y z t))

theorem hybridAprioriKt_def (κGen κPre : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.hybridAprioriKt κGen κPre y z H =
      ⨅ t : ℕ,
        log2ENNRealFun
          (hybridExpectedCost (κGen.costENNReal y z t) (M.outputStageProb y (routePrefix H t) z)
            (κPre.costENNReal y z t)) := by
  rfl

/-- Exact finite-truncation reduction of `hybridAprioriKt` to `t ∈ {0, …, |H|}`. -/
theorem hybridAprioriKt_eq_finset_inf_Iic (κGen κPre : TokenTimeFun Sigma)
    (y z H : List Sigma) :
    M.hybridAprioriKt κGen κPre y z H =
      (Finset.Iic H.length).inf fun t ↦
        log2ENNRealFun
          (hybridExpectedCost (κGen.costENNReal y z t) (M.outputStageProb y (routePrefix H t) z)
            (κPre.costENNReal y z t)) := by
  rw [M.hybridAprioriKt_def, Finset.inf_eq_iInf]
  apply le_antisymm
  · exact le_iInf fun t ↦ le_iInf fun _ ↦ iInf_le _ t
  · refine le_iInf fun t ↦ ?_
    by_cases ht : t ≤ H.length
    · exact iInf₂_le t (Finset.mem_Iic.mpr ht)
    · have hge : H.length ≤ t := Nat.le_of_not_le ht
      have hle :
          log2ENNRealFun
              (hybridExpectedCost (κGen.costENNReal y z H.length) (M.outputStageProb y H z)
                (κPre.costENNReal y z H.length)) ≤
            log2ENNRealFun
              (hybridExpectedCost (κGen.costENNReal y z t) (M.outputStageProb y H z)
                (κPre.costENNReal y z t)) := by
        apply log2ENNRealFun_monoOn_Ici
          (one_le_hybridExpectedCost (κGen.one_le_costENNReal y z H.length) _ _)
          (one_le_hybridExpectedCost (κGen.one_le_costENNReal y z t) _ _)
        rw [hybridExpectedCost_def, hybridExpectedCost_def]
        have h1 := κGen.costENNReal_mono y z hge
        have h2 := κPre.costENNReal_mono y z hge
        gcongr
      refine (iInf₂_le H.length (Finset.mem_Iic.mpr le_rfl)).trans ?_
      simpa [routePrefix_of_le le_rfl, routePrefix_of_le hge] using hle

end ThinkingLLM

end Papers.arxiv_2608_16438
