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

public import Papers.arxiv_2608_16438.ProgramDefs

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Thinking LLMs, Realized-Thought Levin Complexity, and Probabilistic Quantiles

This module formalizes Subsections 3.1–3.4 of Section 3 of
Rafael Pass, *"The Value of a Prompt: An LLM-Relative Kolmogorov-Complexity Approach"*
(`arXiv:2608.16438v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16438.ThinkingLLM`, `thinkingStopTime`, `emitsThinkingRouteEvent`,
  `ThinkingLLM.rolloutProb`, `ThinkingLLM.rolloutPMF`, `ThinkingLLM.outputStageProb`:
  LLMs with thinking, canonical Ionescu–Tulcea rollout probabilities
  stopping at `EOT` or `EOS`, normalization (`PMF (List Sigma)`), finite expected thinking length,
  and output-stage probability `G_y(z | H) = P_M(z | y H EOT)`.
* `Papers.arxiv_2608_16438.TokenTimeFun`, `generatedThoughtCost`, `prefixPrefillCost`:
  token-equivalent time functions `\kappa_{y,z} : ℕ → [1, ∞)` and the
  generated-thought and prefix-prefill cost conventions.
* `Papers.arxiv_2608_16438.ThinkingLLM.aprioriKt`, `ThinkingLLM.progKt`,
  `ThinkingLLM.aprioriKt_eq_finset_inf_Iic`, `ThinkingLLM.progKt_eq_finset_inf_Iic`:
  realized-thought a-priori and program-based Levin complexities `\widetilde{Kt}^\kappa_M` and
  `Kt^\kappa_M` and exact reduction to finite truncations
  `0 ≤ t ≤ |H|`.
* `Papers.arxiv_2608_16438.measureLowerQuantile`, `pmfLowerQuantile`:
  lower `δ`-quantiles `\med_\delta[X]` on `ℝ≥0∞`, threshold inequalities
  (`Pr[X < q_δ] ≤ δ ≤ Pr[X ≤ q_δ]`), monotonicity in `X` and `δ`, and commutation with
  `exp2ENNRealFun` / `log2ENNRealFun`.
* `Papers.arxiv_2608_16438.ThinkingLLM.pKtt`, `ThinkingLLM.pKt`,
  `ThinkingLLM.thinkingAprioriVal`, `ThinkingLLM.thinkingProgVal`:
  probabilistic Levin complexities and thinking prompt
  values.

## Source correspondence

* `prompt_value_final.tex`, Definition `\label{def:thinking}` (lines 713–733).
* `prompt_value_final.tex`, Definition `\label{def:kappa}` and cost conventions (lines 770–813).
* `prompt_value_final.tex`, Definition `\label{def:kt}` and `\label{eq:ktdef}` (lines 815–848).
* `prompt_value_final.tex`, Definition `\label{def:pkt}` and `\label{eq:pktdef}` (lines 859–888).
* `prompt_value_final.tex`, Definition `\label{def:medval}` and `\label{eq:valdef}` (lines 895–910).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Subsection 3.1: LLMs with Thinking -/

/-- Test whether a token `a ∈ Γ = Σ ∪ {EOS}` stops the thinking stage (`a = EOT` or `a = EOS`). -/
def isThinkingStop {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma) : NextToken Sigma → Bool
  | none => true
  | some a => decide (a = eot)

@[simp]
theorem isThinkingStop_none {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma) :
    isThinkingStop eot none = true := by
  rfl

@[simp]
theorem isThinkingStop_some {Sigma : Type*} [DecidableEq Sigma] (eot a : Sigma) :
    isThinkingStop eot (some a) = decide (a = eot) := by
  rfl

theorem isThinkingStop_eq_false_iff {Sigma : Type*} [DecidableEq Sigma] {eot : Sigma}
    {tok : NextToken Sigma} :
    isThinkingStop eot tok = false ↔ ∃ a : Sigma, a ≠ eot ∧ tok = some a := by
  cases tok with
  | none => simp
  | some a =>
    simp only [isThinkingStop_some, decide_eq_false_iff_not]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, h⟩ ↦ by cases h; exact hb⟩

/-- First emission time of `EOT` or `EOS` along a trajectory `ω : ℕ → NextToken Σ` (`⊤` if neither
is ever emitted). -/
noncomputable def thinkingStopTime {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (ω : ℕ → NextToken Sigma) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ isThinkingStop eot (ω k) = true}

theorem thinkingStopTime_def {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (ω : ℕ → NextToken Sigma) :
    thinkingStopTime eot ω =
      sInf {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ isThinkingStop eot (ω k) = true} := by
  rfl

theorem thinkingStopTime_le_eosStoppingTime {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (ω : ℕ → NextToken Sigma) :
    thinkingStopTime eot ω ≤ eosStoppingTime ω := by
  rw [thinkingStopTime_def, eosStoppingTime_def]
  apply sInf_le_sInf
  rintro n ⟨k, rfl, hk⟩
  exact ⟨k, rfl, by simp [hk]⟩

theorem thinkingStopTime_eq_coe_iff {Sigma : Type*} [DecidableEq Sigma] {eot : Sigma}
    {ω : ℕ → NextToken Sigma} {n : ℕ} :
    thinkingStopTime eot ω = (n : ℕ∞) ↔
      isThinkingStop eot (ω n) = true ∧ ∀ i < n, isThinkingStop eot (ω i) = false := by
  classical
  constructor
  · intro h
    have hne : thinkingStopTime eot ω ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top n
    have hex : ∃ k : ℕ, isThinkingStop eot (ω k) = true := by
      by_contra hno
      push Not at hno
      apply hne
      rw [thinkingStopTime_def, sInf_eq_top]
      rintro _ ⟨k, rfl, hk⟩
      simp [hno k] at hk
    let m := Nat.find hex
    have hm_stop : isThinkingStop eot (ω m) = true := Nat.find_spec hex
    have hm_min : ∀ i < m, isThinkingStop eot (ω i) = false := by
      intro i hi
      have := Nat.find_min hex hi
      simpa using this
    have hle : thinkingStopTime eot ω ≤ (m : ℕ∞) := sInf_le ⟨m, rfl, hm_stop⟩
    have hge : (m : ℕ∞) ≤ thinkingStopTime eot ω := by
      refine le_sInf ?_
      rintro _ ⟨j, rfl, hj⟩
      exact_mod_cast Nat.find_min' hex hj
    have hmn : m = n := ENat.natCast_inj.mp (le_antisymm (hge.trans_eq h) (h ▸ hle))
    subst hmn
    exact ⟨hm_stop, hm_min⟩
  · rintro ⟨hn, hlt⟩
    apply le_antisymm
    · exact sInf_le ⟨n, rfl, hn⟩
    · refine le_sInf ?_
      rintro _ ⟨j, rfl, hj⟩
      by_contra hnj
      rw [not_le] at hnj
      have := hlt j (ENat.natCast_lt_natCast.mp hnj)
      simp [this] at hj

/-- Valid thinking route `H ∈ (Σ \ {EOT})*`: a finite sequence of tokens containing no `EOT`. -/
def IsValidRoute {Sigma : Type*} (eot : Sigma) (H : List Sigma) : Prop :=
  eot ∉ H

theorem isValidRoute_def {Sigma : Type*} (eot : Sigma) (H : List Sigma) :
    IsValidRoute eot H = (eot ∉ H) := by
  rfl

@[simp]
theorem isValidRoute_iff {Sigma : Type*} (eot : Sigma) (H : List Sigma) :
    IsValidRoute eot H ↔ eot ∉ H := by
  rfl

/-- Trajectory event that the thinking stage stops at step `|H|` with realized thinking route `H`
(`H ∈ (Σ \ {EOT})*` followed by `EOT` or `EOS`; empty if `H` contains `EOT`). -/
def emitsThinkingRouteEvent {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (H : List Sigma) : Set (ℕ → NextToken Sigma) :=
  if eot ∈ H then ∅
  else {ω | (∀ i : Fin H.length, ω i.1 = some (H.get i)) ∧ isThinkingStop eot (ω H.length) = true}

theorem emitsThinkingRouteEvent_def {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (H : List Sigma) :
    emitsThinkingRouteEvent eot H =
      if eot ∈ H then ∅
      else
        {ω | (∀ i : Fin H.length, ω i.1 = some (H.get i)) ∧
          isThinkingStop eot (ω H.length) = true} := by
  rfl

private theorem disjoint_emitsThinkingRouteEvent_of_le {Sigma : Type*} [DecidableEq Sigma]
    {eot : Sigma} {H₁ H₂ : List Sigma} (hne : H₁ ≠ H₂) (hlen : H₁.length ≤ H₂.length) :
    Disjoint (emitsThinkingRouteEvent eot H₁) (emitsThinkingRouteEvent eot H₂) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [emitsThinkingRouteEvent_def] at h₁ h₂
  split_ifs at h₁ with he₁
  · exact h₁
  split_ifs at h₂ with he₂
  · exact h₂
  rcases h₁ with ⟨hp₁, hs₁⟩
  rcases h₂ with ⟨hp₂, _⟩
  rcases eq_or_lt_of_le hlen with heq | hlt
  · apply hne
    apply List.ext_get heq
    intro i hi₁ hi₂
    exact Option.some_injective _ ((hp₁ ⟨i, hi₁⟩).symm.trans (hp₂ ⟨i, hi₂⟩))
  · have htok := hp₂ ⟨H₁.length, hlt⟩
    rw [htok, isThinkingStop_some, decide_eq_true_eq] at hs₁
    have hmem : H₂.get ⟨H₁.length, hlt⟩ ∈ H₂ := List.get_mem H₂ ⟨H₁.length, hlt⟩
    rw [hs₁] at hmem
    exact he₂ hmem

theorem pairwise_disjoint_emitsThinkingRouteEvent {Sigma : Type*} [DecidableEq Sigma]
    (eot : Sigma) :
    Pairwise (Disjoint on (emitsThinkingRouteEvent (Sigma := Sigma) eot)) := by
  intro H₁ H₂ hne
  rw [Function.onFun]
  rcases le_total H₁.length H₂.length with hle | hge
  · exact disjoint_emitsThinkingRouteEvent_of_le hne hle
  · exact (disjoint_emitsThinkingRouteEvent_of_le hne.symm hge).symm

theorem iUnion_emitsThinkingRouteEvent {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma) :
    (⋃ H : List Sigma, emitsThinkingRouteEvent eot H) =
      {ω : ℕ → NextToken Sigma | thinkingStopTime eot ω < ⊤} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, lt_top_iff_ne_top]
  constructor
  · rintro ⟨H, hH⟩
    rw [emitsThinkingRouteEvent_def] at hH
    split_ifs at hH with he
    · exact hH.elim
    rcases hH with ⟨_, hstop⟩
    have hle : thinkingStopTime eot ω ≤ (H.length : ℕ∞) := sInf_le ⟨H.length, rfl, hstop⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  · intro hne
    lift thinkingStopTime eot ω to ℕ using hne with n hn
    obtain ⟨hstop, hbefore⟩ := thinkingStopTime_eq_coe_iff.mp hn.symm
    have hsome : ∀ i : Fin n, ∃ a : Sigma, a ≠ eot ∧ ω i.1 = some a := by
      intro i
      exact isThinkingStop_eq_false_iff.mp (hbefore i.1 i.2)
    choose f hf_ne hf_eq using hsome
    let H := List.ofFn f
    refine ⟨H, ?_⟩
    have hno_eot : eot ∉ H := by
      intro hmem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
      exact hf_ne i rfl
    rw [emitsThinkingRouteEvent_def, ite_eq_right_iff.mpr fun h ↦ (hno_eot h).elim]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi : i.1 < n := by simpa [H] using i.2
      simpa [H] using hf_eq ⟨i.1, hi⟩
    · simpa [H] using hstop

/-- An **LLM with thinking** consists of an autoregressive LLM `M` over a
finite alphabet `Sigma` together with a distinguished end-of-thinking token `eot ∈ Sigma`. -/
structure ThinkingLLM (Sigma : Type*) [Fintype Sigma] where
  /-- Underlying autoregressive LLM `M`. -/
  model : AutoregressiveLLM Sigma
  /-- Distinguished end-of-thinking token `EOT ∈ Σ`. -/
  eot : Sigma

/-- Truncation `H_{\le t}` of a thinking route `H` to its first `min(t, |H|)` tokens. -/
def routePrefix {Sigma : Type*} (H : List Sigma) (t : ℕ) : List Sigma :=
  H.take t

theorem routePrefix_def {Sigma : Type*} (H : List Sigma) (t : ℕ) :
    routePrefix H t = H.take t := by
  rfl

@[simp]
theorem routePrefix_zero {Sigma : Type*} (H : List Sigma) :
    routePrefix H 0 = [] := by
  rfl

theorem routePrefix_of_le {Sigma : Type*} {H : List Sigma} {t : ℕ} (ht : H.length ≤ t) :
    routePrefix H t = H :=
  List.take_of_length_le ht

@[simp]
theorem length_routePrefix {Sigma : Type*} (H : List Sigma) (t : ℕ) :
    (routePrefix H t).length = min t H.length :=
  List.length_take

private theorem measurableSet_emitsOutputEvent_thinking_aux {Sigma : Type*}
    [MeasurableSpace (NextToken Sigma)] [DiscreteMeasurableSpace (NextToken Sigma)]
    (x : List Sigma) :
    MeasurableSet (emitsOutputEvent x) := by
  have heq : emitsOutputEvent x =
      (⋂ i : Fin x.length, (fun ω : ℕ → NextToken Sigma ↦ ω i.1) ⁻¹' {some (x.get i)}) ∩
        ((fun ω : ℕ → NextToken Sigma ↦ ω x.length) ⁻¹' {none}) := by
    ext ω
    simp [emitsOutputEvent_def]
  rw [heq]
  refine (MeasurableSet.iInter fun i : Fin x.length ↦ ?_).inter ?_
  · exact measurable_pi_apply i.1 MeasurableSet.of_discrete
  · exact measurable_pi_apply x.length MeasurableSet.of_discrete

namespace ThinkingLLM

variable {Sigma : Type*} [Fintype Sigma] (M : ThinkingLLM Sigma)

/-- Extended output-stage context `y H EOT` formed after thinking route `H` in context `y`. -/
def outputContext (y H : List Sigma) : List Sigma :=
  y ++ H ++ [M.eot]

theorem outputContext_def (y H : List Sigma) :
    M.outputContext y H = y ++ H ++ [M.eot] := by
  rfl

/-- Output-stage probability `G_y(z | H) := P_M(z | y H EOT)`. -/
noncomputable def outputStageProb (y H z : List Sigma) : ℝ≥0∞ :=
  M.model.seqProb (M.outputContext y H) z

theorem outputStageProb_def (y H z : List Sigma) :
    M.outputStageProb y H z = M.model.seqProb (M.outputContext y H) z := by
  rfl

theorem outputStageProb_le_one (y H z : List Sigma) :
    M.outputStageProb y H z ≤ 1 :=
  M.model.seqProb_le_one _ z

private theorem seqProb_append (y u w : List Sigma) :
    M.model.seqProb y (u ++ w) =
      (∏ i : Fin u.length, M.model.nextProb (y ++ u.take i.1) (some (u.get i))) *
        M.model.seqProb (y ++ u) w := by
  induction u generalizing y with
  | nil => simp
  | cons a us ih =>
    rw [List.cons_append, M.model.seqProb_cons, ih (y ++ [a])]
    let e : Fin (us.length + 1) ≃ Fin (a :: us).length := finCongr rfl
    rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
    have hhead :
        M.model.nextProb (y ++ (a :: us).take (e 0).1) (some ((a :: us).get (e 0))) =
          M.model.nextProb y (some a) := by
      simp [e]
    have htail :
        (∏ i : Fin us.length,
            M.model.nextProb (y ++ (a :: us).take (e i.succ).1)
              (some ((a :: us).get (e i.succ)))) =
          ∏ i : Fin us.length,
            M.model.nextProb ((y ++ [a]) ++ us.take i.1) (some (us.get i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [e, List.append_assoc]
    have hctx : y ++ (a :: us) = (y ++ [a]) ++ us := by simp [List.append_assoc]
    rw [hhead, htail, hctx, mul_assoc]

section WithDecidableEq

variable [DecidableEq Sigma]

/-- Probability of realizing thinking route `H` during one thinking-stage rollout of `M` in context
`y`, induced directly by the canonical Ionescu–Tulcea trajectory measure
stopping at `EOT` or `EOS`. -/
noncomputable def rolloutProb (y H : List Sigma) : ℝ≥0∞ :=
  let _ : MeasurableSpace (NextToken Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
  llmTrajMeasure M.model.nextProb y (emitsThinkingRouteEvent M.eot H)

theorem rolloutProb_def (y H : List Sigma) :
    M.rolloutProb y H =
      (let _ : MeasurableSpace (NextToken Sigma) := ⊤
       have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
       llmTrajMeasure M.model.nextProb y (emitsThinkingRouteEvent M.eot H)) := by
  rfl

theorem rolloutProb_eq_zero_of_mem_eot {y H : List Sigma} (h : M.eot ∈ H) :
    M.rolloutProb y H = 0 := by
  rw [rolloutProb_def]
  dsimp only
  rw [emitsThinkingRouteEvent_def, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, measure_empty]

private theorem measurableSet_emitsThinkingRouteEvent_aux
    [MeasurableSpace (NextToken Sigma)] [DiscreteMeasurableSpace (NextToken Sigma)]
    (H : List Sigma) :
    MeasurableSet (emitsThinkingRouteEvent M.eot H) := by
  rw [emitsThinkingRouteEvent_def]
  split_ifs
  · exact MeasurableSet.empty
  · have heq :
        {ω : ℕ → NextToken Sigma |
          (∀ i : Fin H.length, ω i.1 = some (H.get i)) ∧
            isThinkingStop M.eot (ω H.length) = true} =
          (⋂ i : Fin H.length, (fun ω : ℕ → NextToken Sigma ↦ ω i.1) ⁻¹' {some (H.get i)}) ∩
            ((fun ω : ℕ → NextToken Sigma ↦ ω H.length) ⁻¹'
              {tok | isThinkingStop M.eot tok = true}) := by
      ext ω
      simp
    rw [heq]
    refine (MeasurableSet.iInter fun i : Fin H.length ↦ ?_).inter ?_
    · exact measurable_pi_apply i.1 MeasurableSet.of_discrete
    · exact measurable_pi_apply H.length MeasurableSet.of_discrete

/-- Product formula for the rollout probability of a valid thinking route `H` (`eot ∉ H`):
`(∏_{i < |H|} P_M(H_i | y H_{<i})) · (P_M(EOT | y H) + P_M(EOS | y H))`. -/
theorem rolloutProb_eq_prod_of_not_mem (y H : List Sigma) (hH : M.eot ∉ H) :
    M.rolloutProb y H =
      (∏ i : Fin H.length, M.model.nextProb (y ++ H.take i.1) (some (H.get i))) *
        (M.model.nextProb (y ++ H) (some M.eot) + M.model.nextProb (y ++ H) none) := by
  let _ : MeasurableSpace (NextToken Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
  let μ := llmTrajMeasure M.model.nextProb y
  have hae_fin : ∀ᵐ ω ∂μ, eosStoppingTime ω < ⊤ := M.model.ae_terminates y
  let E_eot : Set (ℕ → NextToken Sigma) :=
    ⋃ w : List Sigma, emitsOutputEvent (H ++ [M.eot] ++ w)
  have hdiff_null :
      emitsThinkingRouteEvent M.eot H \ (emitsOutputEvent H ∪ E_eot) ⊆
        {ω | ¬ (eosStoppingTime ω < ⊤)} := by
    intro ω ⟨hmem, hnot⟩
    rw [emitsThinkingRouteEvent_def, ite_eq_right_iff.mpr fun h ↦ (hH h).elim] at hmem
    rcases hmem with ⟨hp, hstop⟩
    simp only [Set.mem_ofPred_eq]
    intro hlt_top
    have hne_top : eosStoppingTime ω ≠ ⊤ := lt_top_iff_ne_top.mp hlt_top
    lift eosStoppingTime ω to ℕ using hne_top with m hm
    have hmem_m : ω ∈ {ω' | eosStoppingTime ω' = (m : ℕ∞)} := hm.symm
    rw [← iUnion_emitsOutputEvent_of_length m] at hmem_m
    rcases Set.mem_iUnion₂.mp hmem_m with ⟨x, rfl, hx⟩
    rw [emitsOutputEvent_def] at hx
    rcases hx with ⟨hxp, hx_eos⟩
    have hge : H.length ≤ x.length := by
      by_contra hlt
      rw [not_le] at hlt
      have := hp ⟨x.length, hlt⟩
      rw [hx_eos] at this
      cases this
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hxH : x = H := by
        apply List.ext_get heq.symm
        intro i hi1 hi2
        exact Option.some_injective _ ((hxp ⟨i, hi1⟩).symm.trans (hp ⟨i, hi2⟩))
      subst hxH
      apply hnot (Or.inl ?_)
      rw [emitsOutputEvent_def]
      exact ⟨hxp, hx_eos⟩
    · have htok_eot : ω H.length = some M.eot := by
        have h1 := hxp ⟨H.length, hlt⟩
        rw [h1, isThinkingStop_some, decide_eq_true_eq] at hstop
        rw [h1, hstop]
      let w := x.drop (H.length + 1)
      have hxw : x = H ++ [M.eot] ++ w := by
        have htake1 : x.take H.length = H := by
          apply List.ext_get (by simp [hlt.le])
          intro i hi1 hi2
          have hget : (x.take H.length).get ⟨i, hi1⟩ = x.get ⟨i, by omega⟩ := by simp
          rw [hget]
          exact Option.some_injective _ ((hxp ⟨i, by omega⟩).symm.trans (hp ⟨i, hi2⟩))
        have hgetH : x[H.length]'hlt = M.eot :=
          Option.some_injective _ ((hxp ⟨H.length, hlt⟩).symm.trans htok_eot)
        have htake2 : x.take (H.length + 1) = H ++ [M.eot] := by
          rw [List.take_add_one, htake1, List.getElem?_eq_getElem hlt, Option.toList_some, hgetH]
        calc
          x = x.take (H.length + 1) ++ x.drop (H.length + 1) := (List.take_append_drop _ _).symm
          _ = H ++ [M.eot] ++ w := by rw [htake2, List.append_assoc]
      apply hnot (Or.inr (Set.mem_iUnion.mpr ⟨w, ?_⟩))
      rw [← hxw, emitsOutputEvent_def]
      exact ⟨hxp, hx_eos⟩
  have hsub : emitsOutputEvent H ∪ E_eot ⊆ emitsThinkingRouteEvent M.eot H := by
    intro ω hω
    rw [emitsThinkingRouteEvent_def, ite_eq_right_iff.mpr fun h ↦ (hH h).elim]
    rcases hω with h_out | hmem_eot
    · rw [emitsOutputEvent_def] at h_out
      rcases h_out with ⟨hp, heos⟩
      exact ⟨hp, by simp [heos]⟩
    · rcases Set.mem_iUnion.mp hmem_eot with ⟨w, hw⟩
      rw [emitsOutputEvent_def] at hw
      rcases hw with ⟨hwp, _⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi : i.1 < (H ++ [M.eot] ++ w).length := by simp; omega
        have := hwp ⟨i.1, hi⟩
        simpa [List.getElem_append_left i.2, List.append_assoc] using this
      · have hi : H.length < (H ++ [M.eot] ++ w).length := by simp
        have h1 := hwp ⟨H.length, hi⟩
        have hget : (H ++ [M.eot] ++ w).get ⟨H.length, hi⟩ = M.eot := by
          simp [List.get_eq_getElem]
        rw [hget] at h1
        simp [h1]
  have hnull_compl : μ {ω | ¬ (eosStoppingTime ω < ⊤)} = 0 := by
    simpa [ae_iff] using hae_fin
  have hnull_diff : μ (emitsThinkingRouteEvent M.eot H \ (emitsOutputEvent H ∪ E_eot)) = 0 :=
    measure_mono_null hdiff_null hnull_compl
  have hsub_union_diff :
      emitsThinkingRouteEvent M.eot H ⊆
        (emitsOutputEvent H ∪ E_eot) ∪
          (emitsThinkingRouteEvent M.eot H \ (emitsOutputEvent H ∪ E_eot)) := by
    intro ω hω
    by_cases h : ω ∈ emitsOutputEvent H ∪ E_eot
    · exact Or.inl h
    · exact Or.inr ⟨hω, h⟩
  have hμ_eq : μ (emitsThinkingRouteEvent M.eot H) = μ (emitsOutputEvent H ∪ E_eot) := by
    apply le_antisymm
    · calc
        μ (emitsThinkingRouteEvent M.eot H)
            ≤ μ ((emitsOutputEvent H ∪ E_eot) ∪
                (emitsThinkingRouteEvent M.eot H \ (emitsOutputEvent H ∪ E_eot))) :=
              measure_mono hsub_union_diff
        _ ≤ μ (emitsOutputEvent H ∪ E_eot) +
              μ (emitsThinkingRouteEvent M.eot H \ (emitsOutputEvent H ∪ E_eot)) :=
              measure_union_le _ _
        _ = μ (emitsOutputEvent H ∪ E_eot) := by rw [hnull_diff, add_zero]
    · exact measure_mono hsub
  have hdisj_top : Disjoint (emitsOutputEvent H) E_eot := by
    rw [Set.disjoint_iUnion_right]
    intro w
    apply pairwise_disjoint_emitsOutputEvent
    intro heq
    have := congr_arg List.length heq
    simp at this
  have hdisj_w : Pairwise (Disjoint on fun w : List Sigma ↦ emitsOutputEvent (H ++ [M.eot] ++ w)) :=
    fun w₁ w₂ hne ↦ pairwise_disjoint_emitsOutputEvent fun heq ↦
      hne (List.append_cancel_left heq)
  have hμ_eot :
      μ E_eot =
        (∏ i : Fin H.length, M.model.nextProb (y ++ H.take i.1) (some (H.get i))) *
          M.model.nextProb (y ++ H) (some M.eot) := by
    rw [measure_iUnion hdisj_w fun w ↦ measurableSet_emitsOutputEvent_thinking_aux _]
    have hterm :
        ∀ w : List Sigma,
          μ (emitsOutputEvent (H ++ [M.eot] ++ w)) =
            ((∏ i : Fin H.length, M.model.nextProb (y ++ H.take i.1) (some (H.get i))) *
              M.model.nextProb (y ++ H) (some M.eot)) *
              M.model.seqProb (y ++ H ++ [M.eot]) w := by
      intro w
      rw [M.model.trajMeasure_emitsOutputEvent y (H ++ [M.eot] ++ w), List.append_assoc,
        seqProb_append M y H ([M.eot] ++ w), List.singleton_append,
        M.model.seqProb_cons (y ++ H) M.eot w, List.append_assoc, mul_assoc]
    simp_rw [hterm, ENNReal.tsum_mul_left, M.model.tsum_seqProb (y ++ H ++ [M.eot]), mul_one]
  rw [rolloutProb_def]
  dsimp only
  change μ (emitsThinkingRouteEvent M.eot H) = _
  rw [hμ_eq, measure_union hdisj_top
    (MeasurableSet.iUnion fun w ↦ measurableSet_emitsOutputEvent_thinking_aux _),
    M.model.trajMeasure_emitsOutputEvent y H, M.model.seqProb_def y H, hμ_eot, add_comm, mul_add]

/-- Almost-sure termination of the thinking stage (`EOT` or `EOS`), proved from proper termination
of the underlying autoregressive LLM `M` (`thinkingStopTime ≤ eosStoppingTime < ⊤`). -/
theorem hasSum_rolloutProb (y : List Sigma) : HasSum (M.rolloutProb y) 1 := by
  let _ : MeasurableSpace (NextToken Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
  have hdisj := pairwise_disjoint_emitsThinkingRouteEvent (Sigma := Sigma) M.eot
  have hmeas : ∀ H : List Sigma, MeasurableSet (emitsThinkingRouteEvent M.eot H) :=
    M.measurableSet_emitsThinkingRouteEvent_aux
  have hmeas_union : MeasurableSet (⋃ H : List Sigma, emitsThinkingRouteEvent M.eot H) :=
    MeasurableSet.iUnion hmeas
  have hae : (⋃ H : List Sigma, emitsThinkingRouteEvent M.eot H) ∈
      ae (llmTrajMeasure M.model.nextProb y) := by
    rw [iUnion_emitsThinkingRouteEvent]
    filter_upwards [M.model.ae_terminates y] with ω hω
    exact (thinkingStopTime_le_eosStoppingTime M.eot ω).trans_lt hω
  have hprob_one :
      llmTrajMeasure M.model.nextProb y (⋃ H : List Sigma, emitsThinkingRouteEvent M.eot H) = 1 :=
    (mem_ae_iff_prob_eq_one hmeas_union).mp hae
  have htsum : (∑' H : List Sigma, M.rolloutProb y H) = 1 := by
    rw [← hprob_one, measure_iUnion hdisj hmeas]
    rfl
  rw [← htsum]
  exact CompleteLattice.summable.hasSum

theorem tsum_rolloutProb (y : List Sigma) : (∑' H : List Sigma, M.rolloutProb y H) = 1 :=
  (M.hasSum_rolloutProb y).tsum_eq

/-- Normalized probability distribution `PMF (List Sigma)` over thinking routes `H^y` induced by a
random rollout of `M` in context `y`. -/
noncomputable def rolloutPMF (y : List Sigma) : PMF (List Sigma) :=
  ⟨M.rolloutProb y, M.hasSum_rolloutProb y⟩

@[simp]
theorem rolloutPMF_apply (y H : List Sigma) : M.rolloutPMF y H = M.rolloutProb y H := by
  rfl

/-- Under `expected_tokens_lt_top`, the expected thinking-route length `∑' H, |H| · rolloutProb y H`
is finite. -/
theorem tsum_length_mul_rolloutProb_lt_top (y : List Sigma) :
    (∑' H : List Sigma, (H.length : ℝ≥0∞) * M.rolloutProb y H) < ⊤ := by
  let _ : MeasurableSpace (NextToken Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
  let μ := llmTrajMeasure M.model.nextProb y
  have hfin : (∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂μ) < ⊤ := M.model.expected_tokens_lt_top y
  have hpunct :
      ∀ ω : ℕ → NextToken Sigma,
        (∑' H : List Sigma,
          (emitsThinkingRouteEvent M.eot H).indicator (fun _ ↦ (H.length : ℝ≥0∞)) ω) ≤
          (eosStoppingTime ω : ℝ≥0∞) := by
    intro ω
    by_cases hex : ∃ H : List Sigma, ω ∈ emitsThinkingRouteEvent M.eot H
    · rcases hex with ⟨H₀, hH₀⟩
      rw [tsum_eq_single H₀]
      · rw [Set.indicator_of_mem hH₀]
        have hmem := hH₀
        rw [emitsThinkingRouteEvent_def] at hmem
        split_ifs at hmem with he
        · exact hmem.elim
        have hle_eos : (H₀.length : ℕ∞) ≤ eosStoppingTime ω := by
          rw [eosStoppingTime_def]
          refine le_sInf ?_
          rintro _ ⟨k, rfl, hk⟩
          by_contra hlt
          rw [not_le] at hlt
          have hlt' : k < H₀.length := ENat.natCast_lt_natCast.mp hlt
          have := hmem.1 ⟨k, hlt'⟩
          rw [hk] at this
          cases this
        exact_mod_cast hle_eos
      · intro H hne
        have hnot : ω ∉ emitsThinkingRouteEvent M.eot H :=
          Set.disjoint_left.mp (pairwise_disjoint_emitsThinkingRouteEvent M.eot hne.symm) hH₀
        exact Set.indicator_of_notMem hnot _
    · push Not at hex
      simp [Set.indicator_of_notMem (hex _)]
  have hle :
      (∑' H : List Sigma, (H.length : ℝ≥0∞) * M.rolloutProb y H) ≤
        ∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂μ := by
    calc
      (∑' H : List Sigma, (H.length : ℝ≥0∞) * M.rolloutProb y H)
          = ∑' H : List Sigma,
              ∫⁻ ω, (emitsThinkingRouteEvent M.eot H).indicator (fun _ ↦ (H.length : ℝ≥0∞)) ω
                ∂μ := by
            refine tsum_congr fun H ↦ ?_
            rw [lintegral_indicator (M.measurableSet_emitsThinkingRouteEvent_aux H),
              lintegral_const, Measure.restrict_apply_univ]
            rfl
      _ = ∫⁻ ω,
            (∑' H : List Sigma,
              (emitsThinkingRouteEvent M.eot H).indicator (fun _ ↦ (H.length : ℝ≥0∞)) ω) ∂μ := by
            rw [lintegral_tsum]
            intro H
            exact (measurable_const.indicator
              (M.measurableSet_emitsThinkingRouteEvent_aux H)).aemeasurable
      _ ≤ ∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂μ := lintegral_mono hpunct
  exact hle.trans_lt hfin

end WithDecidableEq

end ThinkingLLM

/-! ### Subsection 3.2: Token-Equivalent Time & Realized-Thought Levin Complexity -/

/-- A **token-equivalent time function**: a family
`κ_{y,z} : ℕ → [1, ∞)`, indexed by contexts `y ∈ Σ*` and artifacts `z ∈ Σ*`, nondecreasing in the
thinking-token count `t ∈ ℕ`. -/
structure TokenTimeFun (Sigma : Type*) where
  /-- Token-equivalent cost `κ_{y,z}(t) ∈ ℝ` at thinking length `t`. -/
  cost : List Sigma → List Sigma → ℕ → ℝ
  /-- Lower bound `1 ≤ κ_{y,z}(t)` (`κ_{y,z} : ℕ → [1, ∞)`). -/
  one_le : ∀ (y z : List Sigma) (t : ℕ), 1 ≤ cost y z t
  /-- Monotonicity (`κ_{y,z}` is nondecreasing in `t`). -/
  monotone : ∀ (y z : List Sigma), Monotone (cost y z)

namespace TokenTimeFun

variable {Sigma : Type*} (κ : TokenTimeFun Sigma)

theorem cost_pos (y z : List Sigma) (t : ℕ) : 0 < κ.cost y z t :=
  zero_lt_one.trans_le (κ.one_le y z t)

theorem cost_nonneg (y z : List Sigma) (t : ℕ) : 0 ≤ κ.cost y z t :=
  (κ.cost_pos y z t).le

/-- Extended non-negative real value `ENNReal.ofReal (κ_{y,z}(t)) ∈ [1, ∞)`. -/
noncomputable def costENNReal (y z : List Sigma) (t : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (κ.cost y z t)

theorem costENNReal_def (y z : List Sigma) (t : ℕ) :
    κ.costENNReal y z t = ENNReal.ofReal (κ.cost y z t) := by
  rfl

theorem one_le_costENNReal (y z : List Sigma) (t : ℕ) : 1 ≤ κ.costENNReal y z t := by
  rw [costENNReal_def, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (κ.one_le y z t)

theorem costENNReal_ne_top (y z : List Sigma) (t : ℕ) : κ.costENNReal y z t ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem costENNReal_mono (y z : List Sigma) : Monotone (κ.costENNReal y z) :=
  fun _ _ h ↦ ENNReal.ofReal_le_ofReal (κ.monotone y z h)

/-- Base-2 logarithm `log₂ κ_{y,z}(t)` in `ℝ≥0∞`. -/
noncomputable def logCostENNReal (y z : List Sigma) (t : ℕ) : ℝ≥0∞ :=
  log2ENNRealFun (κ.costENNReal y z t)

theorem logCostENNReal_def (y z : List Sigma) (t : ℕ) :
    κ.logCostENNReal y z t = log2ENNRealFun (κ.costENNReal y z t) := by
  rfl

theorem logCostENNReal_eq_ofReal (y z : List Sigma) (t : ℕ) :
    κ.logCostENNReal y z t = ENNReal.ofReal (Real.logb 2 (κ.cost y z t)) := by
  rw [logCostENNReal_def, costENNReal_def, log2ENNRealFun_ofReal (κ.one_le y z t)]

theorem logCostENNReal_ne_top (y z : List Sigma) (t : ℕ) : κ.logCostENNReal y z t ≠ ⊤ := by
  rw [logCostENNReal_eq_ofReal]
  exact ENNReal.ofReal_ne_top

theorem toReal_logCostENNReal (y z : List Sigma) (t : ℕ) :
    (κ.logCostENNReal y z t).toReal = Real.logb 2 (κ.cost y z t) := by
  rw [logCostENNReal_eq_ofReal]
  exact ENNReal.toReal_ofReal (Real.logb_nonneg (by norm_num) (κ.one_le y z t))

theorem logCostENNReal_mono (y z : List Sigma) : Monotone (κ.logCostENNReal y z) := by
  intro a b hab
  rw [logCostENNReal_eq_ofReal, logCostENNReal_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal
    (Real.logb_le_logb_of_le (by norm_num) (κ.cost_pos y z a) (κ.monotone y z hab))

end TokenTimeFun

/-- The **generated-thought** cost convention (`prompt_value_final.tex`, lines 779–787):
`κ^{\mathrm{gen}}_{y,z}(t) = c_pre · |y| + c_dec · (t + 1 + |z EOS|)`, valid whenever `0 ≤ c_pre`
and `1 / 2 ≤ c_dec` (in particular whenever `1 ≤ c_dec`, since `t + 1 + (|z| + 1) ≥ 2`). -/
def generatedThoughtCost {Sigma : Type*} (cPre cDec : ℝ) (hcPre : 0 ≤ cPre)
    (hcDec : (1 / 2 : ℝ) ≤ cDec) : TokenTimeFun Sigma where
  cost y z t := cPre * (y.length : ℝ) + cDec * ((t : ℝ) + 1 + ((z.length + 1 : ℕ) : ℝ))
  one_le y z t := by
    have hy : 0 ≤ cPre * (y.length : ℝ) := mul_nonneg hcPre (Nat.cast_nonneg _)
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hz1 : (1 : ℝ) ≤ ((z.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos z.length
    have ht : (2 : ℝ) ≤ (t : ℝ) + 1 + ((z.length + 1 : ℕ) : ℝ) := by linarith
    have hd : 1 ≤ cDec * ((t : ℝ) + 1 + ((z.length + 1 : ℕ) : ℝ)) := by nlinarith
    linarith
  monotone y z a b hab := by
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have hcDec0 : 0 ≤ cDec := by linarith
    nlinarith

theorem generatedThoughtCost_apply {Sigma : Type*} (cPre cDec : ℝ) (hcPre : 0 ≤ cPre)
    (hcDec : (1 / 2 : ℝ) ≤ cDec) (y z : List Sigma) (t : ℕ) :
    (generatedThoughtCost cPre cDec hcPre hcDec).cost y z t =
      cPre * (y.length : ℝ) + cDec * ((t : ℝ) + 1 + ((z.length + 1 : ℕ) : ℝ)) := by
  rfl

/-- The **prefix-prefill** cost convention (`prompt_value_final.tex`, lines 798–806):
`κ^{\mathrm{pre}}_{y,z}(t) = c_pre · (|y| + t + 1) + c_dec · |z EOS|`, valid whenever `0 ≤ c_pre`,
`0 ≤ c_dec`, and `1 ≤ c_pre + c_dec`. -/
def prefixPrefillCost {Sigma : Type*} (cPre cDec : ℝ) (hcPre : 0 ≤ cPre) (hcDec : 0 ≤ cDec)
    (hsum : 1 ≤ cPre + cDec) : TokenTimeFun Sigma where
  cost y z t := cPre * ((y.length : ℝ) + (t : ℝ) + 1) + cDec * ((z.length + 1 : ℕ) : ℝ)
  one_le y z t := by
    have hy0 : (0 : ℝ) ≤ (y.length : ℝ) := Nat.cast_nonneg _
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ (y.length : ℝ) + (t : ℝ) + 1 := by linarith
    have h2 : (1 : ℝ) ≤ ((z.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos z.length
    nlinarith
  monotone y z a b hab := by
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    nlinarith

theorem prefixPrefillCost_apply {Sigma : Type*} (cPre cDec : ℝ) (hcPre : 0 ≤ cPre)
    (hcDec : 0 ≤ cDec) (hsum : 1 ≤ cPre + cDec) (y z : List Sigma) (t : ℕ) :
    (prefixPrefillCost cPre cDec hcPre hcDec hsum).cost y z t =
      cPre * ((y.length : ℝ) + (t : ℝ) + 1) + cDec * ((z.length + 1 : ℕ) : ℝ) := by
  rfl

namespace ThinkingLLM

variable {Sigma : Type*} [Fintype Sigma] (M : ThinkingLLM Sigma)

/-- Realized-thought a-priori Levin objective at truncation step `t`:
`\widetilde{K}_M(z | y H_{\le t} EOT) + log₂ κ_{y,z}(t)`. -/
noncomputable def aprioriKtTerm (κ : TokenTimeFun Sigma) (y z H : List Sigma) (t : ℕ) : ℝ≥0∞ :=
  M.model.aprioriK (M.outputContext y (routePrefix H t)) z + κ.logCostENNReal y z t

theorem aprioriKtTerm_def (κ : TokenTimeFun Sigma) (y z H : List Sigma) (t : ℕ) :
    M.aprioriKtTerm κ y z H t =
      M.model.aprioriK (M.outputContext y (routePrefix H t)) z + κ.logCostENNReal y z t := by
  rfl

/-- Realized-thought (a-priori) Levin complexity:
`\widetilde{Kt}^\kappa_M(z | y; H) :=
  inf_{t ∈ ℕ} (\widetilde{K}_M(z | y H_{\le t} EOT) + log₂ κ(t))` in `ℝ≥0∞`. -/
noncomputable def aprioriKt (κ : TokenTimeFun Sigma) (y z H : List Sigma) : ℝ≥0∞ :=
  ⨅ t : ℕ, M.aprioriKtTerm κ y z H t

theorem aprioriKt_def (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.aprioriKt κ y z H = ⨅ t : ℕ, M.aprioriKtTerm κ y z H t := by
  rfl

/-- Program-based realized-thought Levin objective at truncation step `t`:
`K_M(z | y H_{\le t} EOT) + log₂ κ_{y,z}(t)` (`prompt_value_final.tex`, lines 842–848). -/
noncomputable def progKtTerm (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) (t : ℕ) : ℝ≥0∞ :=
  M.model.progK ordΓ (M.outputContext y (routePrefix H t)) z + κ.logCostENNReal y z t

theorem progKtTerm_def (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) (t : ℕ) :
    M.progKtTerm ordΓ κ y z H t =
      M.model.progK ordΓ (M.outputContext y (routePrefix H t)) z + κ.logCostENNReal y z t := by
  rfl

/-- Program-based realized-thought Levin complexity (`prompt_value_final.tex`, lines 842–848):
`Kt^\kappa_M(z | y; H) := inf_{t ∈ ℕ} (K_M(z | y H_{\le t} EOT) + log₂ κ(t))`. -/
noncomputable def progKt (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) : ℝ≥0∞ :=
  ⨅ t : ℕ, M.progKtTerm ordΓ κ y z H t

theorem progKt_def (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) :
    M.progKt ordΓ κ y z H = ⨅ t : ℕ, M.progKtTerm ordΓ κ y z H t := by
  rfl

/-- Exact finite-truncation reduction (`prompt_value_final.tex`, lines 834–840):
because `H_{\le t} = H` for all `t ≥ |H|` and `κ_{y,z}` is nondecreasing, the infimum over `t ∈ ℕ`
equals the finite minimum over `t ∈ {0, …, |H|}`. -/
theorem aprioriKt_eq_finset_inf_Iic (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.aprioriKt κ y z H = (Finset.Iic H.length).inf (M.aprioriKtTerm κ y z H) := by
  rw [aprioriKt_def, Finset.inf_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun t ↦ le_iInf fun _ ↦ iInf_le _ t
  · refine le_iInf fun t ↦ ?_
    by_cases ht : t ≤ H.length
    · exact iInf₂_le t (Finset.mem_Iic.mpr ht)
    · have hge : H.length ≤ t := Nat.le_of_not_le ht
      have hterm : M.aprioriKtTerm κ y z H H.length ≤ M.aprioriKtTerm κ y z H t := by
        rw [aprioriKtTerm_def, aprioriKtTerm_def, routePrefix_of_le le_rfl, routePrefix_of_le hge]
        exact add_le_add_right (κ.logCostENNReal_mono y z hge) _
      exact (iInf₂_le H.length (Finset.mem_Iic.mpr le_rfl)).trans hterm

/-- Exact attainment of `aprioriKt` on `{0, …, |H|}`. -/
theorem exists_aprioriKt_eq_term (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    ∃ t ≤ H.length, M.aprioriKt κ y z H = M.aprioriKtTerm κ y z H t := by
  rw [M.aprioriKt_eq_finset_inf_Iic]
  have hne : (Finset.Iic H.length).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf (Finset.Iic H.length) hne
    (M.aprioriKtTerm κ y z H)
  exact ⟨t, Finset.mem_Iic.mp ht, heq⟩

/-- Exact finite-truncation reduction for program-based `Kt^\kappa_M` over `t ∈ {0, …, |H|}`. -/
theorem progKt_eq_finset_inf_Iic (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) :
    M.progKt ordΓ κ y z H = (Finset.Iic H.length).inf (M.progKtTerm ordΓ κ y z H) := by
  rw [progKt_def, Finset.inf_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun t ↦ le_iInf fun _ ↦ iInf_le _ t
  · refine le_iInf fun t ↦ ?_
    by_cases ht : t ≤ H.length
    · exact iInf₂_le t (Finset.mem_Iic.mpr ht)
    · have hge : H.length ≤ t := Nat.le_of_not_le ht
      have hterm : M.progKtTerm ordΓ κ y z H H.length ≤ M.progKtTerm ordΓ κ y z H t := by
        rw [progKtTerm_def, progKtTerm_def, routePrefix_of_le le_rfl, routePrefix_of_le hge]
        exact add_le_add_right (κ.logCostENNReal_mono y z hge) _
      exact (iInf₂_le H.length (Finset.mem_Iic.mpr le_rfl)).trans hterm

/-- Exact attainment of `progKt` on `{0, …, |H|}`. -/
theorem exists_progKt_eq_term (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) :
    ∃ t ≤ H.length, M.progKt ordΓ κ y z H = M.progKtTerm ordΓ κ y z H t := by
  rw [M.progKt_eq_finset_inf_Iic]
  have hne : (Finset.Iic H.length).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf (Finset.Iic H.length) hne
    (M.progKtTerm ordΓ κ y z H)
  exact ⟨t, Finset.mem_Iic.mp ht, heq⟩

end ThinkingLLM

/-! ### Subsection 3.3: Lower `δ`-Quantiles on `[0, ∞]` and Probabilistic Levin Complexity -/

/-- Lower `δ`-quantile `\med_\delta[X] := inf { a ∈ [0, ∞] : μ {ω | X ω ≤ a} ≥ δ }` of an
`ℝ≥0∞`-valued random variable `X` under measure `μ` (`prompt_value_final.tex`, lines 859–866). -/
noncomputable def measureLowerQuantile {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (δ : ℝ≥0∞) (X : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {a : ℝ≥0∞ | δ ≤ μ {ω | X ω ≤ a}}

theorem measureLowerQuantile_def {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω) (δ : ℝ≥0∞)
    (X : Ω → ℝ≥0∞) :
    measureLowerQuantile μ δ X = sInf {a : ℝ≥0∞ | δ ≤ μ {ω | X ω ≤ a}} := by
  rfl

/-- Lower `δ`-quantile `\med_\delta[X]` with respect to a discrete probability mass function `p`
(at real quantile level `δ`, converted via `ENNReal.ofReal δ`). -/
noncomputable def pmfLowerQuantile {α : Type*} (p : PMF α) (δ : ℝ) (X : α → ℝ≥0∞) : ℝ≥0∞ :=
  let _ : MeasurableSpace α := ⊤
  measureLowerQuantile p.toMeasure (ENNReal.ofReal δ) X

theorem pmfLowerQuantile_def {α : Type*} (p : PMF α) (δ : ℝ) (X : α → ℝ≥0∞) :
    pmfLowerQuantile p δ X =
      (let _ : MeasurableSpace α := ⊤
       measureLowerQuantile p.toMeasure (ENNReal.ofReal δ) X) := by
  rfl

/-- Upper threshold inequality `Pr[X < q_δ] ≤ δ` (`prompt_value_final.tex`, Footnote 4, line 1210)
for the lower `δ`-quantile `q_δ = \med_\delta[X]`. -/
theorem measure_lt_lowerQuantile_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (δ : ℝ≥0∞)
    (X : Ω → ℝ≥0∞) :
    μ {ω | X ω < measureLowerQuantile μ δ X} ≤ δ := by
  let q := measureLowerQuantile μ δ X
  cases hq : q with
  | top =>
    have hUnion : {ω : Ω | X ω < ⊤} = ⋃ n : ℕ, {ω : Ω | X ω ≤ (n : ℝ≥0∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lt_top_iff_ne_top]
      constructor
      · intro hne
        refine ⟨⌈(X ω).toReal⌉₊, ?_⟩
        calc
          X ω = ENNReal.ofReal (X ω).toReal := (ENNReal.ofReal_toReal hne).symm
          _ ≤ ENNReal.ofReal (⌈(X ω).toReal⌉₊ : ℝ) :=
            ENNReal.ofReal_le_ofReal (Nat.le_ceil (X ω).toReal)
          _ = (⌈(X ω).toReal⌉₊ : ℝ≥0∞) := ENNReal.ofReal_natCast _
      · rintro ⟨n, hn⟩
        exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hn
    have hmono : Monotone (fun n : ℕ ↦ {ω : Ω | X ω ≤ (n : ℝ≥0∞)}) :=
      fun m n hmn _ hω ↦ Set.mem_ofPred_eq.mpr (hω.trans (by exact_mod_cast hmn))
    have hle_δ : ∀ n : ℕ, μ {ω : Ω | X ω ≤ (n : ℝ≥0∞)} ≤ δ := by
      intro n
      by_contra hgt
      rw [not_le] at hgt
      have hq_le : q ≤ (n : ℝ≥0∞) := sInf_le hgt.le
      rw [hq] at hq_le
      exact ENNReal.natCast_ne_top n (top_le_iff.mp hq_le)
    have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [show measureLowerQuantile μ δ X = ⊤ from hq, hUnion]
    exact le_of_tendsto' htend hle_δ
  | coe r =>
    by_cases hr0 : r = 0
    · subst hr0
      simp [show measureLowerQuantile μ δ X = 0 from hq]
    · have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
      let a : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((r : ℝ) - (r : ℝ) / (n + 2 : ℝ))
      have ha_lt : ∀ n : ℕ, a n < (r : ℝ≥0∞) := by
        intro n
        rw [← ENNReal.ofReal_coe_nnreal]
        apply (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr
        have hdiv_pos : (0 : ℝ) < (r : ℝ) / (n + 2 : ℝ) := div_pos hr_pos (by positivity)
        linarith
      have hUnion : {ω : Ω | X ω < (r : ℝ≥0∞)} = ⋃ n : ℕ, {ω : Ω | X ω ≤ a n} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hlt
          have hω_ne_top : X ω ≠ ⊤ := ne_top_of_lt hlt
          have hltR : (X ω).toReal < (r : ℝ) := by
            have := (ENNReal.toReal_lt_toReal hω_ne_top ENNReal.coe_ne_top).mpr hlt
            simpa using this
          obtain ⟨n, hn⟩ := exists_nat_gt ((r : ℝ) / ((r : ℝ) - (X ω).toReal))
          refine ⟨n, ?_⟩
          rw [← ENNReal.ofReal_toReal hω_ne_top]
          apply ENNReal.ofReal_le_ofReal
          have hgap_pos : 0 < (r : ℝ) - (X ω).toReal := sub_pos.mpr hltR
          have hn2 : (r : ℝ) / ((r : ℝ) - (X ω).toReal) < (n + 2 : ℝ) := by linarith
          have hdiv_lt : (r : ℝ) / (n + 2 : ℝ) < (r : ℝ) - (X ω).toReal := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
            have := (div_lt_iff₀ hgap_pos).mp hn2
            linarith
          linarith
        · rintro ⟨n, hn⟩
          exact hn.trans_lt (ha_lt n)
      have hmono : Monotone (fun n : ℕ ↦ {ω : Ω | X ω ≤ a n}) := by
        intro m n hmn ω hω
        refine Set.mem_ofPred_eq.mpr (hω.trans (ENNReal.ofReal_le_ofReal ?_))
        have hdiv : (r : ℝ) / (n + 2 : ℝ) ≤ (r : ℝ) / (m + 2 : ℝ) := by
          apply div_le_div_of_nonneg_left hr_pos.le (by positivity)
          have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
          linarith
        linarith
      have hle_δ : ∀ n : ℕ, μ {ω : Ω | X ω ≤ a n} ≤ δ := by
        intro n
        by_contra hgt
        rw [not_le] at hgt
        have hq_le : q ≤ a n := sInf_le hgt.le
        rw [hq] at hq_le
        exact (ha_lt n).not_ge hq_le
      have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
      rw [show measureLowerQuantile μ δ X = (r : ℝ≥0∞) from hq, hUnion]
      exact le_of_tendsto' htend hle_δ

/-- Lower threshold inequality `δ ≤ Pr[X ≤ q_δ]` (`prompt_value_final.tex`, Footnote 4, line 1210)
for the lower `δ`-quantile `q_δ = \med_\delta[X]` of a measurable random variable `X` under a
probability measure `μ` when `δ ≤ 1`. -/
theorem le_measure_le_lowerQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {δ : ℝ≥0∞} (hδ : δ ≤ 1) {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    δ ≤ μ {ω | X ω ≤ measureLowerQuantile μ δ X} := by
  let q := measureLowerQuantile μ δ X
  by_cases htop : q = ⊤
  · rw [show measureLowerQuantile μ δ X = ⊤ from htop]
    simpa using hδ
  · let b : ℕ → ℝ≥0∞ := fun n ↦ q + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hq_lt : ∀ n, q < b n := by
      intro n
      have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      exact ENNReal.lt_add_right htop hpos.ne'
    have hb_ge_δ : ∀ n, δ ≤ μ {ω | X ω ≤ b n} := by
      intro n
      by_contra hlt
      rw [not_le] at hlt
      have hq_le : b n ≤ q := by
        refine le_sInf ?_
        intro a ha
        by_contra hab
        rw [not_le] at hab
        have hsub : {ω | X ω ≤ a} ⊆ {ω | X ω ≤ b n} := fun ω hω ↦ hω.trans hab.le
        exact hlt.not_ge (ha.trans (measure_mono hsub))
      exact (hq_lt n).not_ge hq_le
    have hanti : Antitone (fun n ↦ {ω | X ω ≤ b n}) := by
      intro m n hmn ω hω
      change X ω ≤ b m
      have hω' : X ω ≤ b n := hω
      refine hω'.trans (add_le_add_right (ENNReal.inv_le_inv.mpr ?_) q)
      exact_mod_cast Nat.add_le_add_right hmn 1
    have hInter : (⋂ n : ℕ, {ω | X ω ≤ b n}) = {ω | X ω ≤ q} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hall
        have htend0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
          ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        have htend : Tendsto b atTop (𝓝 q) := by
          simpa [b] using tendsto_const_nhds.add htend0
        exact ge_of_tendsto' htend hall
      · intro hω n
        exact hω.trans (hq_lt n).le
    have hmeas : ∀ n, NullMeasurableSet {ω | X ω ≤ b n} μ :=
      fun n ↦ (hX measurableSet_Iic).nullMeasurableSet
    have hfin : ∃ n, μ {ω | X ω ≤ b n} ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
    have htend := tendsto_measure_iInter_atTop hmeas hanti hfin
    rw [hInter] at htend
    exact ge_of_tendsto' htend hb_ge_δ

theorem measureLowerQuantile_le_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {δ : ℝ≥0∞} (hδ : δ ≤ 1) {X : Ω → ℝ≥0∞} (hX : Measurable X)
    {b : ℝ≥0∞} :
    measureLowerQuantile μ δ X ≤ b ↔ δ ≤ μ {ω | X ω ≤ b} := by
  constructor
  · intro hle
    exact (le_measure_le_lowerQuantile μ hδ hX).trans
      (measure_mono fun ω hω ↦ hω.trans hle)
  · intro hb
    exact sInf_le hb

/-- Almost-sure monotonicity of lower `δ`-quantiles (`prompt_value_final.tex`, Footnote 3,
lines 953–958): if `X ≤ᵐ[μ] Y`, then `\med_\delta[X] ≤ \med_\delta[Y]`. -/
theorem measureLowerQuantile_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (δ : ℝ≥0∞) {X Y : Ω → ℝ≥0∞} (hXY : X ≤ᵐ[μ] Y) :
    measureLowerQuantile μ δ X ≤ measureLowerQuantile μ δ Y := by
  rw [measureLowerQuantile_def, measureLowerQuantile_def]
  apply sInf_le_sInf
  intro a ha
  have hsub : {ω | Y ω ≤ a} ⊆ {ω | X ω ≤ a} ∪ {ω | ¬ (X ω ≤ Y ω)} := by
    intro ω hY
    by_cases hle : X ω ≤ Y ω
    · exact Or.inl (hle.trans hY)
    · exact Or.inr hle
  have hnull : μ {ω | ¬ (X ω ≤ Y ω)} = 0 := ae_iff.mp hXY
  calc
    δ ≤ μ {ω | Y ω ≤ a} := ha
    _ ≤ μ ({ω | X ω ≤ a} ∪ {ω | ¬ (X ω ≤ Y ω)}) := measure_mono hsub
    _ ≤ μ {ω | X ω ≤ a} + μ {ω | ¬ (X ω ≤ Y ω)} := measure_union_le _ _
    _ = μ {ω | X ω ≤ a} := by rw [hnull, add_zero]

theorem measureLowerQuantile_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (δ : ℝ≥0∞)
    {X Y : Ω → ℝ≥0∞} (hXY : ∀ ω, X ω ≤ Y ω) :
    measureLowerQuantile μ δ X ≤ measureLowerQuantile μ δ Y :=
  measureLowerQuantile_mono_ae δ (Eventually.of_forall hXY)

theorem measureLowerQuantile_mono_level {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) (X : Ω → ℝ≥0∞) :
    measureLowerQuantile μ δ₁ X ≤ measureLowerQuantile μ δ₂ X := by
  rw [measureLowerQuantile_def, measureLowerQuantile_def]
  exact sInf_le_sInf fun _ ha ↦ hδ.trans ha

/-- Exact shift equivariance `\med_\delta[X + c] = \med_\delta[X] + c` when `0 < δ` and `c ≠ ⊤`. -/
theorem measureLowerQuantile_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (X : Ω → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    measureLowerQuantile μ δ (fun ω ↦ X ω + c) = measureLowerQuantile μ δ X + c := by
  apply le_antisymm
  · by_cases hne : {a : ℝ≥0∞ | δ ≤ μ {ω | X ω ≤ a}}.Nonempty
    · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      have hcb : c < b := lt_of_le_of_lt le_add_self hb
      have hlt : measureLowerQuantile μ δ X < b - c := by
        by_contra hge
        rw [not_lt] at hge
        have hb_le : b ≤ measureLowerQuantile μ δ X + c := by
          calc
            b = b - c + c := (tsub_add_cancel_of_le hcb.le).symm
            _ ≤ measureLowerQuantile μ δ X + c := by gcongr
        exact hb.not_ge hb_le
      rw [measureLowerQuantile_def] at hlt
      obtain ⟨a, ha_mem, ha_lt⟩ := sInf_lt_iff.mp hlt
      have hac : a + c ≤ b := by
        have ha_le : a ≤ b - c := ha_lt.le
        calc
          a + c ≤ b - c + c := by gcongr
          _ = b := tsub_add_cancel_of_le hcb.le
      have hsub : {ω | X ω ≤ a} ⊆ {ω | X ω + c ≤ b} :=
        fun ω (hω : X ω ≤ a) ↦ (by gcongr : X ω + c ≤ a + c).trans hac
      exact sInf_le (ha_mem.trans (measure_mono hsub))
    · have htop : measureLowerQuantile μ δ X = ⊤ := by
        rw [measureLowerQuantile_def, Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty]
      rw [htop, top_add]
      exact le_top
  · refine le_sInf ?_
    intro b hb
    have hb' : δ ≤ μ {ω | X ω + c ≤ b} := hb
    by_cases hcb : c ≤ b
    · have hsub : {ω | X ω + c ≤ b} ⊆ {ω | X ω ≤ b - c} :=
        fun ω (hω : X ω + c ≤ b) ↦ ENNReal.le_sub_of_add_le_right hc hω
      have hmem : δ ≤ μ {ω | X ω ≤ b - c} := hb'.trans (measure_mono hsub)
      have hq : measureLowerQuantile μ δ X ≤ b - c := sInf_le hmem
      calc
        measureLowerQuantile μ δ X + c ≤ b - c + c := by gcongr
        _ = b := tsub_add_cancel_of_le hcb
    · rw [not_le] at hcb
      have hempty : {ω | X ω + c ≤ b} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hcb.trans_le le_add_self
      rw [hempty, measure_empty] at hb'
      exact (hδ0.not_ge hb').elim

/-- Commutation of lower `δ`-quantiles with base-2 exponentiation (`prompt_value_final.tex`,
Footnote 5, lines 1378–1383): when `0 < δ`, `2^{\med_\delta[X]} = \med_\delta[2^X]`. -/
theorem exp2ENNRealFun_measureLowerQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (X : Ω → ℝ≥0∞) :
    exp2ENNRealFun (measureLowerQuantile μ δ X) =
      measureLowerQuantile μ δ (fun ω ↦ exp2ENNRealFun (X ω)) := by
  apply le_antisymm
  · refine le_sInf ?_
    intro b hb
    have hb' : δ ≤ μ {ω | exp2ENNRealFun (X ω) ≤ b} := hb
    by_cases hb1 : 1 ≤ b
    · have hset : {ω | exp2ENNRealFun (X ω) ≤ b} = {ω | X ω ≤ log2ENNRealFun b} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [← exp2ENNRealFun_log2ENNRealFun hb1, exp2ENNRealFun_strictMono.le_iff_le,
          log2ENNRealFun_exp2ENNRealFun]
      rw [hset] at hb'
      have hq : measureLowerQuantile μ δ X ≤ log2ENNRealFun b := sInf_le hb'
      exact (exp2ENNRealFun_strictMono.monotone hq).trans_eq (exp2ENNRealFun_log2ENNRealFun hb1)
    · rw [not_le] at hb1
      have hempty : {ω | exp2ENNRealFun (X ω) ≤ b} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hb1.trans_le (one_le_exp2ENNRealFun (X ω))
      rw [hempty, measure_empty] at hb'
      exact (hδ0.not_ge hb').elim
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hb1 : 1 < b := (one_le_exp2ENNRealFun _).trans_lt hb
    have hlog_gt : measureLowerQuantile μ δ X < log2ENNRealFun b := by
      by_contra hle
      rw [not_lt] at hle
      exact hb.not_ge ((exp2ENNRealFun_log2ENNRealFun hb1.le).symm.trans_le
        (exp2ENNRealFun_strictMono.monotone hle))
    rw [measureLowerQuantile_def] at hlog_gt
    obtain ⟨a, ha_mem, ha_lt⟩ := sInf_lt_iff.mp hlog_gt
    have hexp_le : exp2ENNRealFun a ≤ b :=
      (exp2ENNRealFun_strictMono.monotone ha_lt.le).trans_eq
        (exp2ENNRealFun_log2ENNRealFun hb1.le)
    have hsub : {ω | X ω ≤ a} ⊆ {ω | exp2ENNRealFun (X ω) ≤ b} :=
      fun ω (hω : X ω ≤ a) ↦ (exp2ENNRealFun_strictMono.monotone hω).trans hexp_le
    exact sInf_le (ha_mem.trans (measure_mono hsub))

/-- Inverse commutation with `log2ENNRealFun` for random variables `Y : Ω → [1, ∞]` when `0 < δ`:
`\med_\delta[log₂ Y] = log₂(\med_\delta[Y])`. -/
theorem log2ENNRealFun_measureLowerQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) {Y : Ω → ℝ≥0∞} (hY : ∀ ω, 1 ≤ Y ω) :
    log2ENNRealFun (measureLowerQuantile μ δ Y) =
      measureLowerQuantile μ δ (fun ω ↦ log2ENNRealFun (Y ω)) := by
  have hY_eq : Y = fun ω ↦ exp2ENNRealFun (log2ENNRealFun (Y ω)) := by
    funext ω
    exact (exp2ENNRealFun_log2ENNRealFun (hY ω)).symm
  conv_lhs => rw [hY_eq]
  rw [← exp2ENNRealFun_measureLowerQuantile μ hδ0, log2ENNRealFun_exp2ENNRealFun]

/-- Specialization of `measure_lt_lowerQuantile_le` to `pmfLowerQuantile`. -/
theorem pmf_lt_lowerQuantile_le {α : Type*} (p : PMF α) (δ : ℝ) (X : α → ℝ≥0∞) :
    (let _ : MeasurableSpace α := ⊤
     p.toMeasure {a | X a < pmfLowerQuantile p δ X}) ≤ ENNReal.ofReal δ := by
  let _ : MeasurableSpace α := ⊤
  rw [pmfLowerQuantile_def]
  exact measure_lt_lowerQuantile_le p.toMeasure (ENNReal.ofReal δ) X

/-- Specialization of `le_measure_le_lowerQuantile` to `pmfLowerQuantile` for countable discrete
types (such as `List Sigma`). -/
theorem le_pmf_le_lowerQuantile {α : Type*} [Countable α] (p : PMF α) {δ : ℝ} (hδ : δ ≤ 1)
    (X : α → ℝ≥0∞) :
    ENNReal.ofReal δ ≤
      (let _ : MeasurableSpace α := ⊤
       p.toMeasure {a | X a ≤ pmfLowerQuantile p δ X}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  rw [pmfLowerQuantile_def]
  have hδ' : ENNReal.ofReal δ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hδ
  exact le_measure_le_lowerQuantile p.toMeasure hδ' (measurable_of_countable X)

theorem pmfLowerQuantile_mono {α : Type*} (p : PMF α) (δ : ℝ) {X Y : α → ℝ≥0∞}
    (hXY : ∀ a, X a ≤ Y a) :
    pmfLowerQuantile p δ X ≤ pmfLowerQuantile p δ Y := by
  let _ : MeasurableSpace α := ⊤
  exact measureLowerQuantile_mono p.toMeasure (ENNReal.ofReal δ) hXY

theorem pmfLowerQuantile_mono_level {α : Type*} (p : PMF α) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (X : α → ℝ≥0∞) :
    pmfLowerQuantile p δ₁ X ≤ pmfLowerQuantile p δ₂ X := by
  let _ : MeasurableSpace α := ⊤
  exact measureLowerQuantile_mono_level p.toMeasure (ENNReal.ofReal_le_ofReal hδ) X

theorem pmfLowerQuantile_add_const {α : Type*} (p : PMF α) {δ : ℝ} (hδ0 : 0 < δ)
    (X : α → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    pmfLowerQuantile p δ (fun a ↦ X a + c) = pmfLowerQuantile p δ X + c := by
  let _ : MeasurableSpace α := ⊤
  exact measureLowerQuantile_add_const p.toMeasure (ENNReal.ofReal_pos.mpr hδ0) X hc

theorem exp2ENNRealFun_pmfLowerQuantile {α : Type*} (p : PMF α) {δ : ℝ} (hδ0 : 0 < δ)
    (X : α → ℝ≥0∞) :
    exp2ENNRealFun (pmfLowerQuantile p δ X) =
      pmfLowerQuantile p δ (fun a ↦ exp2ENNRealFun (X a)) := by
  let _ : MeasurableSpace α := ⊤
  exact exp2ENNRealFun_measureLowerQuantile p.toMeasure (ENNReal.ofReal_pos.mpr hδ0) X

theorem log2ENNRealFun_pmfLowerQuantile {α : Type*} (p : PMF α) {δ : ℝ} (hδ0 : 0 < δ)
    {Y : α → ℝ≥0∞} (hY : ∀ a, 1 ≤ Y a) :
    log2ENNRealFun (pmfLowerQuantile p δ Y) =
      pmfLowerQuantile p δ (fun a ↦ log2ENNRealFun (Y a)) := by
  let _ : MeasurableSpace α := ⊤
  exact log2ENNRealFun_measureLowerQuantile p.toMeasure (ENNReal.ofReal_pos.mpr hδ0) hY

/-! ### Subsections 3.3–3.4: `\pKtt`, `\pKt`, and Thinking Prompt Value -/

namespace ThinkingLLM

variable {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma] (M : ThinkingLLM Sigma)

/-- LLM-relative probabilistic (a-priori) Levin complexity:
`\pKtt^\kappa_{M,\delta}(z | y) := \med_\delta[\widetilde{Kt}^\kappa_M(z | y; H^y)]` over `H^y ~
rolloutPMF y`. -/
noncomputable def pKtt (κ : TokenTimeFun Sigma) (δ : ℝ) (y z : List Sigma) : ℝ≥0∞ :=
  pmfLowerQuantile (M.rolloutPMF y) δ (M.aprioriKt κ y z)

theorem pKtt_def (κ : TokenTimeFun Sigma) (δ : ℝ) (y z : List Sigma) :
    M.pKtt κ δ y z = pmfLowerQuantile (M.rolloutPMF y) δ (M.aprioriKt κ y z) := by
  rfl

/-- Unprompted probabilistic a-priori Levin complexity `\pKtt^\kappa_{M,\delta}(z) :=
\pKtt^\kappa_{M,\delta}(z | ε)`. -/
noncomputable def unpromptedPKtt (κ : TokenTimeFun Sigma) (δ : ℝ) (z : List Sigma) : ℝ≥0∞ :=
  M.pKtt κ δ [] z

theorem unpromptedPKtt_def (κ : TokenTimeFun Sigma) (δ : ℝ) (z : List Sigma) :
    M.unpromptedPKtt κ δ z = M.pKtt κ δ [] z := by
  rfl

@[simp]
theorem unpromptedPKtt_apply (κ : TokenTimeFun Sigma) (δ : ℝ) (z : List Sigma) :
    M.unpromptedPKtt κ δ z = M.pKtt κ δ [] z := by
  rfl

/-- Program-based probabilistic Levin complexity:
`\pKt^\kappa_{M,\delta}(z | y) := \med_\delta[Kt^\kappa_M(z | y; H^y)]`. -/
noncomputable def pKt (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma) (δ : ℝ)
    (y z : List Sigma) : ℝ≥0∞ :=
  pmfLowerQuantile (M.rolloutPMF y) δ (M.progKt ordΓ κ y z)

theorem pKt_def (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma) (δ : ℝ)
    (y z : List Sigma) :
    M.pKt ordΓ κ δ y z = pmfLowerQuantile (M.rolloutPMF y) δ (M.progKt ordΓ κ y z) := by
  rfl

/-- Unprompted program-based probabilistic Levin complexity `\pKt^\kappa_{M,\delta}(z) :=
\pKt^\kappa_{M,\delta}(z | ε)`. -/
noncomputable def unpromptedPKt (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (δ : ℝ) (z : List Sigma) : ℝ≥0∞ :=
  M.pKt ordΓ κ δ [] z

theorem unpromptedPKt_def (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma) (δ : ℝ)
    (z : List Sigma) :
    M.unpromptedPKt ordΓ κ δ z = M.pKt ordΓ κ δ [] z := by
  rfl

@[simp]
theorem unpromptedPKt_apply (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma) (δ : ℝ)
    (z : List Sigma) :
    M.unpromptedPKt ordΓ κ δ z = M.pKt ordΓ κ δ [] z := by
  rfl

/-- Thinking prompt value:
`\widetilde{Val}^\kappa_{M,\delta}(p; z) := \pKtt^\kappa_{M,\delta}(z) -
\pKtt^\kappa_{M,\delta}(z | p)` (meaningful in `ℝ` whenever both complexities are `< ⊤`). -/
noncomputable def thinkingAprioriVal (κ : TokenTimeFun Sigma) (δ : ℝ) (p z : List Sigma) : ℝ :=
  (M.unpromptedPKtt κ δ z).toReal - (M.pKtt κ δ p z).toReal

theorem thinkingAprioriVal_def (κ : TokenTimeFun Sigma) (δ : ℝ) (p z : List Sigma) :
    M.thinkingAprioriVal κ δ p z =
      (M.unpromptedPKtt κ δ z).toReal - (M.pKtt κ δ p z).toReal := by
  rfl

/-- Program-based thinking prompt value:
`Val^\kappa_{M,\delta}(p; z) := \pKt^\kappa_{M,\delta}(z) - \pKt^\kappa_{M,\delta}(z | p)`. -/
noncomputable def thinkingProgVal (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (δ : ℝ) (p z : List Sigma) : ℝ :=
  (M.unpromptedPKt ordΓ κ δ z).toReal - (M.pKt ordΓ κ δ p z).toReal

theorem thinkingProgVal_def (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma) (δ : ℝ)
    (p z : List Sigma) :
    M.thinkingProgVal ordΓ κ δ p z =
      (M.unpromptedPKt ordΓ κ δ z).toReal - (M.pKt ordΓ κ δ p z).toReal := by
  rfl

end ThinkingLLM

end Papers.arxiv_2608_16438
