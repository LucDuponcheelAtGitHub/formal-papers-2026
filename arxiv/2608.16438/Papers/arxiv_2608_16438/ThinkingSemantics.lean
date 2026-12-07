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

public import Papers.arxiv_2608_16438.NonThinking
public import Papers.arxiv_2608_16438.ThinkingDefs

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Program Semantics of `\pKtt` and Bounded-Horizon LLM Constructors

This module formalizes Subsection 3.4 of Rafael Pass, *"The Value
of a Prompt: An LLM-Relative Kolmogorov-Complexity Approach"* (`arXiv:2608.16438v2`), under
standard Lean axioms, together with cylinder-sum and bounded-horizon constructors for
`AutoregressiveLLM` used in downstream verified-acceptance and qualitative witness constructions.

## Main declarations

* `Papers.arxiv_2608_16438.ThinkingLLM.aprioriKt_le_progKt`,
  `ThinkingLLM.progKt_lt_aprioriKt_add_two`, `ThinkingLLM.progKt_ne_top_iff_aprioriKt_ne_top`,
  `ThinkingLLM.pKtt_le_pKt`, `ThinkingLLM.pKt_le_pKtt_add_two`,
  `ThinkingLLM.pKt_ne_top_iff_pKtt_ne_top`, `ThinkingLLM.prop_pkt_semantics_complexity`,
  `ThinkingLLM.prop_pkt_semantics_promptVal`: realized-thought and probabilistic program semantics
  within two bits.
* `Papers.arxiv_2608_16438.exp2ENNRealFun_iInf`, `log2ENNRealFun_iInf`,
  `one_le_pmfLowerQuantile_of_one_le`, `toReal_log2ENNRealFun_of_one_le`: auxiliary extended
  base-2 infimum and lower-quantile bounds.
* `Papers.arxiv_2608_16438.rawPrefixProb`, `rawSeqProb`, `mkAutoregressiveLLMOfRawSeqProb`,
  `mkBoundedAutoregressiveLLM`: cylinder-sum and finite-horizon constructors for
  `AutoregressiveLLM`.

## Source correspondence

* `prompt_value_final.tex`, Proposition `\label{prop:pkt-semantics}` (lines 916–981).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Subsection 3.4: Program Semantics -/

namespace ThinkingLLM

section RealizedKtSemantics

variable {Sigma : Type*} [Fintype Sigma] (M : ThinkingLLM Sigma)

/-- Unconditional lower bound `\widetilde{Kt}^\kappa_M(z | y; H) ≤ Kt^\kappa_M(z | y; H)` on
realized-thought Levin complexity (`prompt_value_final.tex`, lines 948–950). -/
theorem aprioriKt_le_progKt (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    (y z H : List Sigma) : M.aprioriKt κ y z H ≤ M.progKt ordΓ κ y z H := by
  rw [M.aprioriKt_def, M.progKt_def]; refine iInf_mono fun t ↦ ?_
  rw [M.aprioriKtTerm_def, M.progKtTerm_def]; gcongr; exact M.model.aprioriK_le_progK ordΓ _ z

/-- Strict two-bit upper bound `Kt^\kappa_M(z | y; H) < \widetilde{Kt}^\kappa_M(z | y; H) + 2`
whenever `\widetilde{Kt}^\kappa_M(z | y; H) ≠ ⊤`, preserved by exact attainment of the finite
prefix minimum (`prompt_value_final.tex`, lines 944–952). -/
theorem progKt_lt_aprioriKt_add_two (ordΓ : LinearOrder (NextToken Sigma))
    (κ : TokenTimeFun Sigma) {y z H : List Sigma} (hfin : M.aprioriKt κ y z H ≠ ⊤) :
    M.progKt ordΓ κ y z H < M.aprioriKt κ y z H + 2 := by
  obtain ⟨t₀, _, ht₀⟩ := M.exists_aprioriKt_eq_term κ y z H
  have ht_fin : M.aprioriKtTerm κ y z H t₀ ≠ ⊤ := ht₀ ▸ hfin
  rw [M.aprioriKtTerm_def] at ht_fin
  have hs : 0 < M.model.seqProb (M.outputContext y (routePrefix H t₀)) z :=
    pos_iff_ne_zero.mpr (M.model.aprioriK_ne_top_iff.mp (ENNReal.add_ne_top.mp ht_fin).1)
  have hlt : M.progKtTerm ordΓ κ y z H t₀ < M.aprioriKtTerm κ y z H t₀ + 2 := by
    rw [M.progKtTerm_def, M.aprioriKtTerm_def,
      show M.model.aprioriK (M.outputContext y (routePrefix H t₀)) z + κ.logCostENNReal y z t₀ + 2 =
        (M.model.aprioriK (M.outputContext y (routePrefix H t₀)) z + 2) + κ.logCostENNReal y z t₀
        by ac_rfl]
    exact (ENNReal.add_lt_add_iff_right (κ.logCostENNReal_ne_top y z t₀)).mpr
      (M.model.progK_lt_aprioriK_add_two ordΓ hs)
  rw [ht₀, M.progKt_def]; exact (iInf_le _ t₀).trans_lt hlt

/-- Unconditional `ℝ≥0∞` upper bound
`Kt^\kappa_M(z | y; H) ≤ \widetilde{Kt}^\kappa_M(z | y; H) + 2`. -/
theorem progKt_le_aprioriKt_add_two (ordΓ : LinearOrder (NextToken Sigma))
    (κ : TokenTimeFun Sigma) (y z H : List Sigma) :
    M.progKt ordΓ κ y z H ≤ M.aprioriKt κ y z H + 2 :=
  if h : M.aprioriKt κ y z H = ⊤ then by rw [h, top_add]; exact le_top
  else (M.progKt_lt_aprioriKt_add_two ordΓ κ h).le

/-- Simultaneous finiteness of program-based and a-priori realized-thought Levin complexities
(`prompt_value_final.tex`, lines 951–952). -/
theorem progKt_ne_top_iff_aprioriKt_ne_top (ordΓ : LinearOrder (NextToken Sigma))
    (κ : TokenTimeFun Sigma) {y z H : List Sigma} :
    M.progKt ordΓ κ y z H ≠ ⊤ ↔ M.aprioriKt κ y z H ≠ ⊤ :=
  ⟨fun h ↦ ne_top_of_le_ne_top h (M.aprioriKt_le_progKt ordΓ κ y z H), fun h ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h, by norm_num⟩)
      (M.progKt_le_aprioriKt_add_two ordΓ κ y z H)⟩

/-- Real-valued realized-thought coding-gap bounds: when `\widetilde{Kt}^\kappa_M(z | y; H) ≠ ⊤`,
`0 ≤ Kt^\kappa_M(z | y; H) - \widetilde{Kt}^\kappa_M(z | y; H) < 2`. -/
theorem progKt_sub_aprioriKt_bounds (ordΓ : LinearOrder (NextToken Sigma))
    (κ : TokenTimeFun Sigma) {y z H : List Sigma} (hfin : M.aprioriKt κ y z H ≠ ⊤) :
    0 ≤ (M.progKt ordΓ κ y z H).toReal - (M.aprioriKt κ y z H).toReal ∧
      (M.progKt ordΓ κ y z H).toReal - (M.aprioriKt κ y z H).toReal < 2 := by
  have hp := (M.progKt_ne_top_iff_aprioriKt_ne_top ordΓ κ).mpr hfin
  have hle := ENNReal.toReal_mono hp (M.aprioriKt_le_progKt ordΓ κ y z H)
  have hlt := (ENNReal.toReal_lt_toReal hp (ENNReal.add_ne_top.mpr ⟨hfin, by norm_num⟩)).mpr
    (M.progKt_lt_aprioriKt_add_two ordΓ κ hfin)
  rw [ENNReal.toReal_add hfin (by norm_num), ENNReal.toReal_ofNat] at hlt
  exact ⟨by linarith, by linarith⟩

end RealizedKtSemantics

section ProbabilisticPktSemantics

variable {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma] (M : ThinkingLLM Sigma)

/-- Unconditional lower bound `\pKtt^\kappa_{M,\delta}(z | y) ≤ \pKt^\kappa_{M,\delta}(z | y)`
(`prompt_value_final.tex`, lines 959–963). -/
theorem pKtt_le_pKt (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma) (δ : ℝ)
    (y z : List Sigma) : M.pKtt κ δ y z ≤ M.pKt ordΓ κ δ y z :=
  M.pKtt_def κ δ y z ▸ M.pKt_def ordΓ κ δ y z ▸
    pmfLowerQuantile_mono (M.rolloutPMF y) δ (M.aprioriKt_le_progKt ordΓ κ y z)

/-- Upper bound `\pKt^\kappa_{M,\delta}(z | y) ≤ \pKtt^\kappa_{M,\delta}(z | y) + 2` for every
`δ > 0` (`prompt_value_final.tex`, lines 959–963). -/
theorem pKt_le_pKtt_add_two (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    {δ : ℝ} (hδ0 : 0 < δ) (y z : List Sigma) : M.pKt ordΓ κ δ y z ≤ M.pKtt κ δ y z + 2 := by
  rw [M.pKt_def, M.pKtt_def]
  exact (pmfLowerQuantile_mono (M.rolloutPMF y) δ
    (M.progKt_le_aprioriKt_add_two ordΓ κ y z)).trans_eq
    (pmfLowerQuantile_add_const (M.rolloutPMF y) hδ0 (M.aprioriKt κ y z) (by norm_num))

/-- Simultaneous finiteness of `\pKt^\kappa_{M,\delta}(z | y)` and `\pKtt^\kappa_{M,\delta}(z | y)`
for every `δ > 0` (`\label{prop:pkt-semantics}`, lines 919–920). -/
theorem pKt_ne_top_iff_pKtt_ne_top (ordΓ : LinearOrder (NextToken Sigma)) (κ : TokenTimeFun Sigma)
    {δ : ℝ} (hδ0 : 0 < δ) {y z : List Sigma} : M.pKt ordΓ κ δ y z ≠ ⊤ ↔ M.pKtt κ δ y z ≠ ⊤ :=
  ⟨fun h ↦ ne_top_of_le_ne_top h (M.pKtt_le_pKt ordΓ κ δ y z), fun h ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h, by norm_num⟩)
      (M.pKt_le_pKtt_add_two ordΓ κ hδ0 y z)⟩

/-- Program semantics of `\pKtt` (`\label{prop:pkt-semantics}`, first display, lines 921–924):
for `δ > 0`, whenever `\pKtt^\kappa_{M,\delta}(z | y)` is finite,
`0 ≤ \pKt^\kappa_{M,\delta}(z | y) - \pKtt^\kappa_{M,\delta}(z | y) ≤ 2`. -/
theorem prop_pkt_semantics_complexity (ordΓ : LinearOrder (NextToken Sigma))
    (κ : TokenTimeFun Sigma) {δ : ℝ} (hδ0 : 0 < δ) {y z : List Sigma}
    (hfin : M.pKtt κ δ y z ≠ ⊤) :
    0 ≤ (M.pKt ordΓ κ δ y z).toReal - (M.pKtt κ δ y z).toReal ∧
      (M.pKt ordΓ κ δ y z).toReal - (M.pKtt κ δ y z).toReal ≤ 2 := by
  have hp := (M.pKt_ne_top_iff_pKtt_ne_top ordΓ κ hδ0).mpr hfin
  have hle := ENNReal.toReal_mono hp (M.pKtt_le_pKt ordΓ κ δ y z)
  have hup := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, by norm_num⟩)
    (M.pKt_le_pKtt_add_two ordΓ κ hδ0 y z)
  rw [ENNReal.toReal_add hfin (by norm_num), ENNReal.toReal_ofNat] at hup
  exact ⟨by linarith, by linarith⟩

/-- Program semantics of thinking prompt value (`\label{prop:pkt-semantics}`, second display,
lines 925–930): for `δ > 0`, whenever the unprompted and prompted complexities are finite,
`|Val^\kappa_{M,\delta}(p; z) - \widetilde{Val}^\kappa_{M,\delta}(p; z)| ≤ 2`. -/
theorem prop_pkt_semantics_promptVal (ordΓ : LinearOrder (NextToken Sigma))
    (κ : TokenTimeFun Sigma) {δ : ℝ} (hδ0 : 0 < δ) {p z : List Sigma}
    (hε : M.unpromptedPKtt κ δ z ≠ ⊤) (hp : M.pKtt κ δ p z ≠ ⊤) :
    |M.thinkingProgVal ordΓ κ δ p z - M.thinkingAprioriVal κ δ p z| ≤ 2 := by
  have hb_ε := M.prop_pkt_semantics_complexity ordΓ κ hδ0 (by simpa using hε)
  have hb_p := M.prop_pkt_semantics_complexity ordΓ κ hδ0 hp
  rw [M.thinkingProgVal_def, M.thinkingAprioriVal_def, M.unpromptedPKt_apply,
    M.unpromptedPKtt_apply, abs_le]
  exact ⟨by linarith [hb_ε.1, hb_p.2], by linarith [hb_ε.2, hb_p.1]⟩

end ProbabilisticPktSemantics

end ThinkingLLM

/-! ### Auxiliary Extended Base-2 Infimum and Quantile Lemmas -/

section ExtendedBase2Helpers

/-- Commutation of `exp2ENNRealFun` with infima in `ℝ≥0∞`. -/
theorem exp2ENNRealFun_iInf {ι : Type*} (g : ι → ℝ≥0∞) :
    exp2ENNRealFun (⨅ i, g i) = ⨅ i, exp2ENNRealFun (g i) := by
  refine le_antisymm (le_iInf fun i ↦ exp2ENNRealFun_strictMono.monotone (iInf_le g i)) ?_
  have hr1 : 1 ≤ ⨅ i, exp2ENNRealFun (g i) := le_iInf fun i ↦ one_le_exp2ENNRealFun (g i)
  rw [← exp2ENNRealFun_log2ENNRealFun hr1, exp2ENNRealFun_strictMono.le_iff_le]
  refine le_iInf fun i ↦ ?_
  rw [← exp2ENNRealFun_strictMono.le_iff_le, exp2ENNRealFun_log2ENNRealFun hr1]
  exact iInf_le (fun j ↦ exp2ENNRealFun (g j)) i

/-- Commutation of `log2ENNRealFun` with infima of values `≥ 1` in `ℝ≥0∞`. -/
theorem log2ENNRealFun_iInf {ι : Type*} {f : ι → ℝ≥0∞} (hf : ∀ i, 1 ≤ f i) :
    log2ENNRealFun (⨅ i, f i) = ⨅ i, log2ENNRealFun (f i) :=
  exp2ENNRealFun_strictMono.injective (by
    rw [exp2ENNRealFun_log2ENNRealFun (le_iInf hf), exp2ENNRealFun_iInf]
    exact iInf_congr fun i ↦ (exp2ENNRealFun_log2ENNRealFun (hf i)).symm)

/-- A `PMF` lower `δ`-quantile (`δ > 0`) of an observable `Y ≥ 1` satisfies `1 ≤ q_δ`. -/
theorem one_le_pmfLowerQuantile_of_one_le {α : Type*} (p : PMF α) {δ : ℝ} (hδ0 : 0 < δ)
    {Y : α → ℝ≥0∞} (hY : ∀ a, 1 ≤ Y a) : 1 ≤ pmfLowerQuantile p δ Y := by
  let _ : MeasurableSpace α := ⊤; rw [pmfLowerQuantile_def, measureLowerQuantile_def]
  refine le_sInf fun b hb ↦ ?_; by_contra hb1; rw [not_le] at hb1
  have hemp : {a : α | Y a ≤ b} = ∅ := by ext a; simp [(hb1.trans_le (hY a)).not_ge]
  have hb' : ENNReal.ofReal δ ≤ p.toMeasure {a : α | Y a ≤ b} := hb
  rw [hemp, measure_empty] at hb'; exact (ENNReal.ofReal_pos.mpr hδ0).not_ge hb'

/-- Real-valued base-2 logarithm identity for finite `y ≥ 1` in `ℝ≥0∞`. -/
theorem toReal_log2ENNRealFun_of_one_le {y : ℝ≥0∞} (hy1 : 1 ≤ y) (hy_top : y ≠ ⊤) :
    (log2ENNRealFun y).toReal = Real.logb 2 y.toReal := by
  rcases eq_or_lt_of_le hy1 with rfl | hlt
  · simp
  · rw [log2ENNRealFun_def, ite_eq_right_iff.mpr fun h ↦ (hy_top h).elim,
      ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hlt) h).elim]
    exact ENNReal.toReal_ofReal (Real.logb_nonneg (by norm_num)
      (by simpa using ENNReal.toReal_mono hy_top hy1))

end ExtendedBase2Helpers

/-! ### Internal Ionescu–Tulcea Cylinder Bridge and Bounded-Horizon Builder -/

section RawSeqProbBridge

private local instance instMeasNextRaw {α : Type*} : MeasurableSpace (NextToken α) := ⊤
private local instance instDiscMeasNextRaw {α : Type*} : DiscreteMeasurableSpace (NextToken α) :=
  ⟨fun _ ↦ trivial⟩

/-- Finite prefix probability product `∏_{i < |x|} nextP (y ++ x_{<i}) (some x_i)` before `EOS`. -/
noncomputable def rawPrefixProb {α : Type*} (nextP : List α → PMF (NextToken α))
    (y x : List α) : ℝ≥0∞ := ∏ i : Fin x.length, nextP (y ++ x.take i.1) (some (x.get i))

theorem rawPrefixProb_def {α : Type*} (nextP : List α → PMF (NextToken α)) (y x : List α) :
    rawPrefixProb nextP y x = ∏ i : Fin x.length, nextP (y ++ x.take i.1) (some (x.get i)) := by
  rfl

/-- Sequence emission probability `rawPrefixProb nextP y x * nextP (y ++ x) none` before building an
`AutoregressiveLLM`. -/
noncomputable def rawSeqProb {α : Type*} (nextP : List α → PMF (NextToken α))
    (y x : List α) : ℝ≥0∞ := rawPrefixProb nextP y x * nextP (y ++ x) none

theorem rawSeqProb_def {α : Type*} (nextP : List α → PMF (NextToken α)) (y x : List α) :
    rawSeqProb nextP y x = rawPrefixProb nextP y x * nextP (y ++ x) none := by
  rfl

@[simp] theorem rawSeqProb_nil {α : Type*} (nextP : List α → PMF (NextToken α))
    (y : List α) : rawSeqProb nextP y [] = nextP y none := by simp [rawSeqProb, rawPrefixProb]

/-- Head-tail product splitting along `a :: xs` for prefix-indexed products. -/
theorem prod_cons_step {α : Type*} (f : List α → α → ℝ≥0∞) (y : List α) (a : α)
    (xs : List α) :
    (∏ i : Fin (a :: xs).length, f (y ++ (a :: xs).take i.1) ((a :: xs).get i)) =
      f y a * ∏ i : Fin xs.length, f ((y ++ [a]) ++ xs.take i.1) (xs.get i) := by
  let e : Fin (xs.length + 1) ≃ Fin (a :: xs).length := finCongr rfl
  rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
  exact congr_arg₂ (· * ·) (by simp [e])
    (Finset.prod_congr rfl fun i _ ↦ by simp [e, List.append_assoc])

theorem rawSeqProb_cons {α : Type*} (nextP : List α → PMF (NextToken α)) (y : List α)
    (a : α) (xs : List α) :
    rawSeqProb nextP y (a :: xs) = nextP y (some a) * rawSeqProb nextP (y ++ [a]) xs := by
  simp only [rawSeqProb, rawPrefixProb]
  rw [prod_cons_step (fun c b ↦ nextP c (some b)) y a xs]; simp [List.append_assoc, mul_assoc]

private noncomputable def iicPrefix {α : Type*} {m : ℕ} (init : List α)
    (hinit : init.length = m + 1) : Π _i : Finset.Iic m, NextToken α := fun i ↦
  some (init.get ⟨i.1, hinit.symm ▸ Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩)

private theorem partialTraj_compProd_step {α : Type*} [Fintype α]
    (nextP : List α → PMF (NextToken α)) (y init : List α) {m : ℕ} (hinit : init.length = m + 1)
    (tok : NextToken α) :
    ((llmTrajMeasure nextP y).map (fun ω ↦ (Preorder.frestrictLe m ω, ω (m + 1))))
        ({iicPrefix init hinit} ×ˢ {tok}) =
      ((llmTrajMeasure nextP y).map (Preorder.frestrictLe m)) {iicPrefix init hinit} *
        nextP (y ++ init) tok := by
  let u₀ := iicPrefix init hinit
  have hmap : (llmTrajMeasure nextP y).map (fun ω ↦ (Preorder.frestrictLe m ω, ω (m + 1))) =
      ((llmTrajMeasure nextP y).map (Preorder.frestrictLe m)) ⊗ₘ llmStepKernel nextP y m := by
    rw [llmTrajMeasure_def]
    exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ NextToken α) (μ₀ := (nextP y).toMeasure)
      (κ := llmStepKernel nextP y) (a := m)).symm
  let ω₀ : ℕ → NextToken α := fun k ↦
    if hk : k < init.length then some (init.get ⟨k, hk⟩) else none
  have hact : activePrefixIic m u₀ = init := by
    have hr : Preorder.frestrictLe m ω₀ = u₀ := funext fun ⟨i, hi⟩ ↦ by
      have hi' : i < init.length := hinit.symm ▸ Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)
      simp [ω₀, hi', u₀, iicPrefix]
    rw [← hr, activePrefixIic_frestrictLe, ← hinit]
    exact activePrefix_of_forall_some init ω₀ fun i ↦ by simp [ω₀, i.2]
  have hs : ∀ i : Fin (m + 1),
      u₀ ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩ ≠ none := fun _ ↦ Option.some_ne_none _
  rw [hmap, Measure.compProd_apply_prod MeasurableSet.of_discrete MeasurableSet.of_discrete,
    lintegral_singleton, llmStepKernel_apply]
  dsimp only
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim,
    show activePrefixIic m u₀ = init from hact,
    (nextP (y ++ init)).toMeasure_apply_singleton tok MeasurableSet.of_discrete, mul_comm]

private theorem frestrictLe_zero_singleton {α : Type*} [Fintype α]
    (nextP : List α → PMF (NextToken α)) (y : List α) (u₀ : Π _i : Finset.Iic 0, NextToken α) :
    ((llmTrajMeasure nextP y).map (Preorder.frestrictLe 0)) {u₀} =
      nextP y (u₀ ⟨0, Finset.mem_Iic.mpr le_rfl⟩) := by
  have htraj : ((llmTrajMeasure nextP y).map (Preorder.frestrictLe 0)) = (nextP y).toMeasure.map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ NextToken α)).symm := by
    rw [llmTrajMeasure_def]
    dsimp only
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hpre : (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ NextToken α)).symm ⁻¹' {u₀} =
      {u₀ ⟨0, Finset.mem_Iic.mpr le_rfl⟩} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, MeasurableEquiv.piUnique]
    exact ⟨fun h ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩,
      fun h ⟨i, hi⟩ ↦ by obtain rfl : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi); exact h⟩
  rw [htraj, Measure.map_apply (MeasurableEquiv.measurable _) MeasurableSet.of_discrete, hpre,
    (nextP y).toMeasure_apply_singleton _ MeasurableSet.of_discrete]

private theorem partialTraj_singleton_some_raw {α : Type*} [Fintype α]
    (nextP : List α → PMF (NextToken α)) (y : List α) :
    ∀ (m : ℕ) (xs : List α) (hlen : xs.length = m + 1),
      ((llmTrajMeasure nextP y).map (Preorder.frestrictLe m)) {iicPrefix xs hlen} =
        rawPrefixProb nextP y xs
  | 0, xs, hlen => by
    rcases xs with _ | ⟨a, _ | _⟩ <;> [simp at hlen;
      (rw [frestrictLe_zero_singleton]; simp [iicPrefix, rawPrefixProb]); simp at hlen]
  | m + 1, xs, hlen => by
    obtain ⟨init, last, rfl⟩ : ∃ init last, xs = init ++ [last] := by
      rcases List.eq_nil_or_concat xs with rfl | ⟨i, l, rfl⟩
      · simp at hlen
      · exact ⟨i, l, List.concat_eq_append⟩
    have hinit : init.length = m + 1 := by simpa using hlen
    let ePair : (Π _i : Finset.Iic (m + 1), NextToken α) →
        (Π _i : Finset.Iic m, NextToken α) × NextToken α := fun u ↦
      (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ NextToken α) (Nat.le_succ m) u,
        u ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩)
    have hS_eq : ({iicPrefix (init ++ [last]) hlen} : Set _) =
        ePair ⁻¹' ({iicPrefix init hinit} ×ˢ {some last}) := by
      ext u; simp only [ePair, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_prod, funext_iff]
      refine ⟨fun h ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, by simpa [iicPrefix, hinit] using h ⟨m + 1, by simp⟩⟩, ?_⟩
      · have hi' : i < m + 1 := Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)
        simpa [iicPrefix, Preorder.frestrictLe₂, List.getElem_append_left (hinit.symm ▸ hi')] using
          h ⟨i, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp hi))⟩
      · rintro ⟨hu, hlast⟩ ⟨j, hj⟩
        rcases Nat.lt_or_eq_of_le (Finset.mem_Iic.mp hj) with hlt | rfl
        · simpa [iicPrefix, Preorder.frestrictLe₂, List.getElem_append_left (hinit.symm ▸ hlt)]
            using hu ⟨j, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hlt)⟩
        · simpa [iicPrefix, hinit] using hlast
    rw [hS_eq, ← Measure.map_apply (measurable_of_countable ePair) MeasurableSet.of_discrete,
      Measure.map_map (measurable_of_countable ePair)
        (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ NextToken α) (m + 1)),
      show ePair ∘ Preorder.frestrictLe (m + 1) =
        fun ω : ℕ → NextToken α ↦ (Preorder.frestrictLe m ω, ω (m + 1)) from rfl,
      partialTraj_compProd_step nextP y init hinit (some last),
      partialTraj_singleton_some_raw nextP y m init hinit, rawPrefixProb, rawPrefixProb]
    let e : Fin (init.length + 1) ≃ Fin (init ++ [last]).length := finCongr (by simp)
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
    exact congr_arg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by
        simp [e, List.take_append_of_le_length i.2.le, List.getElem_append_left i.2])
      (by simp [e, List.take_append_of_le_length (le_refl init.length)])

private theorem llmTrajMeasure_emitsOutputEvent_raw {α : Type*} [Fintype α]
    (nextP : List α → PMF (NextToken α)) (y x : List α) :
    llmTrajMeasure nextP y (emitsOutputEvent x) = rawSeqProb nextP y x := by
  rcases x with _ | ⟨a, xs⟩
  · let u₀ : Π _i : Finset.Iic 0, NextToken α := fun _ ↦ none
    have hev : emitsOutputEvent ([] : List α) =
        Preorder.frestrictLe (π := fun _ : ℕ ↦ NextToken α) 0 ⁻¹' ({u₀} : Set _) := by
      ext ω; simp only [emitsOutputEvent_def, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Preorder.frestrictLe, List.length_nil]
      refine ⟨fun ⟨_, h⟩ ↦ funext fun ⟨i, hi⟩ ↦ by
        obtain rfl : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi); exact h,
        fun h ↦ ⟨fun i ↦ Fin.elim0 i, congr_fun h ⟨0, Finset.mem_Iic.mpr le_rfl⟩⟩⟩
    rw [hev, ← Measure.map_apply (Preorder.measurable_frestrictLe 0) MeasurableSet.of_discrete,
      frestrictLe_zero_singleton, rawSeqProb_nil]
  · let full := a :: xs; let m := xs.length
    have hev : emitsOutputEvent full =
        (fun ω : ℕ → NextToken α ↦ (Preorder.frestrictLe m ω, ω (m + 1))) ⁻¹'
          ({iicPrefix full rfl} ×ˢ {none}) := by
      ext ω; simp only [emitsOutputEvent_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
        Set.mem_singleton_iff, funext_iff, Preorder.frestrictLe, iicPrefix]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ h1 ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)⟩, h2⟩,
        fun ⟨hu, hnone⟩ ↦ ⟨fun j ↦ hu ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩, hnone⟩⟩
    rw [hev, ← Measure.map_apply
      ((Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1)))
      MeasurableSet.of_discrete, partialTraj_compProd_step nextP y full rfl none,
      partialTraj_singleton_some_raw nextP y m full rfl, rawSeqProb]

/-- Construct an `AutoregressiveLLM` from any next-token distribution `nextP` whose cylinder-sum
sequence probabilities normalize to `1` and have finite expected length in every context `y`. -/
noncomputable def mkAutoregressiveLLMOfRawSeqProb {α : Type*} [Fintype α]
    (nextP : List α → PMF (NextToken α))
    (hprops : ∀ y : List α, (∑' x : List α, rawSeqProb nextP y x) = 1 ∧
      (∑' x : List α, (x.length : ℝ≥0∞) * rawSeqProb nextP y x) < ⊤) :
    AutoregressiveLLM α :=
  have hmeas : ∀ x : List α, MeasurableSet (emitsOutputEvent x) := fun x ↦ by
    have heq : emitsOutputEvent x = (⋂ i : Fin x.length,
        (fun ω : ℕ → NextToken α ↦ ω i.1) ⁻¹' {some (x.get i)}) ∩
          ((fun ω : ℕ → NextToken α ↦ ω x.length) ⁻¹' {none}) := by
      ext ω; simp [emitsOutputEvent_def]
    exact heq ▸ (MeasurableSet.iInter fun i : Fin x.length ↦
      measurable_pi_apply i.1 MeasurableSet.of_discrete).inter
      (measurable_pi_apply x.length MeasurableSet.of_discrete)
  have hae_out : ∀ y, ∀ᵐ ω ∂llmTrajMeasure nextP y, ω ∈ ⋃ x : List α, emitsOutputEvent x :=
    fun y ↦ (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hmeas)).mpr (by
      rw [measure_iUnion pairwise_disjoint_emitsOutputEvent hmeas]
      simpa only [llmTrajMeasure_emitsOutputEvent_raw] using (hprops y).1)
  { nextProb := nextP
    ae_terminates := fun y ↦ by
      filter_upwards [hae_out y] with ω hω
      rcases Set.mem_iUnion.mp hω with ⟨x, hx⟩
      exact lt_top_iff_ne_top.mpr (eosStoppingTime_ne_top_iff.mpr
        ⟨x.length, by rw [emitsOutputEvent_def] at hx; exact hx.2⟩)
    expected_tokens_lt_top := fun y ↦ by
      have hae : (fun ω : ℕ → NextToken α ↦ (eosStoppingTime ω : ℝ≥0∞)) =ᵐ[llmTrajMeasure nextP y]
          fun ω ↦ ∑' x : List α, (emitsOutputEvent x).indicator (fun _ ↦ (x.length : ℝ≥0∞)) ω := by
        filter_upwards [hae_out y] with ω hω
        rcases Set.mem_iUnion.mp hω with ⟨x₀, hx₀⟩; rw [tsum_eq_single x₀]
        · have hs : ω ∈ {ω' | eosStoppingTime ω' = (x₀.length : ℕ∞)} := by
            rw [← iUnion_emitsOutputEvent_of_length]; exact Set.mem_iUnion₂.mpr ⟨x₀, rfl, hx₀⟩
          change eosStoppingTime ω = (x₀.length : ℕ∞) at hs
          rw [Set.indicator_of_mem hx₀, hs]; simp
        · exact fun x hx ↦ Set.indicator_of_notMem
            (Set.disjoint_left.mp (pairwise_disjoint_emitsOutputEvent hx.symm) hx₀) _
      have hint : (∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂llmTrajMeasure nextP y) =
          ∑' x : List α, (x.length : ℝ≥0∞) * rawSeqProb nextP y x := by
        rw [lintegral_congr_ae hae, lintegral_tsum fun x ↦
          (measurable_const.indicator (hmeas x)).aemeasurable]
        exact tsum_congr fun x ↦ by
          rw [lintegral_indicator (hmeas x), lintegral_const,
            Measure.restrict_apply_univ, llmTrajMeasure_emitsOutputEvent_raw]
      exact hint.trans_lt (hprops y).2 }

@[simp]
theorem mkAutoregressiveLLMOfRawSeqProb_nextProb {α : Type*} [Fintype α]
    (nextP : List α → PMF (NextToken α))
    (hprops : ∀ y : List α, (∑' x : List α, rawSeqProb nextP y x) = 1 ∧
      (∑' x : List α, (x.length : ℝ≥0∞) * rawSeqProb nextP y x) < ⊤) :
    (mkAutoregressiveLLMOfRawSeqProb nextP hprops).nextProb = nextP := by
  rfl

private theorem rawSeqProb_bounded_aux {α : Type*} [Finite α]
    (nextP : List α → PMF (NextToken α)) (N : ℕ)
    (hN : ∀ c : List α, N ≤ c.length → nextP c = PMF.pure none) :
    ∀ (rem : ℕ) (y : List α), N - y.length ≤ rem →
      (∑' x : List α, rawSeqProb nextP y x) = 1 ∧
        ∀ x : List α, rem < x.length → rawSeqProb nextP y x = 0
  | 0, y, hy => by
    have hp : nextP y = PMF.pure none := hN y (by omega)
    have hz : ∀ x : List α, x ≠ [] → rawSeqProb nextP y x = 0 := by
      rintro (_ | ⟨a, xs⟩) hne <;> [exact (hne rfl).elim; (rw [rawSeqProb_cons, hp]; simp)]
    exact ⟨by rw [tsum_eq_single []]; exacts [by rw [rawSeqProb_nil, hp]; simp, hz],
      fun x hx ↦ hz x (List.ne_nil_of_length_pos hx)⟩
  | rem + 1, y, hy => by
    by_cases hge : N ≤ y.length
    · obtain ⟨h1, h2⟩ := rawSeqProb_bounded_aux nextP N hN 0 y (by omega)
      exact ⟨h1, fun x hx ↦ h2 x (by omega)⟩
    · let _ : Fintype α := Fintype.ofFinite α; classical
      have ih := fun a ↦ rawSeqProb_bounded_aux nextP N hN rem (y ++ [a]) (by simp; omega)
      refine ⟨?_, ?_⟩
      · let g := rawSeqProb nextP y
        have hsplit : ∀ x, g x = ({[]} : Set (List α)).indicator g x +
            ({[]}ᶜ : Set (List α)).indicator g x := fun x ↦ by by_cases hx : x = [] <;> simp [hx]
        let eCons : α × List α ≃ ({[]}ᶜ : Set (List α)) :=
          { toFun := fun p ↦ ⟨p.1 :: p.2, by simp⟩
            invFun := fun ⟨x, hx⟩ ↦ match x with | [] => (hx (by simp)).elim | b :: w => (b, w)
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> [exact (hx (by simp)).elim; rfl] }
        rw [show (∑' x, rawSeqProb nextP y x) = ∑' x, g x from rfl, tsum_congr hsplit, tsum_add,
          tsum_eq_single [] (by simp +contextual), ← tsum_subtype ({[]}ᶜ : Set (List α)) g,
          ← Equiv.tsum_eq eCons]
        have hcons : (∑' c : α × List α, g (eCons c).1) = ∑ a : α, nextP y (some a) := by
          change (∑' p : α × List α, rawSeqProb nextP y (p.1 :: p.2)) = _
          rw [tsum_prod (f := fun (a : α) (xs : List α) ↦ rawSeqProb nextP y (a :: xs)),
            tsum_fintype]
          exact Finset.sum_congr rfl fun a _ ↦ by
            simp_rw [rawSeqProb_cons, ENNReal.tsum_mul_left, (ih a).1, mul_one]
        rw [Set.indicator_of_mem (Set.mem_singleton _)]; dsimp only [g]
        rw [rawSeqProb_nil, hcons]
        have hpmf : (∑ t : NextToken α, nextP y t) = 1 :=
          (hasSum_fintype (nextP y)).unique (nextP y).hasSum_coe_one
        rwa [Fintype.sum_option] at hpmf
      · rintro (_ | ⟨a, xs⟩) hx <;> [simp at hx;
          rw [rawSeqProb_cons, (ih a).2 xs (by simpa using hx), mul_zero]]

/-- Construct an `AutoregressiveLLM` from any next-token transition law `nextP` that emits `EOS`
deterministically once context length reaches `N`. -/
noncomputable def mkBoundedAutoregressiveLLM {α : Type*} [Fintype α]
    (nextP : List α → PMF (NextToken α)) (N : ℕ)
    (hN : ∀ c : List α, N ≤ c.length → nextP c = PMF.pure none) :
    AutoregressiveLLM α :=
  mkAutoregressiveLLMOfRawSeqProb nextP fun y ↦ by
    obtain ⟨hsum, hvanish⟩ := rawSeqProb_bounded_aux nextP N hN N y (Nat.sub_le N y.length)
    have hle : (∑' x : List α, (x.length : ℝ≥0∞) * rawSeqProb nextP y x) ≤
        (N : ℝ≥0∞) * ∑' x : List α, rawSeqProb nextP y x := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun x ↦ ?_
      by_cases hx : x.length ≤ N
      · gcongr
      · rw [hvanish x (Nat.lt_of_not_ge hx), mul_zero, mul_zero]
    rw [hsum, mul_one] at hle; exact ⟨hsum, hle.trans_lt (ENNReal.natCast_lt_top N)⟩

@[simp]
theorem mkBoundedAutoregressiveLLM_nextProb {α : Type*} [Fintype α]
    (nextP : List α → PMF (NextToken α)) (N : ℕ)
    (hN : ∀ c : List α, N ≤ c.length → nextP c = PMF.pure none) :
    (mkBoundedAutoregressiveLLM nextP N hN).nextProb = nextP := by
  rfl

end RawSeqProbBridge

end Papers.arxiv_2608_16438
