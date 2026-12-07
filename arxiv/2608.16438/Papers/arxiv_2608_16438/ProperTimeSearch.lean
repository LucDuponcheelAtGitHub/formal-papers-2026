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

public import Papers.arxiv_2608_16438.Estimation
public import Papers.arxiv_2608_16438.VerifiedAcceptance

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Quantile-Free Proper-Time Search Cost, Finite Quantile Grids, and Qualitative Witnesses

This module formalizes the quantile-free complexity, Achille–Soatto proper-time search-cost
identity, finite dyadic quantile grids, simultaneous grid-estimation bounds, and constructive
qualitative witnesses
for Sections 5–7 of Rafael Pass, *"The Value of a Prompt: An LLM-Relative Kolmogorov-Complexity
Approach"* (`arXiv:2608.16438v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16438.ThinkingLLM.singleMeasurePk`, `ThinkingLLM.singleMeasurePromptVal`,
  `ThinkingLLM.gridMeasurePk`, `ThinkingLLM.singleMeasurePk_le_gridMeasurePk`,
  `ThinkingLLM.gridMeasurePk_sandwich_of_quantile_brackets`: quantile-free complexity, prompt
  value, and finite-grid plug-in sandwich bounds.
* `Papers.arxiv_2608_16438.acceptanceProbWithinBudget`, `properTimeSearchCost`,
  `exp2_singleMeasurePk_verdict_eq_properTimeSearchCost`: verified acceptance probability within
  budget `F_y(b)`, Achille–Soatto proper time `W_y`, and exact identity
  `2^{\mathrm{pk}^\kappa_{M_V}(ACC | y)} = W_y`.
* `Papers.arxiv_2608_16438.dyadicQuantileGrid`, `measure_biInter_ge_one_sub_card_mul`,
  `ThinkingLLM.thm_estimate_gridMeasurePk`: dyadic quantile grid `\Delta_J`, union bound, and
  high-probability simultaneous grid-bracketing guarantee combining Theorem `\label{thm:estimate}`
  with the union bound.
* `Papers.arxiv_2608_16438.gridMeasurePk_unbounded_gap_witness`,
  `thinking_reverses_nonthinking_verdict_witness`, `quantile_dependence_sign_reversal_witness`,
  `verified_acceptance_nonvacuity_witness`: constructive `ThinkingLLM Bool` witnesses for unbounded
  grid gap, thinking vs. non-thinking sign reversal, quantile-level sign reversal, and joint
  non-vacuity of verified-acceptance and estimation hypotheses.

## Source correspondence

* `prompt_value_final.tex`, Section 5, and
  `\label{eq:pkt-grid}` (lines 1477–1563).
* `prompt_value_final.tex`, Section 6 and Section 7 qualitative phenomena (lines 1570–1575,
  1931–1933).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Section 5: Quantile-Free Measure and Finite Quantile Grids -/

namespace ThinkingLLM

section QuantileFreeAndGrid

variable {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma] (M : ThinkingLLM Sigma)

/-- Quantile-free complexity `\mathrm{pk}^\kappa_M(z | y) := \inf_{0 < \delta \le 1}
(\pKtt^\kappa_{M,\delta}(z | y) + \log_2(1 / \delta))` (`\label{eq:pkt-single}`,
`prompt_value_final.tex`, lines 1483–1490). -/
noncomputable def singleMeasurePk (κ : TokenTimeFun Sigma) (y z : List Sigma) : ℝ≥0∞ :=
  ⨅ δ : Set.Ioc (0 : ℝ) 1, (M.pKtt κ δ.1 y z + negLog2ENNReal (ENNReal.ofReal δ.1))

theorem singleMeasurePk_def (κ : TokenTimeFun Sigma) (y z : List Sigma) :
    M.singleMeasurePk κ y z =
      ⨅ δ : Set.Ioc (0 : ℝ) 1, (M.pKtt κ δ.1 y z + negLog2ENNReal (ENNReal.ofReal δ.1)) := by rfl

/-- Prompt value induced by `\mathrm{pk}^\kappa_M` (`prompt_value_final.tex`, lines 1492–1494):
`\mathrm{pk}^\kappa_M(z | \varepsilon) - \mathrm{pk}^\kappa_M(z | p)`. -/
noncomputable def singleMeasurePromptVal (κ : TokenTimeFun Sigma) (p z : List Sigma) : ℝ :=
  (M.singleMeasurePk κ [] z).toReal - (M.singleMeasurePk κ p z).toReal

theorem singleMeasurePromptVal_def (κ : TokenTimeFun Sigma) (p z : List Sigma) :
    M.singleMeasurePromptVal κ p z =
      (M.singleMeasurePk κ [] z).toReal - (M.singleMeasurePk κ p z).toReal := by rfl

/-- Grid-restricted quantile-combined complexity `\mathrm{pk}^\kappa_{M,\Delta}(z | y) :=
\min_{\delta \in \Delta} (\pKtt^\kappa_{M,\delta}(z | y) + \log_2(1 / \delta))`
(`\label{eq:pkt-grid}`, `prompt_value_final.tex`, lines 1549–1556). -/
noncomputable def gridMeasurePk (κ : TokenTimeFun Sigma) (Δ : Finset ℝ) (y z : List Sigma) :
    ℝ≥0∞ :=
  Δ.inf fun δ ↦ M.pKtt κ δ y z + negLog2ENNReal (ENNReal.ofReal δ)

theorem gridMeasurePk_def (κ : TokenTimeFun Sigma) (Δ : Finset ℝ) (y z : List Sigma) :
    M.gridMeasurePk κ Δ y z =
      Δ.inf fun δ ↦ M.pKtt κ δ y z + negLog2ENNReal (ENNReal.ofReal δ) := by rfl

/-- Restricting the quantile infimum to any finite grid `Δ ⊆ (0, 1]` upper-bounds the unrestricted
measure `\mathrm{pk}^\kappa_M(z | y)`. -/
theorem singleMeasurePk_le_gridMeasurePk (κ : TokenTimeFun Sigma) {Δ : Finset ℝ}
    (hΔ : ∀ δ ∈ Δ, δ ∈ Set.Ioc (0 : ℝ) 1) (y z : List Sigma) :
    M.singleMeasurePk κ y z ≤ M.gridMeasurePk κ Δ y z :=
  M.singleMeasurePk_def κ y z ▸ M.gridMeasurePk_def κ Δ y z ▸
    Finset.le_inf fun δ hδ ↦ iInf_le (f := fun (t : Set.Ioc (0 : ℝ) 1) ↦
      M.pKtt κ t.1 y z + negLog2ENNReal (ENNReal.ofReal t.1)) ⟨δ, hΔ δ hδ⟩

/-- Simultaneous quantile-bracketing bounds on `Δ` induce sandwich bounds on the empirical grid
plug-in complexity (`prompt_value_final.tex`, lines 1557–1560). -/
theorem gridMeasurePk_sandwich_of_quantile_brackets (κ : TokenTimeFun Sigma) (Δ : Finset ℝ)
    (y z : List Sigma) (pKttHat : ℝ → ℝ≥0∞) (ζ : ℝ)
    (hbr : ∀ δ ∈ Δ, M.pKtt κ (δ - ζ) y z ≤ pKttHat δ ∧ pKttHat δ ≤ M.pKtt κ (δ + ζ) y z) :
    Δ.inf (fun δ ↦ M.pKtt κ (δ - ζ) y z + negLog2ENNReal (ENNReal.ofReal δ)) ≤
        Δ.inf (fun δ ↦ pKttHat δ + negLog2ENNReal (ENNReal.ofReal δ)) ∧
      Δ.inf (fun δ ↦ pKttHat δ + negLog2ENNReal (ENNReal.ofReal δ)) ≤
        Δ.inf (fun δ ↦ M.pKtt κ (δ + ζ) y z + negLog2ENNReal (ENNReal.ofReal δ)) :=
  ⟨Finset.le_inf fun δ hδ ↦ (Finset.inf_le hδ).trans (by gcongr; exact (hbr δ hδ).1),
   Finset.le_inf fun δ hδ ↦ (Finset.inf_le hδ).trans (by gcongr; exact (hbr δ hδ).2)⟩

end QuantileFreeAndGrid

end ThinkingLLM

section ProperTimeAndGrid

/-- Probability `F_y(b) := \Pr[C_y(H^y) \le b]` of verified acceptance within computation budget
`b` (`prompt_value_final.tex`, lines 1501–1506). -/
noncomputable def acceptanceProbWithinBudget {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y : List Sigma) (b : ℝ≥0∞) : ℝ≥0∞ :=
  let _ : MeasurableSpace (List Sigma) := ⊤
  (M.rolloutPMF y).toMeasure {H : List Sigma | acceptanceCost V κ y H ≤ b}

theorem acceptanceProbWithinBudget_def {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y : List Sigma) (b : ℝ≥0∞) :
    acceptanceProbWithinBudget M V κ y b =
      (let _ : MeasurableSpace (List Sigma) := ⊤
       (M.rolloutPMF y).toMeasure {H : List Sigma | acceptanceCost V κ y H ≤ b}) := by rfl

/-- Achille–Soatto proper-time search cost `W_y := \inf_{1 \le b < \infty} b / F_y(b)` (with
division by zero equal to `⊤` in `ℝ≥0∞`; `prompt_value_final.tex`, lines 1508–1527). -/
noncomputable def properTimeSearchCost {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y : List Sigma) : ℝ≥0∞ :=
  ⨅ b : {b : ℝ≥0∞ // 1 ≤ b ∧ b ≠ ⊤}, b.1 / acceptanceProbWithinBudget M V κ y b.1

theorem properTimeSearchCost_def {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y : List Sigma) :
    properTimeSearchCost M V κ y =
      ⨅ b : {b : ℝ≥0∞ // 1 ≤ b ∧ b ≠ ⊤}, b.1 / acceptanceProbWithinBudget M V κ y b.1 := by rfl

/-- First equality of `\label{eq:pkt-single-work}` (`prompt_value_final.tex`, lines 1518–1530):
`2^{\mathrm{pk}^\kappa_{M_V}(ACC | y)} = \inf_{0 < \delta \le 1} q_{y,\delta} / \delta`. -/
theorem exp2_singleMeasurePk_verdict_eq_iInf_div {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) {y : List Sigma} (hy : M.eot ∉ y) :
    exp2ENNRealFun ((verdictThinkingLLM M V).singleMeasurePk κ (y.map Sum.inl) [accToken]) =
      ⨅ δ : Set.Ioc (0 : ℝ) 1,
        pmfLowerQuantile (M.rolloutPMF y) δ.1 (acceptanceCost V κ y) / ENNReal.ofReal δ.1 := by
  rw [(verdictThinkingLLM M V).singleMeasurePk_def, exp2ENNRealFun_iInf]
  refine iInf_congr fun δ ↦ ?_; rw [verdict_pKtt_eq_log2_quantile M V κ δ.2.1 hy, add_comm]
  exact exp2ENNRealFun_negLog2ENNReal_add_log2 (ENNReal.ofReal_le_one.mpr δ.2.2)
    (one_le_pmfLowerQuantile_of_one_le (M.rolloutPMF y) δ.2.1 (one_le_acceptanceCost V κ y))

/-- Second equality of `\label{eq:pkt-single-work}` (`prompt_value_final.tex`, lines 1518–1527):
`\inf_{0 < \delta \le 1} q_{y,\delta} / \delta = \inf_{1 \le b < \infty} b / F_y(b) = W_y`. -/
theorem iInf_quantile_div_eq_properTimeSearchCost {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y : List Sigma) :
    (⨅ δ : Set.Ioc (0 : ℝ) 1,
        pmfLowerQuantile (M.rolloutPMF y) δ.1 (acceptanceCost V κ y) / ENNReal.ofReal δ.1) =
      properTimeSearchCost M V κ y := by
  let _ : MeasurableSpace (List Sigma) := ⊤; rw [properTimeSearchCost_def]; apply le_antisymm
  · refine le_iInf fun b ↦ ?_; set Fb := acceptanceProbWithinBudget M V κ y b.1
    by_cases hFb0 : Fb = 0
    · rw [hFb0, ENNReal.div_zero (ne_of_gt (zero_lt_one.trans_le b.2.1))]; exact le_top
    · have hFb_le1 : Fb ≤ 1 := by
        dsimp only [Fb]; rw [acceptanceProbWithinBudget_def]; exact prob_le_one
      have hFb_top : Fb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hFb_le1
      let δ₀ : Set.Ioc (0 : ℝ) 1 := ⟨Fb.toReal, ENNReal.toReal_pos hFb0 hFb_top,
        by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hFb_le1⟩
      have hof : ENNReal.ofReal δ₀.1 = Fb := ENNReal.ofReal_toReal hFb_top
      have hq_le : pmfLowerQuantile (M.rolloutPMF y) δ₀.1 (acceptanceCost V κ y) ≤ b.1 := by
        rw [pmfLowerQuantile_def, measureLowerQuantile_def]; refine sInf_le ?_
        change ENNReal.ofReal δ₀.1 ≤ acceptanceProbWithinBudget M V κ y b.1; rw [hof]
      refine (iInf_le _ δ₀).trans ?_; rw [hof, div_eq_mul_inv, div_eq_mul_inv]; gcongr
  · refine le_iInf fun δ ↦ ?_; set q := pmfLowerQuantile (M.rolloutPMF y) δ.1 (acceptanceCost V κ y)
    by_cases hq_top : q = ⊤
    · rw [hq_top, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
    · have hle_F : ENNReal.ofReal δ.1 ≤ acceptanceProbWithinBudget M V κ y q := by
        rw [acceptanceProbWithinBudget_def]
        exact le_pmf_le_lowerQuantile (M.rolloutPMF y) δ.2.2 (acceptanceCost V κ y)
      refine (iInf_le _ ⟨q, one_le_pmfLowerQuantile_of_one_le (M.rolloutPMF y) δ.2.1
        (one_le_acceptanceCost V κ y), hq_top⟩).trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr

/-- Full proper-time search-cost identity (`\label{eq:pkt-single-work}`, `prompt_value_final.tex`,
lines 1518–1527): `2^{\mathrm{pk}^\kappa_{M_V}(ACC | y)} = W_y`. -/
theorem exp2_singleMeasurePk_verdict_eq_properTimeSearchCost {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) {y : List Sigma} (hy : M.eot ∉ y) :
    exp2ENNRealFun ((verdictThinkingLLM M V).singleMeasurePk κ (y.map Sum.inl) [accToken]) =
      properTimeSearchCost M V κ y :=
  (exp2_singleMeasurePk_verdict_eq_iInf_div M V κ hy).trans
    (iInf_quantile_div_eq_properTimeSearchCost M V κ y)

/-- Finite dyadic quantile grid `\Delta_J := \{2^{-1}, \dots, 2^{-J}\}` (`\label{eq:pkt-grid}`,
`prompt_value_final.tex`, line 1548). -/
noncomputable def dyadicQuantileGrid (J : ℕ) : Finset ℝ :=
  (Finset.Icc 1 J).image fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ))

theorem dyadicQuantileGrid_def (J : ℕ) :
    dyadicQuantileGrid J = (Finset.Icc 1 J).image fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ)) := by rfl

theorem dyadicQuantileGrid_nonempty {J : ℕ} (hJ : 1 ≤ J) : (dyadicQuantileGrid J).Nonempty :=
  dyadicQuantileGrid_def J ▸ Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJ⟩⟩ _

theorem card_dyadicQuantileGrid (J : ℕ) : (dyadicQuantileGrid J).card = J := by
  rw [dyadicQuantileGrid_def, Finset.card_image_of_injective]
  · rw [Nat.card_Icc]; omega
  · intro i j hij
    have h := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hij
    omega

theorem dyadicQuantileGrid_subset_Ioc (J : ℕ) :
    ∀ δ ∈ dyadicQuantileGrid J, δ ∈ Set.Ioc (0 : ℝ) 1 := by
  intro δ hδ; rw [dyadicQuantileGrid_def, Finset.mem_image] at hδ
  obtain ⟨j, hj, rfl⟩ := hδ; rw [Finset.mem_Icc] at hj
  exact ⟨zpow_pos (by norm_num) _,
    by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(j : ℤ) ≤ 0)⟩

theorem dyadicQuantileGrid_subset_Ioo (J : ℕ) :
    ∀ δ ∈ dyadicQuantileGrid J, δ ∈ Set.Ioo (0 : ℝ) 1 := by
  intro δ hδ; rw [dyadicQuantileGrid_def, Finset.mem_image] at hδ
  obtain ⟨j, hj, rfl⟩ := hδ; rw [Finset.mem_Icc] at hj
  have hlt : -(j : ℤ) < 0 := by omega
  exact ⟨zpow_pos (by norm_num) _,
    by simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt⟩

/-- Simultaneous union bound across any finite quantile grid `Δ` (`prompt_value_final.tex`,
lines 1557–1560). -/
theorem measure_biInter_ge_one_sub_card_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Δ : Finset ℝ) (G : ℝ → Set Ω) (err : ℝ≥0∞)
    (herr : ∀ δ ∈ Δ, μ (G δ)ᶜ ≤ err) : 1 - (Δ.card : ℝ≥0∞) * err ≤ μ (⋂ δ ∈ Δ, G δ) := by
  have hbad : μ (⋃ δ ∈ Δ, (G δ)ᶜ) ≤ (Δ.card : ℝ≥0∞) * err :=
    (measure_biUnion_finset_le Δ fun δ ↦ (G δ)ᶜ).trans
      ((Finset.sum_le_sum herr).trans_eq (by simp))
  have huniv : (1 : ℝ≥0∞) ≤ μ (⋂ δ ∈ Δ, G δ) + μ (⋃ δ ∈ Δ, (G δ)ᶜ) := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ ((⋂ δ ∈ Δ, G δ) ∪ (⋂ δ ∈ Δ, G δ)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ (⋂ δ ∈ Δ, G δ) + μ (⋂ δ ∈ Δ, G δ)ᶜ := measure_union_le _ _
      _ = μ (⋂ δ ∈ Δ, G δ) + μ (⋃ δ ∈ Δ, (G δ)ᶜ) := by rw [Set.compl_iInter₂]
  exact tsub_le_iff_right.mpr (huniv.trans (by gcongr))

/-- Real-probability union bound across any finite quantile grid `Δ` (`prompt_value_final.tex`,
lines 1557–1560): if each event `(G δ)ᶜ` has `μ.real`-probability at most `err`, then
`1 - Δ.card * err ≤ μ.real (⋂ δ ∈ Δ, G δ)`. -/
theorem measureReal_biInter_ge_one_sub_card_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Δ : Finset ℝ) (G : ℝ → Set Ω) {err : ℝ}
    (herr : ∀ δ ∈ Δ, μ.real (G δ)ᶜ ≤ err) :
    1 - (Δ.card : ℝ) * err ≤ μ.real (⋂ δ ∈ Δ, G δ) := by
  have hbad : μ.real (⋃ δ ∈ Δ, (G δ)ᶜ) ≤ (Δ.card : ℝ) * err := by
    have hsum := measureReal_biUnion_finset_le (μ := μ) Δ fun δ ↦ (G δ)ᶜ
    exact hsum.trans ((Finset.sum_le_sum fun δ hδ ↦ herr δ hδ).trans_eq (by simp))
  have huniv : (1 : ℝ) ≤ μ.real (⋂ δ ∈ Δ, G δ) + μ.real (⋃ δ ∈ Δ, (G δ)ᶜ) := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real ((⋂ δ ∈ Δ, G δ) ∪ (⋂ δ ∈ Δ, G δ)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real (⋂ δ ∈ Δ, G δ) + μ.real (⋂ δ ∈ Δ, G δ)ᶜ := measureReal_union_le _ _
      _ = μ.real (⋂ δ ∈ Δ, G δ) + μ.real (⋃ δ ∈ Δ, (G δ)ᶜ) := by rw [Set.compl_iInter₂]
  linarith

end ProperTimeAndGrid

namespace ThinkingLLM

/-- Simultaneous quantile-grid estimation guarantee (`prompt_value_final.tex`, lines 1557–1560):
combining Theorem `\label{thm:estimate}` with a union bound over any finite grid `Δ ⊆ (0, 1)`,
with probability at least `1 - 4 |Δ| exp(-2 k ζ²)`, every empirical quantile `δ ∈ Δ` simultaneously
satisfies its `[δ - ζ, δ + ζ]` population bracket for both `ε` and `p`, and the empirical plug-in
grid complexity `\mathrm{pk}^\kappa_{M,\Delta}` lies in the corresponding `[δ - ζ, δ + ζ]` sandwich
interval for both contexts. -/
theorem thm_estimate_gridMeasurePk {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (κ : TokenTimeFun Sigma) (Δ : Finset ℝ) {ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hΔ : ∀ δ ∈ Δ, δ ∈ Set.Ioo (0 : ℝ) 1) (hζ0 : 0 < ζ)
    (hζ : ∀ δ ∈ Δ, ζ < min δ (1 - δ)) (p z : List Sigma) :
    let _ : MeasurableSpace (List Sigma) := ⊤
    1 - 4 * (Δ.card : ℝ) * Real.exp (-2 * (k : ℝ) * ζ ^ 2) ≤
      (M.protocolMeasure p k).real
        {ω |
          (∀ δ ∈ Δ, ∃ hδ1 : δ ≤ 1,
            M.unpromptedPKtt κ (δ - ζ) z ≤ M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ∧
            M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ≤ M.unpromptedPKtt κ (δ + ζ) z) ∧
          (∀ δ ∈ Δ, ∃ hδ1 : δ ≤ 1,
            M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk hδ1 p z ω.2 ∧
            M.empiricalPKtt κ δ hk hδ1 p z ω.2 ≤ M.pKtt κ (δ + ζ) p z) ∧
          (Δ.inf (fun δ ↦ M.unpromptedPKtt κ (δ - ζ) z + negLog2ENNReal (ENNReal.ofReal δ)) ≤
            Δ.inf (fun δ ↦ (if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h [] z ω.1 else ⊤) +
              negLog2ENNReal (ENNReal.ofReal δ)) ∧
           Δ.inf (fun δ ↦ (if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h [] z ω.1 else ⊤) +
              negLog2ENNReal (ENNReal.ofReal δ)) ≤
            Δ.inf (fun δ ↦ M.unpromptedPKtt κ (δ + ζ) z + negLog2ENNReal (ENNReal.ofReal δ))) ∧
          (Δ.inf (fun δ ↦ M.pKtt κ (δ - ζ) p z + negLog2ENNReal (ENNReal.ofReal δ)) ≤
            Δ.inf (fun δ ↦ (if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h p z ω.2 else ⊤) +
              negLog2ENNReal (ENNReal.ofReal δ)) ∧
           Δ.inf (fun δ ↦ (if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h p z ω.2 else ⊤) +
              negLog2ENNReal (ENNReal.ofReal δ)) ≤
            Δ.inf (fun δ ↦ M.pKtt κ (δ + ζ) p z + negLog2ENNReal (ENNReal.ofReal δ)))} := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  let G : ℝ → Set ((Fin k → List Sigma) × (Fin k → List Sigma)) := fun δ ↦
    if h : δ ∈ Set.Ioo (0 : ℝ) 1 then
      {ω |
        (M.unpromptedPKtt κ (δ - ζ) z ≤ M.empiricalPKtt κ δ hk h.2.le [] z ω.1 ∧
          M.empiricalPKtt κ δ hk h.2.le [] z ω.1 ≤ M.unpromptedPKtt κ (δ + ζ) z) ∧
        (M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk h.2.le p z ω.2 ∧
          M.empiricalPKtt κ δ hk h.2.le p z ω.2 ≤ M.pKtt κ (δ + ζ) p z)}
    else Set.univ
  have herr : ∀ δ ∈ Δ,
      (M.protocolMeasure p k).real (G δ)ᶜ ≤ 4 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by
    intro δ hδ
    have hmem := hΔ δ hδ
    have hsim := M.thm_estimate_simultaneous_quantiles κ hk hmem.1 hmem.2 hζ0 (hζ δ hδ) p z
    have hcompl := M.protocolMeasure_real_compl p k (G δ)
    have hG_eq : G δ =
        {ω |
          (M.unpromptedPKtt κ (δ - ζ) z ≤ M.empiricalPKtt κ δ hk hmem.2.le [] z ω.1 ∧
            M.empiricalPKtt κ δ hk hmem.2.le [] z ω.1 ≤ M.unpromptedPKtt κ (δ + ζ) z) ∧
          (M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk hmem.2.le p z ω.2 ∧
            M.empiricalPKtt κ δ hk hmem.2.le p z ω.2 ≤ M.pKtt κ (δ + ζ) p z)} := by
      dsimp only [G]; simp only [hmem, ↓reduceDIte]
    rw [hG_eq] at hcompl ⊢
    linarith
  have hunion := measureReal_biInter_ge_one_sub_card_mul (M.protocolMeasure p k) Δ G herr
  have hsub : (⋂ δ ∈ Δ, G δ) ⊆
      {ω |
        (∀ δ ∈ Δ, ∃ hδ1 : δ ≤ 1,
          M.unpromptedPKtt κ (δ - ζ) z ≤ M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ∧
          M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ≤ M.unpromptedPKtt κ (δ + ζ) z) ∧
        (∀ δ ∈ Δ, ∃ hδ1 : δ ≤ 1,
          M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk hδ1 p z ω.2 ∧
          M.empiricalPKtt κ δ hk hδ1 p z ω.2 ≤ M.pKtt κ (δ + ζ) p z) ∧
        (Δ.inf (fun δ ↦ M.unpromptedPKtt κ (δ - ζ) z + negLog2ENNReal (ENNReal.ofReal δ)) ≤
          Δ.inf (fun δ ↦ (if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h [] z ω.1 else ⊤) +
            negLog2ENNReal (ENNReal.ofReal δ)) ∧
         Δ.inf (fun δ ↦ (if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h [] z ω.1 else ⊤) +
            negLog2ENNReal (ENNReal.ofReal δ)) ≤
          Δ.inf (fun δ ↦ M.unpromptedPKtt κ (δ + ζ) z + negLog2ENNReal (ENNReal.ofReal δ))) ∧
        (Δ.inf (fun δ ↦ M.pKtt κ (δ - ζ) p z + negLog2ENNReal (ENNReal.ofReal δ)) ≤
          Δ.inf (fun δ ↦ (if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h p z ω.2 else ⊤) +
            negLog2ENNReal (ENNReal.ofReal δ)) ∧
         Δ.inf (fun δ ↦ (if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h p z ω.2 else ⊤) +
            negLog2ENNReal (ENNReal.ofReal δ)) ≤
          Δ.inf (fun δ ↦ M.pKtt κ (δ + ζ) p z + negLog2ENNReal (ENNReal.ofReal δ)))} := by
    intro ω hω
    simp only [Set.mem_iInter] at hω
    have hε : ∀ δ ∈ Δ, ∃ hδ1 : δ ≤ 1,
        M.unpromptedPKtt κ (δ - ζ) z ≤ M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ∧
        M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ≤ M.unpromptedPKtt κ (δ + ζ) z := by
      intro δ hδ
      have hmem := hΔ δ hδ
      have hG := hω δ hδ
      simp only [G, hmem, ↓reduceDIte, Set.mem_ofPred_eq] at hG
      exact ⟨hmem.2.le, hG.1⟩
    have hp : ∀ δ ∈ Δ, ∃ hδ1 : δ ≤ 1,
        M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk hδ1 p z ω.2 ∧
        M.empiricalPKtt κ δ hk hδ1 p z ω.2 ≤ M.pKtt κ (δ + ζ) p z := by
      intro δ hδ
      have hmem := hΔ δ hδ
      have hG := hω δ hδ
      simp only [G, hmem, ↓reduceDIte, Set.mem_ofPred_eq] at hG
      exact ⟨hmem.2.le, hG.2⟩
    have hε_sand := M.gridMeasurePk_sandwich_of_quantile_brackets κ Δ [] z
        (fun δ ↦ if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h [] z ω.1 else ⊤) ζ (fun δ hδ ↦ by
      obtain ⟨hδ1, h1, h2⟩ := hε δ hδ
      simpa [hδ1, M.unpromptedPKtt_apply] using And.intro h1 h2)
    have hp_sand := M.gridMeasurePk_sandwich_of_quantile_brackets κ Δ p z
        (fun δ ↦ if h : δ ≤ 1 then M.empiricalPKtt κ δ hk h p z ω.2 else ⊤) ζ (fun δ hδ ↦ by
      obtain ⟨hδ1, h1, h2⟩ := hp δ hδ
      simpa [hδ1] using And.intro h1 h2)
    refine ⟨hε, hp, ?_, hp_sand⟩
    simpa [M.unpromptedPKtt_apply] using hε_sand
  calc
    1 - 4 * (Δ.card : ℝ) * Real.exp (-2 * (k : ℝ) * ζ ^ 2)
        = 1 - (Δ.card : ℝ) * (4 * Real.exp (-2 * (k : ℝ) * ζ ^ 2)) := by ring
    _ ≤ (M.protocolMeasure p k).real (⋂ δ ∈ Δ, G δ) := hunion
    _ ≤ (M.protocolMeasure p k).real _ := measureReal_mono hsub

end ThinkingLLM

/-! ### Grid Gap & Section 6 Qualitative Sign-Reversal Witnesses -/

section BoolWitnesses

private noncomputable def mkBoolStepPMF (pt pf pn : ℝ) (hpt : 0 ≤ pt) (hpf : 0 ≤ pf)
    (hpn : 0 ≤ pn) (hsum : pt + pf + pn = 1) : PMF (NextToken Bool) :=
  let f : NextToken Bool → ℝ≥0∞ := fun x ↦ match x with
    | some true => ENNReal.ofReal pt | some false => ENNReal.ofReal pf | none => ENNReal.ofReal pn
  ⟨f, (show (∑ x : NextToken Bool, f x) = 1 by
      rw [Fintype.sum_option, Fintype.sum_bool]; dsimp [f]
      rw [← ENNReal.ofReal_add hpt hpf, ← ENNReal.ofReal_add hpn (add_nonneg hpt hpf),
        show pn + (pt + pf) = 1 by linarith, ENNReal.ofReal_one]) ▸ hasSum_fintype f⟩

@[simp] private theorem mkBoolStepPMF_some_true {pt pf pn : ℝ} (hpt : 0 ≤ pt) (hpf : 0 ≤ pf)
    (hpn : 0 ≤ pn) (hsum : pt + pf + pn = 1) :
    mkBoolStepPMF pt pf pn hpt hpf hpn hsum (some true) = ENNReal.ofReal pt := rfl

@[simp] private theorem mkBoolStepPMF_some_false {pt pf pn : ℝ} (hpt : 0 ≤ pt) (hpf : 0 ≤ pf)
    (hpn : 0 ≤ pn) (hsum : pt + pf + pn = 1) :
    mkBoolStepPMF pt pf pn hpt hpf hpn hsum (some false) = ENNReal.ofReal pf := rfl

@[simp] private theorem mkBoolStepPMF_none {pt pf pn : ℝ} (hpt : 0 ≤ pt) (hpf : 0 ≤ pf)
    (hpn : 0 ≤ pn) (hsum : pt + pf + pn = 1) :
    mkBoolStepPMF pt pf pn hpt hpf hpn hsum none = ENNReal.ofReal pn := rfl

private theorem negLog2ENNReal_two_zpow_neg (k : ℕ) :
    negLog2ENNReal (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)))) = k := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
  have h1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(k : ℤ) ≤ 0)
  rw [negLog2ENNReal_of_pos_le_one (ENNReal.ofReal_pos.mpr hp).ne' (ENNReal.ofReal_le_one.mpr h1),
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
  simp

private theorem pmfLowerQuantile_le_of_singleton {α : Type*} (p : PMF α) (a₀ : α) {δ : ℝ}
    {X : α → ℝ≥0∞} {b : ℝ≥0∞} (hδ : ENNReal.ofReal δ ≤ p a₀) (hb : X a₀ ≤ b) :
    pmfLowerQuantile p δ X ≤ b := by
  let _ : MeasurableSpace α := ⊤; rw [pmfLowerQuantile_def, measureLowerQuantile_def]
  exact sInf_le (hδ.trans ((p.toMeasure_apply_singleton a₀ trivial).symm.trans_le
    (measure_mono (Set.singleton_subset_iff.mpr hb))))

private theorem le_pmfLowerQuantile_of_one_sub_lt {α : Type*} (p : PMF α) (a₀ : α) {δ : ℝ}
    (X : α → ℝ≥0∞) (hδ : 1 - p a₀ < ENNReal.ofReal δ) : X a₀ ≤ pmfLowerQuantile p δ X := by
  let _ : MeasurableSpace α := ⊤; rw [pmfLowerQuantile_def, measureLowerQuantile_def]
  refine le_sInf fun b hb ↦ ?_; by_contra hlt; rw [not_le] at hlt
  have hsub : {a | X a ≤ b} ⊆ {a₀}ᶜ := fun a (ha : X a ≤ b) hm ↦
    hlt.not_ge (by simpa [Set.mem_singleton_iff.mp hm] using ha)
  have hc : p.toMeasure ({a₀}ᶜ) = 1 - p a₀ := by
    rw [measure_compl (MeasurableSet.singleton a₀) (measure_ne_top _ _), measure_univ,
      p.toMeasure_apply_singleton a₀ trivial]
  exact hδ.not_ge (hb.trans ((measure_mono hsub).trans_eq hc))

private theorem pmfLowerQuantile_le_of_pair {α : Type*} (p : PMF α) {a₀ a₁ : α} (h01 : a₀ ≠ a₁)
    (hsum : p a₀ + p a₁ = 1) {δ : ℝ} (hδ1 : δ ≤ 1) {X : α → ℝ≥0∞} {b : ℝ≥0∞}
    (hb0 : X a₀ ≤ b) (hb1 : X a₁ ≤ b) : pmfLowerQuantile p δ X ≤ b := by
  let _ : MeasurableSpace α := ⊤; rw [pmfLowerQuantile_def, measureLowerQuantile_def]
  refine sInf_le ((ENNReal.ofReal_le_one.mpr hδ1).trans ?_)
  have hp : p.toMeasure ({a₀, a₁} : Set α) = 1 := by
    rw [Set.insert_eq, measure_union (Set.disjoint_singleton.mpr h01) trivial,
      p.toMeasure_apply_singleton a₀ trivial, p.toMeasure_apply_singleton a₁ trivial, hsum]
  exact hp.symm.trans_le (measure_mono (fun a ha ↦ by rcases ha with rfl | rfl <;> assumption))

private theorem gen132_logCost_bounds :
    let κ : TokenTimeFun Bool := generatedThoughtCost 1 32 (by norm_num) (by norm_num)
    κ.logCostENNReal [] [] 0 = 6 ∧ κ.logCostENNReal [] [] 1 ≤ 7 ∧
      (6 : ℝ≥0∞) ≤ κ.logCostENNReal [true] [] 0 ∧ κ.logCostENNReal [true] [] 0 ≤ 7 ∧
      κ.logCostENNReal [true] [] 1 ≤ 7 := by
  intro κ
  have h0 : κ.logCostENNReal [] [] 0 = 6 := by
    rw [κ.logCostENNReal_eq_ofReal, generatedThoughtCost_apply]
    have h64 : Real.logb 2 64 = 6 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num [h64]
  have h7 : ∀ {y : List Bool} {t : ℕ}, y.length + 32 * (t + 2) ≤ 128 →
      κ.logCostENNReal y [] t ≤ 7 := fun {y} {t} hle ↦ by
    have hnat : 1 * y.length + 32 * (t + 1 + 1) ≤ 128 := by omega
    have hreal : (1 : ℝ) * y.length + 32 * (t + 1 + 1) ≤ (2 : ℝ) ^ (7 : ℝ) := by
      exact_mod_cast hnat.trans (by norm_num)
    rw [κ.logCostENNReal_eq_ofReal, generatedThoughtCost_apply, ← ENNReal.ofReal_ofNat]
    simp only [List.length_nil, zero_add, Nat.cast_one]
    refine ENNReal.ofReal_le_ofReal ((Real.logb_le_logb_of_le (by norm_num)
      (by positivity) hreal).trans_eq (Real.logb_rpow (by norm_num) (by norm_num)))
  refine ⟨h0, h7 (by norm_num), ?_, h7 (by norm_num), h7 (by norm_num)⟩
  rw [← h0, κ.logCostENNReal_eq_ofReal, κ.logCostENNReal_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (Real.logb_le_logb_of_le (by norm_num) (κ.cost_pos [] [] 0)
    (by simp [κ, generatedThoughtCost_apply]))

private theorem bool_aprioriKt_nil_of_none {M : ThinkingLLM Bool} {κ : TokenTimeFun Bool}
    {y : List Bool} (k : ℕ) (hM : M.eot = false)
    (hp : M.model.nextProb (y ++ [false]) none = ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)))) :
    M.aprioriKt κ y [] [] = (k : ℝ≥0∞) + κ.logCostENNReal y [] 0 := by
  have heq : M.aprioriKt κ y [] [] =
      M.model.aprioriK (M.outputContext y []) [] + κ.logCostENNReal y [] 0 := by
    rw [M.aprioriKt_def]
    refine le_antisymm ((iInf_le _ 0).trans_eq (by rw [M.aprioriKtTerm_def, routePrefix_zero]))
      (le_iInf fun t ↦ ?_)
    rw [M.aprioriKtTerm_def, show routePrefix ([] : List Bool) t = [] by simp [routePrefix_def]]
    gcongr; exact κ.logCostENNReal_mono y [] (Nat.zero_le t)
  rw [heq, M.outputContext_def, M.model.aprioriK_def, M.model.seqProb_nil, List.append_nil, hM,
    hp, negLog2ENNReal_two_zpow_neg k]

private theorem bool_aprioriKt_singleton_true_le {M : ThinkingLLM Bool} {κ : TokenTimeFun Bool}
    {y : List Bool} (hM : M.eot = false) (hp : M.model.nextProb (y ++ [true, false]) none = 1)
    (hlog : κ.logCostENNReal y [] 1 ≤ 7) : M.aprioriKt κ y [] [true] ≤ 7 := by
  refine (M.aprioriKt_def _ _ _ _ ▸ iInf_le _ 1).trans ?_
  rw [M.aprioriKtTerm_def, M.outputContext_def, M.model.aprioriK_def, M.model.seqProb_nil,
    routePrefix_def, List.take_succ_cons, List.take_zero, List.append_assoc, List.cons_append,
    List.nil_append, hM, hp, negLog2ENNReal_one, zero_add]
  exact hlog

private theorem thinking_pos_neg_prog_of_apriori {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (κ : TokenTimeFun Sigma) {δ : ℝ} (hδ0 : 0 < δ)
    {p z : List Sigma} (hε : M.unpromptedPKtt κ δ z ≠ ⊤) (hp : M.pKtt κ δ p z ≠ ⊤) :
    (3 ≤ M.thinkingAprioriVal κ δ p z → ∀ ordΓ, 0 < M.thinkingProgVal ordΓ κ δ p z) ∧
      (M.thinkingAprioriVal κ δ p z ≤ -3 → ∀ ordΓ, M.thinkingProgVal ordΓ κ δ p z < 0) :=
  ⟨fun h3 ordΓ ↦ by linarith [h3, (abs_le.mp (M.prop_pkt_semantics_promptVal ordΓ κ hδ0 hε hp)).1],
   fun h3 ordΓ ↦ by linarith [h3, (abs_le.mp (M.prop_pkt_semantics_promptVal ordΓ κ hδ0 hε hp)).2]⟩

private noncomputable def mkWitnessLLM (N : ℕ) (nextP : List Bool → PMF (NextToken Bool))
    (hN : ∀ c : List Bool, N ≤ c.length → nextP c = PMF.pure none) : ThinkingLLM Bool :=
  { model := mkBoundedAutoregressiveLLM nextP N hN, eot := false }

@[simp] private theorem mkWitnessLLM_nextProb (N : ℕ) (nextP : List Bool → PMF (NextToken Bool))
    (hN : ∀ c : List Bool, N ≤ c.length → nextP c = PMF.pure none) :
    (mkWitnessLLM N nextP hN).model.nextProb = nextP :=
  mkBoundedAutoregressiveLLM_nextProb nextP N hN

@[simp] private theorem mkWitnessLLM_eot (N : ℕ) (nextP : List Bool → PMF (NextToken Bool))
    (hN : ∀ c : List Bool, N ≤ c.length → nextP c = PMF.pure none) :
    (mkWitnessLLM N nextP hN).eot = false := rfl

private theorem mkWitnessLLM_rollout_nil (N : ℕ) (nextP : List Bool → PMF (NextToken Bool))
    (hN : ∀ c : List Bool, N ≤ c.length → nextP c = PMF.pure none) (y : List Bool) :
    (mkWitnessLLM N nextP hN).rolloutPMF y [] = nextP y (some false) + nextP y none := by
  let M := mkWitnessLLM N nextP hN
  rw [M.rolloutPMF_apply, M.rolloutProb_eq_prod_of_not_mem y [] List.not_mem_nil]; simp [M]

private theorem mkWitnessLLM_rollout_true (N : ℕ) (nextP : List Bool → PMF (NextToken Bool))
    (hN : ∀ c : List Bool, N ≤ c.length → nextP c = PMF.pure none) (y : List Bool) :
    (mkWitnessLLM N nextP hN).rolloutPMF y [true] = nextP y (some true) *
      (nextP (y ++ [true]) (some false) + nextP (y ++ [true]) none) := by
  let M := mkWitnessLLM N nextP hN
  rw [M.rolloutPMF_apply, M.rolloutProb_eq_prod_of_not_mem y [true] (by simp [M])]; simp [M]

private theorem bool_unprompted_rollout_one_eq (M : ThinkingLLM Bool) (κ : TokenTimeFun Bool)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hroll : M.rolloutPMF [] [] = 1) :
    M.unpromptedPKtt κ δ [] = M.aprioriKt κ [] [] [] := by
  rw [M.unpromptedPKtt_apply, M.pKtt_def]
  exact le_antisymm
    (pmfLowerQuantile_le_of_singleton _ [] (hroll ▸ ENNReal.ofReal_le_one.mpr hδ1) le_rfl)
    (le_pmfLowerQuantile_of_one_sub_lt _ [] _
      (by rw [hroll, tsub_self]; exact ENNReal.ofReal_pos.mpr hδ0))

/-- Even the exact grid-restricted measure `\mathrm{pk}^\kappa_{M,\Delta_J}` can be arbitrarily far
from the unrestricted measure `\mathrm{pk}^\kappa_M` (`prompt_value_final.tex`, lines 1560–1562). -/
theorem gridMeasurePk_unbounded_gap_witness {J : ℕ} (hJ : 1 ≤ J) (B : ℝ) :
    ∃ (M : ThinkingLLM Bool) (κ : TokenTimeFun Bool) (z : List Bool),
      M.singleMeasurePk κ [] z ≠ ⊤ ∧ M.gridMeasurePk κ (dyadicQuantileGrid J) [] z ≠ ⊤ ∧
        B < (M.gridMeasurePk κ (dyadicQuantileGrid J) [] z).toReal -
          (M.singleMeasurePk κ [] z).toReal := by
  let δs : ℝ := (2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ))
  have hδs_pos : 0 < δs := zpow_pos (by norm_num) _
  have hδs_le : δs ≤ 1 / 2 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -((J + 1 : ℕ) : ℤ) ≤ -1)).trans_eq (by norm_num)
  let Nbig : ℕ := J + 9 + Nat.ceil (max 0 B); let ps : ℝ := (2 : ℝ) ^ (-(Nbig : ℤ))
  let nextP : List Bool → PMF (NextToken Bool) := fun c ↦ if 3 ≤ c.length then PMF.pure none else
    match c with
    | [] => mkBoolStepPMF δs (1 - δs) 0 hδs_pos.le (by linarith) le_rfl (by ring)
    | [true] => mkBoolStepPMF 0 1 0 le_rfl zero_le_one le_rfl (by ring)
    | [false] => mkBoolStepPMF 0 (1 - ps) ps le_rfl
        (sub_nonneg.mpr (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)))
        (zpow_pos (by norm_num) _).le (by ring)
    | [true, false] => mkBoolStepPMF 0 0 1 le_rfl le_rfl zero_le_one (by ring)
    | _ => PMF.pure none
  let M := mkWitnessLLM 3 nextP (fun _ hc ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hc).elim)
  let κ : TokenTimeFun Bool := generatedThoughtCost 1 32 (by norm_num) (by norm_num)
  obtain ⟨hlog0, hlog1, _, _, _⟩ := gen132_logCost_bounds
  have hp_nil : M.rolloutPMF [] [] = ENNReal.ofReal (1 - δs) := by
    rw [mkWitnessLLM_rollout_nil]; simp [nextP]
  have hp_true : M.rolloutPMF [] [true] = ENNReal.ofReal δs := by
    rw [mkWitnessLLM_rollout_true]; simp [nextP]
  have hX_nil : M.aprioriKt κ [] [] [] = (Nbig : ℝ≥0∞) + 6 := by
    rw [bool_aprioriKt_nil_of_none Nbig rfl (by simp only [M, mkWitnessLLM_nextProb, nextP]; rfl),
      hlog0]
  have hX_true : M.aprioriKt κ [] [] [true] ≤ 7 :=
    bool_aprioriKt_singleton_true_le rfl (by simp [M, nextP]) hlog1
  have hsingle : M.singleMeasurePk κ [] [] ≤ (J : ℝ≥0∞) + 8 := by
    rw [M.singleMeasurePk_def]; refine (iInf_le _ ⟨δs, hδs_pos, by linarith⟩).trans ?_
    have hq : M.pKtt κ δs [] [] ≤ 7 := M.pKtt_def κ δs [] [] ▸
      pmfLowerQuantile_le_of_singleton (M.rolloutPMF []) [true] (by rw [hp_true]) hX_true
    have hpen : negLog2ENNReal (ENNReal.ofReal δs) = (J : ℝ≥0∞) + 1 := by
      rw [show δs = (2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ)) from rfl, negLog2ENNReal_two_zpow_neg (J + 1),
        Nat.cast_add, Nat.cast_one]
    rw [hpen]; exact (add_le_add hq le_rfl).trans (by ring_nf; rfl)
  have hsum1 : ENNReal.ofReal (1 - δs) + ENNReal.ofReal δs = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hδs_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hgrid_lb : ((Nbig : ℝ≥0∞) + 6) ≤ M.gridMeasurePk κ (dyadicQuantileGrid J) [] [] := by
    rw [M.gridMeasurePk_def]; refine Finset.le_inf fun δ hδ ↦ ?_
    rw [dyadicQuantileGrid_def, Finset.mem_image] at hδ; obtain ⟨j, hj, rfl⟩ := hδ
    rw [Finset.mem_Icc] at hj
    have h1sub : 1 - M.rolloutPMF [] [] < ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) := by
      rw [hp_nil, ← hsum1, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (zpow_pos (by norm_num) _)).mpr
        (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
          (by dsimp [δs]; omega : -((J + 1 : ℕ) : ℤ) < -(j : ℤ)))
    exact (hX_nil ▸ M.pKtt_def _ _ _ _ ▸
      le_pmfLowerQuantile_of_one_sub_lt (M.rolloutPMF []) [] _ h1sub).trans le_self_add
  have hgrid_ub : M.gridMeasurePk κ (dyadicQuantileGrid J) [] [] ≤ (Nbig : ℝ≥0∞) + 7 := by
    rw [M.gridMeasurePk_def]
    refine (Finset.inf_le (dyadicQuantileGrid_def J ▸ Finset.mem_image.mpr
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJ⟩, rfl⟩)).trans ?_
    have hq_le : M.pKtt κ ((2 : ℝ) ^ (-((1 : ℕ) : ℤ))) [] [] ≤ (Nbig : ℝ≥0∞) + 6 :=
      M.pKtt_def _ _ _ _ ▸ pmfLowerQuantile_le_of_pair (M.rolloutPMF []) (a₀ := [])
        (by simp) (by rw [hp_nil, hp_true, hsum1]) (by norm_num) (by rw [hX_nil])
        (hX_true.trans (by norm_cast; omega))
    have hpen1 : negLog2ENNReal (ENNReal.ofReal ((2 : ℝ) ^ (-((1 : ℕ) : ℤ)))) = 1 := by
      simpa using negLog2ENNReal_two_zpow_neg 1
    rw [Nat.cast_one] at hq_le hpen1
    exact (add_le_add hq_le hpen1.le).trans (by ring_nf; rfl)
  have hs_fin : M.singleMeasurePk κ [] [] ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hsingle
  have hg_fin : M.gridMeasurePk κ (dyadicQuantileGrid J) [] [] ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) hgrid_ub
  refine ⟨M, κ, [], hs_fin, hg_fin, ?_⟩
  have hs_R : (M.singleMeasurePk κ [] []).toReal ≤ (J : ℝ) + 8 := by
    simpa [ENNReal.toReal_add (ENNReal.natCast_ne_top J) (by norm_num : (8 : ℝ≥0∞) ≠ ⊤)] using
      ENNReal.toReal_mono (by finiteness : (J : ℝ≥0∞) + 8 ≠ ⊤) hsingle
  have hg_R : (Nbig : ℝ) + 6 ≤ (M.gridMeasurePk κ (dyadicQuantileGrid J) [] []).toReal := by
    simpa [ENNReal.toReal_add (ENNReal.natCast_ne_top Nbig) (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)] using
      ENNReal.toReal_mono hg_fin hgrid_lb
  have hB : B ≤ (Nat.ceil (max 0 B) : ℝ) := (le_max_right 0 B).trans (Nat.le_ceil _)
  have hN : (Nbig : ℝ) = (J : ℝ) + 9 + (Nat.ceil (max 0 B) : ℝ) := by simp [Nbig]
  linarith

/-- Constructive sign-reversal witness between non-thinking and thinking prompt values (abstract &
Section 6–7, `prompt_value_final.tex`, lines 1570–1573, 1931–1933): under the `1 : 32`
generated-thought cost `κ`, there exist a `ThinkingLLM Bool` `M`, prompt `p` (`M.eot ∉ p`), and
artifact `z` with positive non-thinking probabilities and finite thinking complexities such that `p`
strictly hurts both a-priori and program-based non-thinking prompt value (`< 0`) while strictly
helping both a-priori and program-based thinking prompt value (`> 0`). -/
theorem thinking_reverses_nonthinking_verdict_witness :
    let κ : TokenTimeFun Bool := generatedThoughtCost 1 32 (by norm_num) (by norm_num)
    ∃ (M : ThinkingLLM Bool) (p z : List Bool),
      M.eot ∉ p ∧ 0 < M.model.unpromptedProb z ∧ 0 < M.model.seqProb p z ∧
        M.unpromptedPKtt κ (1 / 2) z ≠ ⊤ ∧ M.pKtt κ (1 / 2) p z ≠ ⊤ ∧
        M.model.aprioriPromptVal p z < 0 ∧ (∀ ordΓ, M.model.progPromptVal ordΓ p z < 0) ∧
        0 < M.thinkingAprioriVal κ (1 / 2) p z ∧
        (∀ ordΓ, 0 < M.thinkingProgVal ordΓ κ (1 / 2) p z) := by
  intro κ
  let ps : ℝ := (2 : ℝ) ^ (-(12 : ℤ))
  let nextP : List Bool → PMF (NextToken Bool) := fun c ↦ if 4 ≤ c.length then PMF.pure none else
    match c with
    | [] => mkBoolStepPMF 0 (3 / 4) (1 / 4) le_rfl (by norm_num) (by norm_num) (by norm_num)
    | [false] => mkBoolStepPMF 0 (1 - ps) ps le_rfl (by norm_num [ps]) (by positivity) (by ring)
    | [true] => mkBoolStepPMF (3 / 4) (7 / 32) (1 / 32) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    | [true, true] => mkBoolStepPMF 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
    | [true, true, false] => mkBoolStepPMF 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
    | _ => PMF.pure none
  let M := mkWitnessLLM 4 nextP (fun _ hc ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hc).elim)
  obtain ⟨hlog0, _, _, _, hlogp1⟩ := gen132_logCost_bounds
  have hunp_prob : M.model.unpromptedProb [] = ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℤ))) := by
    rw [M.model.unpromptedProb_apply, M.model.seqProb_nil]; simp [M, nextP]; norm_num
  have hpr_prob : M.model.seqProb [true] [] = ENNReal.ofReal ((2 : ℝ) ^ (-(5 : ℤ))) := by
    rw [M.model.seqProb_nil]; simp [M, nextP]; norm_num
  have hap_val : M.model.aprioriPromptVal [true] [] = -3 := by
    rw [M.model.aprioriPromptVal_def, M.model.unpromptedAprioriK_apply, M.model.aprioriK_def,
      M.model.aprioriK_def, ← M.model.unpromptedProb_apply, hunp_prob, hpr_prob,
      show (-(2 : ℤ) : ℤ) = -((2 : ℕ) : ℤ) from rfl,
      show (-(5 : ℤ) : ℤ) = -((5 : ℕ) : ℤ) from rfl,
      negLog2ENNReal_two_zpow_neg 2, negLog2ENNReal_two_zpow_neg 5]; norm_num
  have hunp_roll : M.rolloutPMF [] [] = 1 := by
    rw [mkWitnessLLM_rollout_nil]; simp only [nextP, List.length_nil,
      Nat.not_le_of_lt (by decide : 0 < 4), ↓reduceIte, mkBoolStepPMF_some_false,
      mkBoolStepPMF_none]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hunp_pKtt : M.unpromptedPKtt κ (1 / 2) [] = 18 := by
    rw [bool_unprompted_rollout_one_eq M κ (by norm_num) (by norm_num) hunp_roll,
      bool_aprioriKt_nil_of_none 12 rfl (by simp only [M, mkWitnessLLM_nextProb, nextP]; rfl),
      hlog0]; norm_num
  have hp_roll : M.rolloutPMF [true] [true] = ENNReal.ofReal (3 / 4) := by
    rw [mkWitnessLLM_rollout_true]; simp [nextP]
  have hp_pKtt_le : M.pKtt κ (1 / 2) [true] [] ≤ 7 := M.pKtt_def _ _ _ _ ▸
    pmfLowerQuantile_le_of_singleton (M.rolloutPMF [true]) [true]
      (by rw [hp_roll]; exact ENNReal.ofReal_le_ofReal (by norm_num))
      (bool_aprioriKt_singleton_true_le rfl (by simp [M, nextP]) hlogp1)
  have hunp_pos : 0 < M.model.unpromptedProb [] :=
    hunp_prob ▸ ENNReal.ofReal_pos.mpr (by positivity)
  have hpr_pos : 0 < M.model.seqProb [true] [] := hpr_prob ▸ ENNReal.ofReal_pos.mpr (by positivity)
  have hunp_fin : M.unpromptedPKtt κ (1 / 2) [] ≠ ⊤ := by rw [hunp_pKtt]; norm_num
  have hp_fin : M.pKtt κ (1 / 2) [true] [] ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp_pKtt_le
  have hth_val : 11 ≤ M.thinkingAprioriVal κ (1 / 2) [true] [] := by
    rw [M.thinkingAprioriVal_def, hunp_pKtt]
    have hleR : (M.pKtt κ (1 / 2) [true] []).toReal ≤ 7 := by
      simpa using ENNReal.toReal_mono (by norm_num) hp_pKtt_le
    norm_num; linarith
  refine ⟨M, [true], [], by simp [M], hunp_pos, hpr_pos, hunp_fin, hp_fin,
    by linarith, fun ordΓ ↦ ?_, by linarith,
    (thinking_pos_neg_prog_of_apriori M κ (by norm_num) hunp_fin hp_fin).1 (by linarith)⟩
  linarith [hap_val, (abs_lt.mp
    (M.model.abs_progPromptVal_sub_aprioriPromptVal_lt_two ordΓ hunp_pos hpr_pos)).2]

/-- Constructive quantile-dependence sign-reversal witness (Section 6, `prompt_value_final.tex`,
lines 1573–1575, 1931–1933): the same prompt `p` strictly helps thinking prompt value at quantile
`δ₁ = 1 / 4` while strictly hurting thinking prompt value at quantile `δ₂ = 3 / 4`. -/
theorem quantile_dependence_sign_reversal_witness :
    let κ : TokenTimeFun Bool := generatedThoughtCost 1 32 (by norm_num) (by norm_num)
    ∃ (M : ThinkingLLM Bool) (p z : List Bool) (δ₁ δ₂ : ℝ),
      M.eot ∉ p ∧ δ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ δ₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ δ₁ < δ₂ ∧
        M.unpromptedPKtt κ δ₁ z ≠ ⊤ ∧ M.pKtt κ δ₁ p z ≠ ⊤ ∧
        M.unpromptedPKtt κ δ₂ z ≠ ⊤ ∧ M.pKtt κ δ₂ p z ≠ ⊤ ∧
        0 < M.thinkingAprioriVal κ δ₁ p z ∧ (∀ ordΓ, 0 < M.thinkingProgVal ordΓ κ δ₁ p z) ∧
        M.thinkingAprioriVal κ δ₂ p z < 0 ∧
        (∀ ordΓ, M.thinkingProgVal ordΓ κ δ₂ p z < 0) := by
  intro κ
  let p4 : ℝ := (2 : ℝ) ^ (-(4 : ℤ)); let p10 : ℝ := (2 : ℝ) ^ (-(10 : ℤ))
  let nextP : List Bool → PMF (NextToken Bool) := fun c ↦ if 4 ≤ c.length then PMF.pure none else
    match c with
    | [] => mkBoolStepPMF 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
    | [false] => mkBoolStepPMF 0 (1 - p4) p4 le_rfl (by norm_num [p4]) (by positivity) (by ring)
    | [true] => mkBoolStepPMF (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
    | [true, true] => mkBoolStepPMF 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
    | [true, false] => mkBoolStepPMF 0 (1 - p10) p10 le_rfl (by norm_num [p10]) (by positivity)
        (by ring)
    | [true, true, false] => mkBoolStepPMF 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
    | _ => PMF.pure none
  let M := mkWitnessLLM 4 nextP (fun _ hc ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hc).elim)
  obtain ⟨hlog0, _, hlogp0_lb, hlogp0_ub, hlogp1⟩ := gen132_logCost_bounds
  have hunp_roll : M.rolloutPMF [] [] = 1 := by rw [mkWitnessLLM_rollout_nil]; simp [nextP]
  have hunp_eq : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → M.unpromptedPKtt κ δ [] = 10 := fun h0 h1 ↦ by
    rw [bool_unprompted_rollout_one_eq M κ h0 h1 hunp_roll,
      bool_aprioriKt_nil_of_none 4 rfl (by simp only [M, mkWitnessLLM_nextProb, nextP]; rfl), hlog0]
    norm_num
  have hp_nil : M.rolloutPMF [true] [] = ENNReal.ofReal (1 / 2) := by
    rw [mkWitnessLLM_rollout_nil]; simp [nextP]
  have hp_true : M.rolloutPMF [true] [true] = ENNReal.ofReal (1 / 2) := by
    rw [mkWitnessLLM_rollout_true]; simp [nextP]
  have hXp_true : M.aprioriKt κ [true] [] [true] ≤ 7 :=
    bool_aprioriKt_singleton_true_le rfl (by simp [M, nextP]) hlogp1
  have hXp_nil : 16 ≤ M.aprioriKt κ [true] [] [] ∧ M.aprioriKt κ [true] [] [] ≤ 17 := by
    rw [bool_aprioriKt_nil_of_none 10 rfl (by simp only [M, mkWitnessLLM_nextProb, nextP]; rfl)]
    exact ⟨(by norm_num : (16 : ℝ≥0∞) ≤ 10 + 6).trans (add_le_add le_rfl hlogp0_lb),
      (add_le_add le_rfl hlogp0_ub).trans (by norm_num)⟩
  have hq1_le : M.pKtt κ (1 / 4) [true] [] ≤ 7 := M.pKtt_def _ _ _ _ ▸
    pmfLowerQuantile_le_of_singleton (M.rolloutPMF [true]) [true]
      (by rw [hp_true]; exact ENNReal.ofReal_le_ofReal (by norm_num)) hXp_true
  have hq2 : 16 ≤ M.pKtt κ (3 / 4) [true] [] ∧ M.pKtt κ (3 / 4) [true] [] ≤ 17 := by
    rw [M.pKtt_def]
    have hsum1 : M.rolloutPMF [true] [] + M.rolloutPMF [true] [true] = 1 := by
      rw [hp_nil, hp_true, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hsub : 1 - M.rolloutPMF [true] [] = ENNReal.ofReal (1 / 2) := by
      rw [← hsum1, hp_true, ENNReal.add_sub_cancel_left (hp_nil ▸ ENNReal.ofReal_ne_top)]
    refine ⟨hXp_nil.1.trans (le_pmfLowerQuantile_of_one_sub_lt (M.rolloutPMF [true]) [] _
        (by rw [hsub]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))),
      pmfLowerQuantile_le_of_pair (M.rolloutPMF [true]) (by simp) hsum1 (by norm_num) hXp_nil.2
        (hXp_true.trans (by norm_num))⟩
  have hu1_fin : M.unpromptedPKtt κ (1 / 4) [] ≠ ⊤ := by
    rw [hunp_eq (by norm_num) (by norm_num)]; norm_num
  have hp1_fin : M.pKtt κ (1 / 4) [true] [] ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq1_le
  have hu2_fin : M.unpromptedPKtt κ (3 / 4) [] ≠ ⊤ := by
    rw [hunp_eq (by norm_num) (by norm_num)]; norm_num
  have hp2_fin : M.pKtt κ (3 / 4) [true] [] ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq2.2
  have hval1 : 3 ≤ M.thinkingAprioriVal κ (1 / 4) [true] [] := by
    rw [M.thinkingAprioriVal_def, hunp_eq (by norm_num) (by norm_num)]
    have hleR : (M.pKtt κ (1 / 4) [true] []).toReal ≤ 7 := by
      simpa using ENNReal.toReal_mono (by norm_num) hq1_le
    norm_num; linarith
  have hval2 : M.thinkingAprioriVal κ (3 / 4) [true] [] ≤ -6 := by
    rw [M.thinkingAprioriVal_def, hunp_eq (by norm_num) (by norm_num)]
    have hgeR : 16 ≤ (M.pKtt κ (3 / 4) [true] []).toReal := by
      simpa using ENNReal.toReal_mono hp2_fin hq2.1
    norm_num; linarith
  exact ⟨M, [true], [], 1 / 4, 3 / 4, by simp [M], ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, hu1_fin, hp1_fin, hu2_fin, hp2_fin,
    by linarith, (thinking_pos_neg_prog_of_apriori M κ (by norm_num) hu1_fin hp1_fin).1 hval1,
    by linarith,
    (thinking_pos_neg_prog_of_apriori M κ (by norm_num) hu2_fin hp2_fin).2 (by linarith)⟩

/-- Joint intended-domain non-vacuity witness for verified acceptance:
there exist a `ThinkingLLM Bool` `M`, verifier `V : List Bool → Bool`, prompt `p` with `M.eot ∉ p`,
and `1 : 32` generated-thought cost `κ` such that both acceptance-cost medians (`τ_ε`, `τ_p`) are
finite and positive, `τ_p < τ_ε` (`\widetilde{Val}^\kappa_{M_V, 1/2}(p; ACC) > 0`), and the
proper-time search costs `W_ε`, `W_p` are finite. -/
theorem verified_acceptance_nonvacuity_witness :
    let κ : TokenTimeFun (VerdictToken Bool) :=
      generatedThoughtCost 1 32 (by norm_num) (by norm_num)
    ∃ (M : ThinkingLLM Bool) (V : List Bool → Bool) (p : List Bool),
      M.eot ∉ p ∧
        pmfLowerQuantile (M.rolloutPMF []) (1 / 2) (acceptanceCost V κ []) ≠ ⊤ ∧
        pmfLowerQuantile (M.rolloutPMF p) (1 / 2) (acceptanceCost V κ p) ≠ ⊤ ∧
        0 < (verdictThinkingLLM M V).thinkingAprioriVal κ (1 / 2) (p.map Sum.inl) [accToken] ∧
        properTimeSearchCost M V κ [] ≠ ⊤ ∧
        properTimeSearchCost M V κ p ≠ ⊤ := by
  intro κ
  let nextP : List Bool → PMF (NextToken Bool) := fun c ↦ if 3 ≤ c.length then PMF.pure none else
    match c with
    | [] => mkBoolStepPMF 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
    | [true] => mkBoolStepPMF 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
    | _ => PMF.pure none
  let M := mkWitnessLLM 3 nextP (fun _ hc ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hc).elim)
  let V : List Bool → Bool := fun c ↦ decide (1 ≤ c.length)
  have hcost0 : ∀ {y H : List Bool}, V (y ++ routePrefix H 0) = true →
      acceptanceCost V κ y H ≤ κ.costENNReal (y.map Sum.inl) [accToken] 0 := fun {y H} hV ↦ by
    rw [acceptanceCost_def]; exact (iInf_le _ 0).trans_eq (by simp only [hV, ↓reduceIte])
  have hε_roll : M.rolloutPMF [] [true] = 1 := by
    rw [mkWitnessLLM_rollout_true]; simp [nextP]
  have hp_roll : M.rolloutPMF [true] [] = 1 := by
    rw [mkWitnessLLM_rollout_nil]; simp [nextP]
  have hCε_eq : acceptanceCost V κ [] [true] = κ.costENNReal [] [accToken] 1 := by
    rw [acceptanceCost_eq_finset_inf_Iic]
    have hV0 : V ([] ++ routePrefix [true] 0) = false := by simp [V, routePrefix_zero]
    have hV1 : V ([] ++ routePrefix [true] 1) = true := by simp [V, routePrefix_def]
    have hset : (Finset.Iic ([true] : List Bool).length) = ({0, 1} : Finset ℕ) := by decide
    rw [hset, Finset.inf_insert, Finset.inf_singleton]
    simp only [hV0, Bool.false_eq_true, ↓reduceIte, hV1, top_inf_eq, List.map_nil]
  have hCp_le : acceptanceCost V κ [true] [] ≤ κ.costENNReal ([true].map Sum.inl) [accToken] 0 :=
    hcost0 (by simp [V, routePrefix_zero])
  have hτε_eq : pmfLowerQuantile (M.rolloutPMF []) (1 / 2) (acceptanceCost V κ []) =
      κ.costENNReal [] [accToken] 1 :=
    le_antisymm
      (pmfLowerQuantile_le_of_singleton (M.rolloutPMF []) [true]
        (hε_roll ▸ ENNReal.ofReal_le_one.mpr (by norm_num)) hCε_eq.le)
      (hCε_eq ▸ le_pmfLowerQuantile_of_one_sub_lt (M.rolloutPMF []) [true] _
        (by rw [hε_roll, tsub_self]; exact ENNReal.ofReal_pos.mpr (by norm_num)))
  have hτp_eq : pmfLowerQuantile (M.rolloutPMF [true]) (1 / 2) (acceptanceCost V κ [true]) =
      κ.costENNReal ([true].map Sum.inl) [accToken] 0 := by
    have hCp_eq : acceptanceCost V κ [true] [] = κ.costENNReal ([true].map Sum.inl) [accToken] 0 :=
      le_antisymm hCp_le (acceptanceCost_def V κ [true] [] ▸ le_iInf fun t ↦ by
        split_ifs <;> [exact κ.costENNReal_mono _ _ (Nat.zero_le t); exact le_top])
    exact le_antisymm
      (pmfLowerQuantile_le_of_singleton (M.rolloutPMF [true]) []
        (hp_roll ▸ ENNReal.ofReal_le_one.mpr (by norm_num)) hCp_eq.le)
      (hCp_eq ▸ le_pmfLowerQuantile_of_one_sub_lt (M.rolloutPMF [true]) [] _
        (by rw [hp_roll, tsub_self]; exact ENNReal.ofReal_pos.mpr (by norm_num)))
  have hτε_fin : pmfLowerQuantile (M.rolloutPMF []) (1 / 2) (acceptanceCost V κ []) ≠ ⊤ := by
    rw [hτε_eq]; exact κ.costENNReal_ne_top _ _ _
  have hτp_fin :
      pmfLowerQuantile (M.rolloutPMF [true]) (1 / 2) (acceptanceCost V κ [true]) ≠ ⊤ := by
    rw [hτp_eq]; exact κ.costENNReal_ne_top _ _ _
  have hratio : 1 <
      (pmfLowerQuantile (M.rolloutPMF []) (1 / 2) (acceptanceCost V κ [])).toReal /
        (pmfLowerQuantile (M.rolloutPMF [true]) (1 / 2) (acceptanceCost V κ [true])).toReal := by
    rw [hτε_eq, hτp_eq, κ.costENNReal_def, κ.costENNReal_def,
      ENNReal.toReal_ofReal (κ.cost_nonneg _ _ _), ENNReal.toReal_ofReal (κ.cost_nonneg _ _ _)]
    simp only [κ, generatedThoughtCost_apply, List.length_nil, List.length_map,
      List.length_singleton]
    norm_num
  have hval_pos : 0 < (verdictThinkingLLM M V).thinkingAprioriVal κ (1 / 2)
      (([true] : List Bool).map Sum.inl) [accToken] := by
    rw [verdict_promptVal_eq_logb_ratio M V κ (by norm_num) (by simp [M]) hτε_fin hτp_fin]
    exact Real.logb_pos (by norm_num) hratio
  have hWε_fin : properTimeSearchCost M V κ [] ≠ ⊤ := by
    rw [← iInf_quantile_div_eq_properTimeSearchCost]
    have hle := iInf_le (fun δ : Set.Ioc (0 : ℝ) 1 ↦
      pmfLowerQuantile (M.rolloutPMF []) δ.1 (acceptanceCost V κ []) / ENNReal.ofReal δ.1)
      ⟨1 / 2, by norm_num, by norm_num⟩
    exact ne_top_of_le_ne_top
      (ENNReal.div_ne_top hτε_fin (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hle
  have hWp_fin : properTimeSearchCost M V κ [true] ≠ ⊤ := by
    rw [← iInf_quantile_div_eq_properTimeSearchCost]
    have hle := iInf_le (fun δ : Set.Ioc (0 : ℝ) 1 ↦
      pmfLowerQuantile (M.rolloutPMF [true]) δ.1 (acceptanceCost V κ [true]) / ENNReal.ofReal δ.1)
      ⟨1 / 2, by norm_num, by norm_num⟩
    exact ne_top_of_le_ne_top
      (ENNReal.div_ne_top hτp_fin (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hle
  exact ⟨M, V, [true], by simp [M], hτε_fin, hτp_fin, hval_pos, hWε_fin, hWp_fin⟩

end BoolWitnesses

end Papers.arxiv_2608_16438
