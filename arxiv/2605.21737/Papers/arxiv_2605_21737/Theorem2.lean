module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737, https://arxiv.org/abs/2605.21737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_21737.Defs
public import Papers.arxiv_2605_21737.WeightedMartingaleCLT

import PaperLib.NumberTheory.SteinhausMultiplicative.AsymptoticPillars
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Papers.arxiv_2605_21737.BernoulliMoments
import Papers.arxiv_2605_21737.PrimeShells
import Papers.arxiv_2605_21737.QuadrupleMoments

/-!
# Proof of Theorem 2 and Heuristic Joint CLT

This module formalizes **Theorem 2** and the **Heuristic Joint CLT**
(`main.tex:209-210`) of Max Wenqiang Xu's paper *Escaping Chaos in Random Multiplicative Functions*
(`arXiv:2605.21737`):

1. **Concentration of Bernoulli subset statistics**:
   Whenever $\rho_N(1-\rho_N)N \to \infty$ (in particular, whenever $\rho_N < 1$ eventually,
   $\rho_N N \to \infty$, and $(1 - \rho_N)^{-1} = o((\log \log N)^{1/2})$), Markov's inequality
   combined with the variance and quadruple-moment estimates from `Defs`, `BernoulliMoments`, and
   `QuadrupleMoments` shows that a random Bernoulli($\rho_N$) subset
   $\mathcal{A}_b \subseteq \{1, \dots, N\}$ simultaneously satisfies with probability $1 - o(1)$:
   - $|A_b| / (\rho_N N) \to 1$,
   - $V_N(b) / (\rho_N(1-\rho_N)N) \to 1$, where $V_N(b) = \sum_{n=1}^N w_b(n)^2$,
   - the three Soundararajan–Xu four-tuple and shell-diagonal ratios are $o(1)$.
2. **Weighted sum CLT for most realizations of $w$** (`main.tex:252`):
   `theorem_two_weighted_most_sets` establishes
   $(\rho_N(1-\rho_N)N)^{-1/2} \sum_{n=1}^N w_b(n) f(n) \xrightarrow{d} \mathcal{CN}(0, 1)$
   for most realizations $b$ whenever $\rho_N(1-\rho_N)N \to \infty$.
3. **Theorem 2 (`theorem_two_most_sets`, `theorem_two_exists`)**:
   Under $(1-\rho_N)^{-1} = o((\log \log N)^{1/2})$ and $\rho_N N \to \infty$, Harper's full-sum
   first-moment bound kills the recentering shift $\rho_N \sum_{n=1}^N f(n)$ in $L^1(P)$, giving
   both high-probability convergence in distribution of
   $((1-\rho_N)|A_b|)^{-1/2} \sum_{n \in A_b} f(n) \xrightarrow{d} \mathcal{CN}(0, 1)$
   over `bernoulliSubsetMeasure N (ρ N)` and the deterministic existence of a sequence
   $A_N \subseteq \{1, \dots, N\}$ with $|A_N| / (\rho_N N) \to 1$.
4. **Heuristic joint CLT (`heuristic_joint_tendstoInDistribution`)**:
   On `(bernoulliSubsetMeasure N (ρ N)).prod P`,
   $((1-\rho_N)\rho_N N)^{-1/2} \sum_{n \in \mathcal{A}_b} f(n) \xrightarrow{d} \mathcal{CN}(0, 1)$.

## Main declarations

- `Papers.arxiv_2605_21737.tendsto_mul_one_sub_mul_nat_atTop`
- `Papers.arxiv_2605_21737.theorem_two_weighted_most_sets`
- `Papers.arxiv_2605_21737.theorem_two_steinhausChar_most_sets`
- `Papers.arxiv_2605_21737.theorem_two_most_sets`
- `Papers.arxiv_2605_21737.theorem_two_steinhausChar_exists`
- `Papers.arxiv_2605_21737.theorem_two_exists`
- `Papers.arxiv_2605_21737.heuristic_joint_tendstoInDistribution`

## Source correspondence

Corresponds to Theorem 2 (`\label{thm M2}`, `main.tex:174-179`),
its proof in Section 2 (`main.tex:238-282`), and the Heuristic joint convergence in distribution
(`main.tex:208-211`) of `arXiv:2605.21737`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
  SteinhausMultiplicative
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_21737

/-! ### 1. Measurability Helpers and Density-Divergence Bounds -/

/-- Almost-everywhere measurability for real-scaled finite sums of a Steinhaus RMF. -/
theorem IsSteinhausRMF.aemeasurable_smul_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {A : Finset ℕ} (hA : ∀ n ∈ A, 1 ≤ n)
    (r : ℝ) :
    AEMeasurable (fun ω ↦ r • ∑ n ∈ A, f n ω) P := by
  have h := (hf.identDistrib_sum hA (fun _ ↦ (r : ℂ))).aemeasurable_fst
  convert h using 1
  ext ω
  simp [Complex.real_smul, Finset.mul_sum]

/-- Almost-everywhere measurability for real-weighted finite sums of a Steinhaus RMF. -/
theorem IsSteinhausRMF.aemeasurable_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {A : Finset ℕ} (hA : ∀ n ∈ A, 1 ≤ n)
    (r : ℝ) (w : ℕ → ℝ) :
    AEMeasurable (fun ω ↦ r • ∑ n ∈ A, (w n : ℂ) * f n ω) P := by
  have h := (hf.identDistrib_sum hA (fun n ↦ (r : ℂ) * (w n : ℂ))).aemeasurable_fst
  convert h using 1
  ext ω
  simp [Complex.real_smul, Finset.mul_sum, mul_assoc]

/-- If `ρ N < 1` eventually, `ρ N * N → ∞`, and `(1 - ρ N)⁻¹ = o((log (log N))^(1/2))`,
then `ρ N * (1 - ρ N) * N → ∞`. -/
theorem tendsto_mul_one_sub_mul_nat_atTop {ρ : ℕ → I}
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    (hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) :
    Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop := by
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsqrt_top : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      |>.congr (fun N ↦ (Real.sqrt_eq_rpow (N : ℝ)).symm)
  have hmin_top : Tendsto (fun N ↦ min ((1 / 2 : ℝ) * ((ρ N : ℝ) * N))
      ((1 / 2 : ℝ) * √(N : ℝ))) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ :=
      tendsto_atTop_atTop.mp (hρN.const_mul_atTop (r := (1 / 2 : ℝ)) (by norm_num)) B
    obtain ⟨N₂, hN₂⟩ :=
      tendsto_atTop_atTop.mp (hsqrt_top.const_mul_atTop (r := (1 / 2 : ℝ)) (by norm_num)) B
    exact ⟨max N₁ N₂, fun N hN ↦ le_min (hN₁ N (le_of_max_le_left hN))
      (hN₂ N (le_of_max_le_right hN))⟩
  refine tendsto_atTop_mono' atTop ?_ hmin_top
  filter_upwards [hρ_lt, hρ_gap.bound one_pos, hlog_top.eventually_ge_atTop 1,
    eventually_ge_atTop 16] with N hlt hbd hll hN16
  have h1p_pos : 0 < 1 - (ρ N : ℝ) := sub_pos.mpr hlt
  have hN_pos : (0 : ℝ) < N := by positivity
  have hll_pos : 0 < (Real.log (Real.log N)) ^ (1 / 2 : ℝ) := by positivity
  have hinv_le : (1 - (ρ N : ℝ))⁻¹ ≤ (Real.log (Real.log N)) ^ (1 / 2 : ℝ) := by
    have hbd' := hbd
    rw [Real.norm_of_nonneg (inv_nonneg.mpr h1p_pos.le),
      Real.norm_of_nonneg hll_pos.le, one_mul] at hbd'
    exact hbd'
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by norm_cast; omega)
  have hll_le_N : Real.log (Real.log N) ≤ N := by
    have h1 : Real.log (Real.log N) ≤ Real.log N - 1 :=
      Real.log_le_sub_one_of_pos hlogN_pos
    have h2 : Real.log N ≤ N - 1 := Real.log_le_sub_one_of_pos hN_pos
    linarith
  have hll_le_sqrt : (Real.log (Real.log N)) ^ (1 / 2 : ℝ) ≤ √(N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by linarith) hll_le_N (by norm_num)
  have h1p_ge_inv_sqrt : (√(N : ℝ))⁻¹ ≤ 1 - (ρ N : ℝ) := by
    have h1 : (√(N : ℝ))⁻¹ ≤ ((Real.log (Real.log N)) ^ (1 / 2 : ℝ))⁻¹ :=
      inv_anti₀ hll_pos hll_le_sqrt
    have h2 : ((Real.log (Real.log N)) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 - (ρ N : ℝ) :=
      inv_le_of_inv_le₀ h1p_pos hinv_le
    exact h1.trans h2
  by_cases hhalf : (ρ N : ℝ) ≤ 1 / 2
  · have h1p_ge : (1 / 2 : ℝ) ≤ 1 - (ρ N : ℝ) := by linarith
    have hlow : (1 / 2 : ℝ) * ((ρ N : ℝ) * N) ≤ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N := by
      have hpN : 0 ≤ (ρ N : ℝ) * N := mul_nonneg (ρ N).2.1 hN_pos.le
      calc (1 / 2 : ℝ) * ((ρ N : ℝ) * N)
          ≤ (1 - (ρ N : ℝ)) * ((ρ N : ℝ) * N) := mul_le_mul_of_nonneg_right h1p_ge hpN
        _ = (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N := by ring
    exact (min_le_left _ _).trans hlow
  · have hp_ge : (1 / 2 : ℝ) ≤ (ρ N : ℝ) := by linarith
    have hlow : (1 / 2 : ℝ) * √(N : ℝ) ≤ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N := by
      calc (1 / 2 : ℝ) * √(N : ℝ)
          = (1 / 2 : ℝ) * (√(N : ℝ))⁻¹ * (√(N : ℝ) * √(N : ℝ)) := by
            have hs : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
            field_simp [hs]
        _ = (1 / 2 : ℝ) * (√(N : ℝ))⁻¹ * N := by rw [Real.mul_self_sqrt hN_pos.le]
        _ ≤ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N := by
            refine mul_le_mul_of_nonneg_right ?_ hN_pos.le
            exact mul_le_mul hp_ge h1p_ge_inv_sqrt (by positivity) (ρ N).2.1
    exact (min_le_right _ _).trans hlow

/-! ### 2. Bernoulli Concentration Events and High-Probability Weighted CLT -/

private def bernoulliTotalError (ρ : ℕ → I) (N : ℕ) : ℝ :=
  let v := (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N
  let μ := bernoulliSubsetMeasure N (ρ N)
  ((v)⁻¹ +
    (∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) ∂μ) / v ^ 2 +
    (∫ b, crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ) / v ^ 4 +
    (∫ b, sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ) / v ^ 4)

private def bernoulliThreshold (ρ : ℕ → I) (N : ℕ) : ℝ :=
  (bernoulliTotalError ρ N + ((N : ℝ) + 1)⁻¹) ^ (1 / 4 : ℝ)

private lemma bernoulliTotalError_nonneg (ρ : ℕ → I) (N : ℕ) :
    0 ≤ bernoulliTotalError ρ N := by
  dsimp only [bernoulliTotalError]
  have hv : 0 ≤ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N :=
    mul_nonneg (mul_nonneg (ρ N).2.1 (sub_nonneg.mpr (ρ N).2.2)) (Nat.cast_nonneg N)
  have h3 : 0 ≤ ∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b)
      ∂bernoulliSubsetMeasure N (ρ N) :=
    integral_nonneg fun b ↦ shellSqDiagSum_nonneg N _
  have h4 : 0 ≤ ∫ b, crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2
      ∂bernoulliSubsetMeasure N (ρ N) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h5 : 0 ≤ ∫ b, sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2
      ∂bernoulliSubsetMeasure N (ρ N) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  positivity

private lemma bernoulliThreshold_pos (ρ : ℕ → I) (N : ℕ) :
    0 < bernoulliThreshold ρ N := by
  dsimp only [bernoulliThreshold]
  have hpos : 0 < bernoulliTotalError ρ N + ((N : ℝ) + 1)⁻¹ :=
    add_pos_of_nonneg_of_pos (bernoulliTotalError_nonneg ρ N) (by positivity)
  exact Real.rpow_pos_of_pos hpos _

private lemma bernoulliThreshold_pow_four (ρ : ℕ → I) (N : ℕ) :
    bernoulliThreshold ρ N ^ 4 = bernoulliTotalError ρ N + ((N : ℝ) + 1)⁻¹ := by
  dsimp only [bernoulliThreshold]
  have hnn : 0 ≤ bernoulliTotalError ρ N + ((N : ℝ) + 1)⁻¹ :=
    add_nonneg (bernoulliTotalError_nonneg ρ N) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private lemma tendsto_bernoulliThreshold_zero {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop) :
    Tendsto (bernoulliThreshold ρ) atTop (𝓝 0) := by
  have h_tot : Tendsto (bernoulliTotalError ρ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hμ
    have h2 := tendsto_integral_shellSqDiagSum_div_sq hμ
    have h3 := tendsto_integral_sq_crossCorrelationSum_div hμ
    have h4 := tendsto_integral_sq_sameShellLindSum_div hμ
    change Tendsto (fun N ↦ bernoulliTotalError ρ N) atTop (𝓝 0)
    dsimp only [bernoulliTotalError]
    simpa only [add_zero] using ((h1.add h2).add h3).add h4
  have h_nat : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_sum : Tendsto (fun N ↦ bernoulliTotalError ρ N + ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [add_zero] using h_tot.add h_nat
  change Tendsto (fun N ↦ bernoulliThreshold ρ N) atTop (𝓝 0)
  dsimp only [bernoulliThreshold]
  simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
    h_sum.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))

private def goodWeightEvent (ρ : ℕ → I) (η : ℕ → ℝ) (N : ℕ) :
    Set (Finset.Icc 1 N → Bool) :=
  let v := (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N
  {b | |(∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v - 1| ≤ η N ∧
       shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) / v ^ 2 ≤ η N ∧
       |crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b)| / v ^ 2 ≤ η N ∧
       |sameShellLindSum N (centeredWeight N (ρ N : ℝ) b)| / v ^ 2 ≤ η N}

private def goodSubsetEvent (ρ : ℕ → I) (η : ℕ → ℝ) (N : ℕ) :
    Set (Finset.Icc 1 N → Bool) :=
  goodWeightEvent ρ η N ∩
    {b | |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| ≤ η N}

private lemma tendsto_prob_goodWeightEvent_one {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop) :
    Tendsto (fun N ↦ (bernoulliSubsetMeasure N (ρ N)).real
      (goodWeightEvent ρ (bernoulliThreshold ρ) N)) atTop (𝓝 1) := by
  let η := bernoulliThreshold ρ
  let μ := fun N ↦ bernoulliSubsetMeasure N (ρ N)
  let v : ℕ → ℝ := fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N
  have hcompl : Tendsto (fun N ↦ (μ N).real (goodWeightEvent ρ η N)ᶜ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun N ↦ 3 * η N ^ 2 + η N) atTop (𝓝 0) := by
      have ht := tendsto_bernoulliThreshold_zero hμ
      simpa using ((ht.pow 2).const_mul 3).add ht
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper
    filter_upwards [hμ.eventually_gt_atTop 0] with N hv_pos
    have hη_pos : 0 < η N := bernoulliThreshold_pos ρ N
    have hη_pow : η N ^ 4 = bernoulliTotalError ρ N + ((N : ℝ) + 1)⁻¹ :=
      bernoulliThreshold_pow_four ρ N
    let E1 : Set (Finset.Icc 1 N → Bool) :=
      {b | η N < |(∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v N - 1|}
    let E2 : Set (Finset.Icc 1 N → Bool) :=
      {b | η N < shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2}
    let E3 : Set (Finset.Icc 1 N → Bool) :=
      {b | η N < |crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2}
    let E4 : Set (Finset.Icc 1 N → Bool) :=
      {b | η N < |sameShellLindSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2}
    have hsub_compl : (goodWeightEvent ρ η N)ᶜ ⊆ E1 ∪ (E2 ∪ (E3 ∪ E4)) := by
      intro b hb
      change ¬ (|(∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v N - 1| ≤ η N ∧
        shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2 ≤ η N ∧
        |crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2 ≤ η N ∧
        |sameShellLindSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2 ≤ η N) at hb
      push Not at hb
      change η N < |(∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v N - 1| ∨
        η N < shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2 ∨
        η N < |crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2 ∨
        η N < |sameShellLindSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2
      by_cases h1 : η N <
          |(∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v N - 1|
      · exact Or.inl h1
      · by_cases h2 : η N < shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : η N < |crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (hb (not_lt.mp h1) (not_lt.mp h2) (not_lt.mp h3))))
    have h_v_le_eta4 : (v N)⁻¹ ≤ η N ^ 4 := by
      rw [hη_pow]
      dsimp only [bernoulliTotalError]
      have h3 : 0 ≤ (∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) ∂μ N) / v N ^ 2 := by
        have := integral_nonneg (μ := μ N)
          (f := fun b ↦ shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b))
          fun b ↦ shellSqDiagSum_nonneg N (centeredWeight N (ρ N : ℝ) b)
        positivity
      have h4 : 0 ≤ (∫ b, crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ N) /
          v N ^ 4 := by
        have := integral_nonneg (μ := μ N)
          (f := fun b ↦ crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2)
          fun b ↦ sq_nonneg _
        positivity
      have h5 : 0 ≤ (∫ b, sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ N) /
          v N ^ 4 := by
        have := integral_nonneg (μ := μ N)
          (f := fun b ↦ sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2)
          fun b ↦ sq_nonneg _
        positivity
      have hnn : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hE1 : (μ N).real E1 ≤ η N ^ 2 := by
      let g : (Finset.Icc 1 N → Bool) → ℝ := fun b ↦
        ((∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v N - 1) ^ 2
      have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ N) fun _ ↦ sq_nonneg _)
        (integrable_bernoulliSubsetMeasure N (ρ N) g) (η N ^ 2)
      have hsub1 : E1 ⊆ {b | η N ^ 2 ≤ g b} := fun b hb ↦ by
        change η N ^ 2 ≤ g b
        change η N < |(∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v N - 1| at hb
        dsimp only [g]
        rw [← sq_abs ((∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v N - 1)]
        exact pow_le_pow_left₀ hη_pos.le hb.le 2
      have hg_int : ∫ b, g b ∂μ N ≤ (v N)⁻¹ := by
        have h_eq : ∀ b, g b = (v N ^ 2)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) - v N) ^ 2 := fun b ↦ by
          dsimp only [g]
          have hsub : (∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) / v N - 1 =
              ((∑ n ∈ Finset.Icc 1 N, centeredWeight N (ρ N : ℝ) b n ^ 2) - v N) / v N := by
            rw [sub_div, div_self hv_pos.ne']
          rw [hsub, div_pow, div_eq_inv_mul]
        simp_rw [h_eq]
        rw [integral_const_mul, integral_sum_centeredWeight_sq_sub_sq]
        have h12 : (1 - 2 * (ρ N : ℝ)) ^ 2 ≤ 1 := by
          have hp0 := (ρ N).2.1
          have hp1 := (ρ N).2.2
          nlinarith
        calc (v N ^ 2)⁻¹ * ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * (1 - 2 * (ρ N : ℝ)) ^ 2 * N)
            = (v N ^ 2)⁻¹ * (v N * (1 - 2 * (ρ N : ℝ)) ^ 2) := by dsimp only [v]; ring
          _ ≤ (v N ^ 2)⁻¹ * (v N * 1) := by gcongr
          _ = (v N)⁻¹ := by field_simp [hv_pos.ne']
      calc (μ N).real E1
          ≤ (μ N).real {b | η N ^ 2 ≤ g b} := measureReal_mono hsub1
        _ ≤ (η N ^ 2)⁻¹ * ∫ b, g b ∂μ N := by
            rw [le_inv_mul_iff₀ (pow_pos hη_pos 2)]
            exact hmark
        _ ≤ (η N ^ 2)⁻¹ * η N ^ 4 :=
            mul_le_mul_of_nonneg_left (hg_int.trans h_v_le_eta4) (by positivity)
        _ = η N ^ 2 := by field_simp [hη_pos.ne']
    have hE2 : (μ N).real E2 ≤ η N := by
      let g : (Finset.Icc 1 N → Bool) → ℝ := fun b ↦
        shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2
      have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ N) fun b ↦
        div_nonneg (shellSqDiagSum_nonneg N _) (sq_nonneg _))
        (integrable_bernoulliSubsetMeasure N (ρ N) g) (η N)
      have hsub2 : E2 ⊆ {b | η N ≤ g b} := fun _ hb ↦ by
        change η N ≤ g _
        change η N < shellSqDiagSum N (centeredWeight N (ρ N : ℝ) _) / v N ^ 2 at hb
        exact hb.le
      have h_le_err : ∫ b, g b ∂μ N ≤ η N ^ 4 := by
        have hg_eq : ∫ b, g b ∂μ N =
            (∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) ∂μ N) / v N ^ 2 := by
          dsimp only [g]; exact integral_div _ _
        rw [hg_eq, hη_pow]
        dsimp only [bernoulliTotalError]
        have h1 : 0 ≤ (v N)⁻¹ := by positivity
        have h4 : 0 ≤ (∫ b, crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ N) /
            v N ^ 4 := by
          have := integral_nonneg (μ := μ N)
            (f := fun b ↦ crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2)
            fun b ↦ sq_nonneg _
          positivity
        have h5 : 0 ≤ (∫ b, sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ N) /
            v N ^ 4 := by
          have := integral_nonneg (μ := μ N)
            (f := fun b ↦ sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2)
            fun b ↦ sq_nonneg _
          positivity
        have hnn : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
        linarith
      by_cases hle1 : η N ≤ 1
      · calc (μ N).real E2
            ≤ (μ N).real {b | η N ≤ g b} := measureReal_mono hsub2
          _ ≤ (η N)⁻¹ * ∫ b, g b ∂μ N := by rw [le_inv_mul_iff₀ hη_pos]; exact hmark
          _ ≤ (η N)⁻¹ * η N ^ 4 := mul_le_mul_of_nonneg_left h_le_err (inv_nonneg.mpr hη_pos.le)
          _ = η N ^ 3 := by field_simp [hη_pos.ne']
          _ ≤ η N := by nlinarith [hη_pos]
      · have hle : (μ N).real E2 ≤ 1 := measureReal_le_one
        linarith
    have hE3 : (μ N).real E3 ≤ η N ^ 2 := by
      let g : (Finset.Icc 1 N → Bool) → ℝ := fun b ↦
        (crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2) ^ 2
      have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ N) fun _ ↦ sq_nonneg _)
        (integrable_bernoulliSubsetMeasure N (ρ N) g) (η N ^ 2)
      have hsub3 : E3 ⊆ {b | η N ^ 2 ≤ g b} := fun b hb ↦ by
        change η N ^ 2 ≤ g b
        change η N < |crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2 at hb
        dsimp only [g]
        have h_eq_abs : (crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2) ^ 2 =
            (|crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]
        rw [h_eq_abs]
        exact pow_le_pow_left₀ hη_pos.le hb.le 2
      have hg_int : ∫ b, g b ∂μ N ≤ η N ^ 4 := by
        have h_eq : ∀ b, g b = crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 /
            v N ^ 4 := fun b ↦ by dsimp only [g]; rw [div_pow, ← pow_mul]
        simp_rw [h_eq]
        rw [integral_div, hη_pow]
        dsimp only [bernoulliTotalError]
        have h1 : 0 ≤ (v N)⁻¹ := by positivity
        have h3 : 0 ≤ (∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) ∂μ N) / v N ^ 2 := by
          have := integral_nonneg (μ := μ N)
            (f := fun b ↦ shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b))
            fun b ↦ shellSqDiagSum_nonneg N (centeredWeight N (ρ N : ℝ) b)
          positivity
        have h5 : 0 ≤ (∫ b, sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ N) /
            v N ^ 4 := by
          have := integral_nonneg (μ := μ N)
            (f := fun b ↦ sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2)
            fun b ↦ sq_nonneg _
          positivity
        have hnn : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
        linarith
      calc (μ N).real E3
          ≤ (μ N).real {b | η N ^ 2 ≤ g b} := measureReal_mono hsub3
        _ ≤ (η N ^ 2)⁻¹ * ∫ b, g b ∂μ N := by
            rw [le_inv_mul_iff₀ (pow_pos hη_pos 2)]; exact hmark
        _ ≤ (η N ^ 2)⁻¹ * η N ^ 4 := mul_le_mul_of_nonneg_left hg_int (by positivity)
        _ = η N ^ 2 := by field_simp [hη_pos.ne']
    have hE4 : (μ N).real E4 ≤ η N ^ 2 := by
      let g : (Finset.Icc 1 N → Bool) → ℝ := fun b ↦
        (sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2) ^ 2
      have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ N) fun _ ↦ sq_nonneg _)
        (integrable_bernoulliSubsetMeasure N (ρ N) g) (η N ^ 2)
      have hsub4 : E4 ⊆ {b | η N ^ 2 ≤ g b} := fun b hb ↦ by
        change η N ^ 2 ≤ g b
        change η N < |sameShellLindSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2 at hb
        dsimp only [g]
        have h_eq_abs : (sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) / v N ^ 2) ^ 2 =
            (|sameShellLindSum N (centeredWeight N (ρ N : ℝ) b)| / v N ^ 2) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]
        rw [h_eq_abs]
        exact pow_le_pow_left₀ hη_pos.le hb.le 2
      have hg_int : ∫ b, g b ∂μ N ≤ η N ^ 4 := by
        have h_eq : ∀ b, g b = sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 /
            v N ^ 4 := fun b ↦ by dsimp only [g]; rw [div_pow, ← pow_mul]
        simp_rw [h_eq]
        rw [integral_div, hη_pow]
        dsimp only [bernoulliTotalError]
        have h1 : 0 ≤ (v N)⁻¹ := by positivity
        have h3 : 0 ≤ (∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) ∂μ N) / v N ^ 2 := by
          have := integral_nonneg (μ := μ N)
            (f := fun b ↦ shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b))
            fun b ↦ shellSqDiagSum_nonneg N (centeredWeight N (ρ N : ℝ) b)
          positivity
        have h4 : 0 ≤ (∫ b, crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ N) /
            v N ^ 4 := by
          have := integral_nonneg (μ := μ N)
            (f := fun b ↦ crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2)
            fun b ↦ sq_nonneg _
          positivity
        have hnn : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
        linarith
      calc (μ N).real E4
          ≤ (μ N).real {b | η N ^ 2 ≤ g b} := measureReal_mono hsub4
        _ ≤ (η N ^ 2)⁻¹ * ∫ b, g b ∂μ N := by
            rw [le_inv_mul_iff₀ (pow_pos hη_pos 2)]; exact hmark
        _ ≤ (η N ^ 2)⁻¹ * η N ^ 4 := mul_le_mul_of_nonneg_left hg_int (by positivity)
        _ = η N ^ 2 := by field_simp [hη_pos.ne']
    calc (μ N).real (goodWeightEvent ρ η N)ᶜ
        ≤ (μ N).real (E1 ∪ (E2 ∪ (E3 ∪ E4))) := measureReal_mono hsub_compl
      _ ≤ (μ N).real E1 + (μ N).real (E2 ∪ (E3 ∪ E4)) := measureReal_union_le _ _
      _ ≤ (μ N).real E1 + ((μ N).real E2 + ((μ N).real E3 + (μ N).real E4)) := by
          linarith [measureReal_union_le E2 (E3 ∪ E4) (μ := μ N),
            measureReal_union_le E3 E4 (μ := μ N)]
      _ ≤ 3 * η N ^ 2 + η N := by linarith
  have hmeas_eq : ∀ N, (bernoulliSubsetMeasure N (ρ N)).real
      (goodWeightEvent ρ (bernoulliThreshold ρ) N) =
      1 - (bernoulliSubsetMeasure N (ρ N)).real
        (goodWeightEvent ρ (bernoulliThreshold ρ) N)ᶜ := fun N ↦ by
    have hfin : (goodWeightEvent ρ (bernoulliThreshold ρ) N).Finite := Set.toFinite _
    rw [measureReal_compl hfin.measurableSet, probReal_univ, sub_sub_cancel]
  simp_rw [hmeas_eq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl

private lemma tendsto_prob_goodSubsetEvent_one {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop) :
    Tendsto (fun N ↦ (bernoulliSubsetMeasure N (ρ N)).real
      (goodSubsetEvent ρ (bernoulliThreshold ρ) N)) atTop (𝓝 1) := by
  let η := bernoulliThreshold ρ
  let μ := fun N ↦ bernoulliSubsetMeasure N (ρ N)
  let v : ℕ → ℝ := fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N
  let E_card : (N : ℕ) → Set (Finset.Icc 1 N → Bool) := fun N ↦
    {b | η N < |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1|}
  have hcard_compl : Tendsto (fun N ↦ (μ N).real (E_card N)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun N ↦ η N ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_bernoulliThreshold_zero hμ).pow 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper
    filter_upwards [hμ.eventually_gt_atTop 0] with N hv_pos
    have hη_pos : 0 < η N := bernoulliThreshold_pos ρ N
    have h1p_pos : 0 < 1 - (ρ N : ℝ) := by
      by_contra hle
      have h0 : 1 - (ρ N : ℝ) = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr (ρ N).2.2)
      simp only [h0, mul_zero, zero_mul, lt_irrefl] at hv_pos
    have hρN_pos : 0 < (ρ N : ℝ) * N := by
      have hle : (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N ≤ (ρ N : ℝ) * N := by
        have hpN : 0 ≤ (ρ N : ℝ) * N := mul_nonneg (ρ N).2.1 (Nat.cast_nonneg N)
        calc (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N
            = (1 - (ρ N : ℝ)) * ((ρ N : ℝ) * N) := by ring
          _ ≤ 1 * ((ρ N : ℝ) * N) := mul_le_mul_of_nonneg_right (by linarith [(ρ N).2.1]) hpN
          _ = (ρ N : ℝ) * N := one_mul _
      exact lt_of_lt_of_le hv_pos hle
    let g : (Finset.Icc 1 N → Bool) → ℝ := fun b ↦
      (((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1) ^ 2
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ N) fun _ ↦ sq_nonneg _)
      (integrable_bernoulliSubsetMeasure N (ρ N) g) (η N ^ 2)
    have hsub : E_card N ⊆ {b | η N ^ 2 ≤ g b} := fun b hb ↦ by
      change η N ^ 2 ≤ g b
      change η N < |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| at hb
      dsimp only [g]
      rw [← sq_abs (((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1)]
      exact pow_le_pow_left₀ hη_pos.le hb.le 2
    have hg_int : ∫ b, g b ∂μ N ≤ (v N)⁻¹ := by
      have h_eq : ∀ b, g b = (((ρ N : ℝ) * N) ^ 2)⁻¹ *
          (((subsetOfIndicators N b).card : ℝ) - (ρ N : ℝ) * N) ^ 2 := fun b ↦ by
        dsimp only [g]
        have hsub : ((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1 =
            (((subsetOfIndicators N b).card : ℝ) - (ρ N : ℝ) * N) / ((ρ N : ℝ) * N) := by
          rw [sub_div, div_self hρN_pos.ne']
        rw [hsub, div_pow, div_eq_inv_mul]
      simp_rw [h_eq]
      rw [integral_const_mul, integral_sub_card_subsetOfIndicators_sq]
      have h1p_le1 : 1 - (ρ N : ℝ) ≤ 1 := by linarith [(ρ N).2.1]
      calc (((ρ N : ℝ) * N) ^ 2)⁻¹ * ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N)
          = (1 - (ρ N : ℝ)) ^ 2 / v N := by
            dsimp only [v]; field_simp [hρN_pos.ne', h1p_pos.ne']
        _ ≤ 1 ^ 2 / v N := by gcongr
        _ = (v N)⁻¹ := by norm_num [one_div]
    have h_v_le_eta4 : (v N)⁻¹ ≤ η N ^ 4 := by
      rw [bernoulliThreshold_pow_four ρ N]
      dsimp only [bernoulliTotalError]
      have h3 : 0 ≤ (∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) ∂μ N) / v N ^ 2 := by
        have := integral_nonneg (μ := μ N)
          (f := fun b ↦ shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b))
          fun b ↦ shellSqDiagSum_nonneg N (centeredWeight N (ρ N : ℝ) b)
        positivity
      have h4 : 0 ≤ (∫ b, crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ N) /
          v N ^ 4 := by
        have := integral_nonneg (μ := μ N)
          (f := fun b ↦ crossCorrelationSum N (centeredWeight N (ρ N : ℝ) b) ^ 2)
          fun b ↦ sq_nonneg _
        positivity
      have h5 : 0 ≤ (∫ b, sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2 ∂μ N) /
          v N ^ 4 := by
        have := integral_nonneg (μ := μ N)
          (f := fun b ↦ sameShellLindSum N (centeredWeight N (ρ N : ℝ) b) ^ 2)
          fun b ↦ sq_nonneg _
        positivity
      have hnn : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
      linarith
    calc (μ N).real (E_card N)
        ≤ (μ N).real {b | η N ^ 2 ≤ g b} := measureReal_mono hsub
      _ ≤ (η N ^ 2)⁻¹ * ∫ b, g b ∂μ N := by
          rw [le_inv_mul_iff₀ (pow_pos hη_pos 2)]; exact hmark
      _ ≤ (η N ^ 2)⁻¹ * η N ^ 4 :=
          mul_le_mul_of_nonneg_left (hg_int.trans h_v_le_eta4) (by positivity)
      _ = η N ^ 2 := by field_simp [hη_pos.ne']
  have hcompl : Tendsto (fun N ↦ (μ N).real (goodSubsetEvent ρ η N)ᶜ) atTop (𝓝 0) := by
    have hgw := tendsto_prob_goodWeightEvent_one hμ
    have hgw_c : Tendsto (fun N ↦ (μ N).real (goodWeightEvent ρ η N)ᶜ) atTop (𝓝 0) := by
      have h_eq : ∀ N, (μ N).real (goodWeightEvent ρ η N)ᶜ =
          1 - (μ N).real (goodWeightEvent ρ η N) := fun N ↦ by
        have hfin : (goodWeightEvent ρ η N).Finite := Set.toFinite _
        rw [measureReal_compl hfin.measurableSet, probReal_univ]
      simp_rw [h_eq]
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hgw
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) (by
      simpa using hgw_c.add hcard_compl)
    have hsub : (goodSubsetEvent ρ η N)ᶜ ⊆ (goodWeightEvent ρ η N)ᶜ ∪ E_card N := by
      intro b hb
      change ¬ (b ∈ goodWeightEvent ρ η N ∧
        |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| ≤ η N) at hb
      push Not at hb
      by_cases hgw_b : b ∈ goodWeightEvent ρ η N
      · exact Or.inr (hb hgw_b)
      · exact Or.inl hgw_b
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hmeas_eq : ∀ N, (bernoulliSubsetMeasure N (ρ N)).real
      (goodSubsetEvent ρ (bernoulliThreshold ρ) N) =
      1 - (bernoulliSubsetMeasure N (ρ N)).real
        (goodSubsetEvent ρ (bernoulliThreshold ρ) N)ᶜ := fun N ↦ by
    have hfin : (goodSubsetEvent ρ (bernoulliThreshold ρ) N).Finite := Set.toFinite _
    rw [measureReal_compl hfin.measurableSet, probReal_univ, sub_sub_cancel]
  simp_rw [hmeas_eq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl

private lemma tendstoInDistribution_weighted_of_eventually_mem_goodWeightEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop)
    {b : (N : ℕ) → Finset.Icc 1 N → Bool}
    (hb : ∀ᶠ N in atTop, b N ∈ goodWeightEvent ρ (bernoulliThreshold ρ) N) :
    TendstoInDistribution
      (fun N ω ↦ (((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N).sqrt)⁻¹ •
        ∑ n ∈ Finset.Icc 1 N, (centeredWeight N (ρ N : ℝ) (b N) n : ℂ) * f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let w : ℕ → ℕ → ℝ := fun N n ↦ centeredWeight N (ρ N : ℝ) (b N) n
  let V : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2
  let v : ℕ → ℝ := fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N
  have hη := tendsto_bernoulliThreshold_zero hμ
  have hV_div_v : Tendsto (fun N ↦ V N / v N) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hb.and (hη.eventually (Metric.ball_mem_nhds 0 hε)))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hbN, hηN⟩ := hN₀ N hN
    have h1 : |V N / v N - 1| ≤ bernoulliThreshold ρ N := hbN.1
    rw [Real.dist_eq, sub_zero, abs_of_pos (bernoulliThreshold_pos ρ N)] at hηN
    rw [Real.dist_eq]
    exact h1.trans_lt hηN
  have hV_pos : ∀ᶠ N in atTop, 0 < V N := by
    filter_upwards [hμ.eventually_gt_atTop 0, hV_div_v.eventually (eventually_gt_nhds (by norm_num :
      (1 / 2 : ℝ) < 1))] with N hv hVv
    have : 0 < (V N / v N) * v N := mul_pos (by linarith) hv
    rwa [div_mul_cancel₀ _ hv.ne'] at this
  have hV_atTop : Tendsto V atTop atTop := by
    have h_mul : Tendsto (fun N ↦ (V N / v N) * v N) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (by norm_num) hV_div_v hμ
    refine h_mul.congr' ?_
    filter_upwards [hμ.eventually_gt_atTop 0] with N hv
    exact div_mul_cancel₀ _ hv.ne'
  have h_w1 : Tendsto (fun N ↦ (w N 1) ^ 2 / V N) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_ (tendsto_inv_atTop_zero.comp hV_atTop)
    filter_upwards [hV_pos] with N hVN
    have h1 : |w N 1| ≤ 1 := abs_centeredWeight_le_one (ρ N).2.1 (ρ N).2.2 (b N) 1
    have h1_sq : (w N 1) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (w N 1)]
    calc (w N 1) ^ 2 / V N ≤ 1 / V N := div_le_div_of_nonneg_right h1_sq hVN.le
      _ = (V N)⁻¹ := one_div _
  have hV_div_v_sq : Tendsto (fun N ↦ (V N / v N) ^ 2) atTop (𝓝 1) := by
    simpa using hV_div_v.pow 2
  have h_diag : Tendsto (fun N ↦ shellSqDiagSum N (w N) / V N ^ 2) atTop (𝓝 0) := by
    have h_num : Tendsto (fun N ↦ shellSqDiagSum N (w N) / v N ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun N ↦ div_nonneg (shellSqDiagSum_nonneg N _)
        (sq_nonneg _)) ?_ hη
      filter_upwards [hb] with N hbN
      exact hbN.2.1
    have h_quot : Tendsto (fun N ↦ (shellSqDiagSum N (w N) / v N ^ 2) / (V N / v N) ^ 2)
        atTop (𝓝 (0 / 1)) := h_num.div hV_div_v_sq one_ne_zero
    rw [zero_div] at h_quot
    refine h_quot.congr' ?_
    filter_upwards [hμ.eventually_gt_atTop 0] with N hv
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hv.ne')]
  have h_cross : Tendsto (fun N ↦ crossCorrelationSum N (w N) / V N ^ 2) atTop (𝓝 0) := by
    have h_num : Tendsto (fun N ↦ crossCorrelationSum N (w N) / v N ^ 2) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp_rw [Real.norm_eq_abs]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hη
      filter_upwards [hb] with N hbN
      rw [abs_div, abs_of_nonneg (sq_nonneg (v N))]
      exact hbN.2.2.1
    have h_quot : Tendsto (fun N ↦ (crossCorrelationSum N (w N) / v N ^ 2) / (V N / v N) ^ 2)
        atTop (𝓝 (0 / 1)) := h_num.div hV_div_v_sq one_ne_zero
    rw [zero_div] at h_quot
    refine h_quot.congr' ?_
    filter_upwards [hμ.eventually_gt_atTop 0] with N hv
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hv.ne')]
  have h_lind : Tendsto (fun N ↦ sameShellLindSum N (w N) / V N ^ 2) atTop (𝓝 0) := by
    have h_num : Tendsto (fun N ↦ sameShellLindSum N (w N) / v N ^ 2) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp_rw [Real.norm_eq_abs]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hη
      filter_upwards [hb] with N hbN
      rw [abs_div, abs_of_nonneg (sq_nonneg (v N))]
      exact hbN.2.2.2
    have h_quot : Tendsto (fun N ↦ (sameShellLindSum N (w N) / v N ^ 2) / (V N / v N) ^ 2)
        atTop (𝓝 (0 / 1)) := h_num.div hV_div_v_sq one_ne_zero
    rw [zero_div] at h_quot
    refine h_quot.congr' ?_
    filter_upwards [hμ.eventually_gt_atTop 0] with N hv
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hv.ne')]
  have h_clt := tendstoInDistribution_of_weighted_conditions hf w hV_pos h_w1 h_diag h_cross h_lind
  let s : ℕ → Ω → ℝ := fun N _ ↦ √(V N / v N)
  have hs_lim : Tendsto (fun N ↦ √(V N / v N)) atTop (𝓝 1) := by
    simpa using hV_div_v.sqrt
  have h_slutsky := h_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℂ × ℝ ↦ p.2 • p.1) (continuous_snd.smul continuous_fst)
    (fun _ ↦ aemeasurable_const) (c := (1 : ℝ)) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds 1 hε)] with N hN
      have h_empty : {ω : Ω | ε ≤ dist (s N ω) (1 : ℝ)} = ∅ := by
        ext ω
        simp only [s, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hN
      rw [h_empty, measureReal_empty]
  have h_id_lim : (fun ω' : ℂ ↦ (1 : ℝ) • (id : ℂ → ℂ) ω') = id := by
    ext z; simp
  rw [h_id_lim] at h_slutsky
  have h_eq_ev : ∀ᶠ N in atTop,
      (fun ω ↦ s N ω • (((V N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * f n ω)) =
        fun ω ↦ ((v N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * f n ω := by
    filter_upwards [hV_pos, hμ.eventually_gt_atTop 0] with N hVN hvN
    ext ω
    dsimp only [s]
    rw [smul_smul, Real.sqrt_div hVN.le]
    have hsV : √(V N) ≠ 0 := (Real.sqrt_pos.mpr hVN).ne'
    have hsv : √(v N) ≠ 0 := (Real.sqrt_pos.mpr hvN).ne'
    congr 1
    field_simp [hsV, hsv]
  refine ⟨fun N ↦ hf.aemeasurable_weighted_sum (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) _ _,
    h_slutsky.aemeasurable_limit, ?_⟩
  refine h_slutsky.tendsto.congr' ?_
  filter_upwards [h_eq_ev] with N hN
  exact ProbabilityMeasure.toMeasure_injective (by simp only [ProbabilityMeasure.coe_mk]; rw [hN])

private lemma eventually_nonempty_of_tendsto_measureReal_one {α : ℕ → Type*}
    [∀ N, MeasurableSpace (α N)] {μ : (N : ℕ) → Measure (α N)}
    {G : (N : ℕ) → Set (α N)}
    (hG : Tendsto (fun N ↦ (μ N).real (G N)) atTop (𝓝 1)) :
    ∀ᶠ N in atTop, (G N).Nonempty := by
  filter_upwards [hG.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
  by_contra hempty
  change 0 < (μ N).real (G N) at hN
  rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hN
  exact lt_irrefl 0 hN

private lemma eventually_subset_of_tendsto_measureReal_one {α : ℕ → Type*}
    [∀ N, MeasurableSpace (α N)] {μ : (N : ℕ) → Measure (α N)}
    {G T : (N : ℕ) → Set (α N)} (x₀ : ∀ N, α N)
    (hG : Tendsto (fun N ↦ (μ N).real (G N)) atTop (𝓝 1))
    (h_seq : ∀ b : ∀ N, α N, (∀ᶠ N in atTop, b N ∈ G N) → (∀ᶠ N in atTop, b N ∈ T N)) :
    ∀ᶠ N in atTop, G N ⊆ T N := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ N in atTop, ∃ b ∈ G N, b ∉ T N := by
    rw [Filter.frequently_atTop]
    intro M
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    obtain ⟨N, hNM, hNsub⟩ := hnot M
    rw [Set.not_subset] at hNsub
    exact ⟨N, hNM, hNsub⟩
  obtain ⟨φ, hφ_mono, hφ_bad⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_nonempty_of_tendsto_measureReal_one hG)
  let b_seq : ∀ N, α N := fun N ↦
    if h : ∃ k, φ k = N then
      h.choose_spec ▸ (hφ_bad h.choose).choose
    else if hN : N₀ ≤ N then (hN₀ N hN).choose else x₀ N
  have hb_good : ∀ᶠ N in atTop, b_seq N ∈ G N := by
    rw [eventually_atTop]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    dsimp only [b_seq]
    split_ifs with hex
    · have hspec := (hφ_bad hex.choose).choose_spec.1
      have hcast : ∀ {m : ℕ} (hm : m = N) (x : α m), x ∈ G m → (hm ▸ x) ∈ G N := by
        intro m hm x hx; subst hm; exact hx
      exact hcast hex.choose_spec (hφ_bad hex.choose).choose hspec
    · exact (hN₀ N hN).choose_spec
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (h_seq b_seq hb_good)
  obtain ⟨k, hk⟩ := (hφ_mono.tendsto_atTop.eventually_ge_atTop M₁).exists
  have h_in_T : b_seq (φ k) ∈ T (φ k) := hM₁ (φ k) hk
  have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
  have hb_not : b_seq (φ k) ∉ T (φ k) := by
    have hbad := (hφ_bad hex.choose).choose_spec.2
    have h_b_eq : b_seq (φ k) = hex.choose_spec ▸ (hφ_bad hex.choose).choose := by
      dsimp only [b_seq]
      exact dite_eq_left hex
    rw [h_b_eq]
    have hsub : ∀ {m : ℕ} (hm : m = φ k) (x : α m), x ∉ T m → (hm ▸ x) ∉ T (φ k) := by
      intro m hm x hx; subst hm; exact hx
    exact hsub hex.choose_spec (hφ_bad hex.choose).choose hbad
  exact hb_not h_in_T

/-- **Weighted CLT for most Bernoulli realizations** (`main.tex:252`): whenever
$\rho_N (1 - \rho_N) N \to \infty$, for every weak neighborhood `U` of $\mathcal{CN}(0, 1)$, the
conditional distribution of $(\rho_N(1-\rho_N)N)^{-1/2} \sum_{n=1}^N w_b(n) f(n)$ given $b$
lies in `U` with probability tending to `1` under `bernoulliSubsetMeasure N (ρ N)`. -/
theorem theorem_two_weighted_most_sets
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop)
    {U : Set (ProbabilityMeasure ℂ)}
    (hU : U ∈ 𝓝 stdComplexGaussianMeasure.toProbabilityMeasure) :
    Tendsto (fun N ↦ (bernoulliSubsetMeasure N (ρ N)).real
      {b : Finset.Icc 1 N → Bool |
        (P.map (fun ω ↦ (((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N).sqrt)⁻¹ •
            ∑ n ∈ Finset.Icc 1 N,
              (centeredWeight N (ρ N : ℝ) b n : ℂ) * f n ω)).toProbabilityMeasure ∈ U})
      atTop (𝓝 1) := by
  classical
  let η := bernoulliThreshold ρ
  let G := fun N ↦ goodWeightEvent ρ η N
  let T : (N : ℕ) → Set (Finset.Icc 1 N → Bool) := fun N ↦
    {b | (P.map (fun ω ↦ (((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N).sqrt)⁻¹ •
        ∑ n ∈ Finset.Icc 1 N,
          (centeredWeight N (ρ N : ℝ) b n : ℂ) * f n ω)).toProbabilityMeasure ∈ U}
  have hG_prob := tendsto_prob_goodWeightEvent_one hμ
  have hG_sub : ∀ᶠ N in atTop, G N ⊆ T N := by
    refine eventually_subset_of_tendsto_measureReal_one (fun _ _ ↦ false) hG_prob
      fun b_seq hb_good ↦ ?_
    have h_conv := tendstoInDistribution_weighted_of_eventually_mem_goodWeightEvent hf hμ hb_good
    have hU' : U ∈ 𝓝 (stdComplexGaussianMeasure.map id).toProbabilityMeasure := by
      simpa only [Measure.map_id] using hU
    filter_upwards [h_conv.tendsto.eventually hU'] with N hN
    exact hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hG_prob tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hG_sub] with N hN
  exact measureReal_mono hN

/-! ### 3. Theorem 2: Almost-All Subsets and Deterministic Existence -/

private lemma tendstoInDistribution_rhoN_of_eventually_mem_goodSubsetEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    (hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
    {b : (N : ℕ) → Finset.Icc 1 N → Bool}
    (hb : ∀ᶠ N in atTop, b N ∈ goodSubsetEvent ρ (bernoulliThreshold ρ) N) :
    TendstoInDistribution
      (fun N ω ↦ (((1 - (ρ N : ℝ)) * (ρ N : ℝ) * N).sqrt)⁻¹ •
        ∑ n ∈ subsetOfIndicators N (b N), f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  have hμ := tendsto_mul_one_sub_mul_nat_atTop hρ_lt hρN hρ_gap
  have hW_conv := tendstoInDistribution_weighted_of_eventually_mem_goodWeightEvent hf hμ
    (by filter_upwards [hb] with N hN; exact hN.1)
  let v : ℕ → ℝ := fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N
  let R : ℕ → Ω → ℂ := fun N ω ↦
    ((ρ N : ℝ) / √(v N)) • ∑ n ∈ Finset.Icc 1 N, f n ω
  have hR_aem : ∀ N, AEMeasurable (R N) P := fun N ↦
    hf.aemeasurable_smul_sum (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) _
  have hR_L1 : Tendsto (fun N ↦ ∫ ω, ‖R N ω‖ ∂P) atTop (𝓝 0) := by
    obtain ⟨_, C, _, hC_le, hharper⟩ := steinhausIntervalMoment_bounds_from_three
    have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h_ratio_zero : Tendsto (fun N : ℕ ↦
        (1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      hρ_gap.tendsto_div_nhds_zero
    have h_sqrt_zero : Tendsto (fun N : ℕ ↦
        C * √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using h_ratio_zero.sqrt.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ?_ h_sqrt_zero
    filter_upwards [hρ_lt, hρN.eventually_gt_atTop 0, hlog_top.eventually_ge_atTop 1,
      eventually_ge_atTop 3] with N hlt hρN_pos hll hN3
    have h1p_pos : 0 < 1 - (ρ N : ℝ) := sub_pos.mpr hlt
    have hN_pos : (0 : ℝ) < N := by positivity
    have hρ_pos : 0 < (ρ N : ℝ) := by
      by_contra hle
      have h0 : (ρ N : ℝ) = 0 := le_antisymm (not_lt.mp hle) (ρ N).2.1
      simp [h0] at hρN_pos
    have hv_pos : 0 < v N := mul_pos (mul_pos hρ_pos h1p_pos) hN_pos
    have hid := hf.identDistrib_sum (A := Finset.Icc 1 N)
      (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) (fun _ ↦ (1 : ℂ))
    have h_norm_id : IdentDistrib (fun ω ↦ ‖∑ n ∈ Finset.Icc 1 N, f n ω‖)
        (fun z : ℕ → Circle ↦ ‖∑ n ∈ Finset.Icc 1 N, (steinhausChar n z : ℂ)‖)
        P (TauCeti.haarProb (ℕ → Circle)) := by
      simpa only [Function.comp_def, one_mul] using hid.comp continuous_norm.measurable
    have h_mom_eq : ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, f n ω‖ ∂P =
        steinhausIntervalMoment (N : ℝ) := by
      rw [h_norm_id.integral_eq, steinhausIntervalMoment_def, Nat.floor_natCast,
        steinhausFirstMoment_def]
    have h_norm_eq : ∀ ω, ‖R N ω‖ =
        ((ρ N : ℝ) / √(v N)) * ‖∑ n ∈ Finset.Icc 1 N, f n ω‖ := fun ω ↦ by
      dsimp only [R]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ρ N).2.1 (Real.sqrt_nonneg _))]
    simp_rw [h_norm_eq]
    rw [integral_const_mul, h_mom_eq]
    have hharper_N := (hharper (N : ℝ) (by exact_mod_cast hN3)).2
    have h_coef_nn : 0 ≤ (ρ N : ℝ) / √(v N) := by positivity
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have h_alg : ((ρ N : ℝ) / √(v N)) * (C * √(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ)) ≤
        C * √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
      have h_sqrt_div : ((ρ N : ℝ) / √(v N)) * √(N : ℝ) = √((ρ N : ℝ) / (1 - (ρ N : ℝ))) := by
        have hv_eq : v N = ((ρ N : ℝ) * (1 - (ρ N : ℝ))) * (N : ℝ) := rfl
        rw [hv_eq, Real.sqrt_mul (mul_nonneg hρ_pos.le h1p_pos.le),
          Real.sqrt_mul hρ_pos.le, Real.sqrt_div hρ_pos.le]
        have hsρ : √(ρ N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
        have hs1p : √(1 - (ρ N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
        have hsN : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        calc ((ρ N : ℝ) / (√(ρ N : ℝ) * √(1 - (ρ N : ℝ)) * √(N : ℝ))) * √(N : ℝ)
            = (√(ρ N : ℝ) * √(ρ N : ℝ)) / (√(ρ N : ℝ) * √(1 - (ρ N : ℝ))) := by
              rw [Real.mul_self_sqrt hρ_pos.le]; field_simp [hsN]
          _ = √(ρ N : ℝ) / √(1 - (ρ N : ℝ)) := by field_simp [hsρ, hs1p]
      have h_rpow_sqrt : (Real.log (Real.log N)) ^ (1 / 4 : ℝ) =
          √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hll_pos.le]
        congr 1; norm_num
      have h_le_inv : √((ρ N : ℝ) / (1 - (ρ N : ℝ))) ≤ √((1 - (ρ N : ℝ))⁻¹) := by
        refine Real.sqrt_le_sqrt ?_
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr h1p_pos.le) (ρ N).2.2
      calc ((ρ N : ℝ) / √(v N)) * (C * √(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ))
          = C * (((ρ N : ℝ) / √(v N)) * √(N : ℝ)) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ) := by
            ring
        _ = C * √((ρ N : ℝ) / (1 - (ρ N : ℝ))) / √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
            rw [h_sqrt_div, h_rpow_sqrt]
        _ ≤ C * √((1 - (ρ N : ℝ))⁻¹) / √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
            have hC_nn : 0 ≤ C := by linarith [(hharper (N : ℝ) (by exact_mod_cast hN3)).1]
            gcongr
        _ = C * √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
            rw [Real.sqrt_div (inv_nonneg.mpr h1p_pos.le)]; ring
    exact (mul_le_mul_of_nonneg_left hharper_N h_coef_nn).trans h_alg
  have hR_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ ‖R N ω‖}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
      (by simpa using hR_L1.div_const ε)
    have hid := hf.identDistrib_sum (A := Finset.Icc 1 N)
      (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) (fun _ ↦ (1 : ℂ))
    have h_int_char : Integrable
        (fun z : ℕ → Circle ↦ ‖∑ n ∈ Finset.Icc 1 N, (steinhausChar n z : ℂ)‖)
        (TauCeti.haarProb (ℕ → Circle)) :=
      (Continuous.integrable_of_hasCompactSupport
        ((continuous_finsetSum _ fun n _ ↦
          continuous_subtype_val.comp (map_continuous (steinhausChar n))).norm)
        (HasCompactSupport.of_compactSpace _))
    have h_norm_id : IdentDistrib (fun ω ↦ ‖∑ n ∈ Finset.Icc 1 N, f n ω‖)
        (fun z : ℕ → Circle ↦ ‖∑ n ∈ Finset.Icc 1 N, (steinhausChar n z : ℂ)‖)
        P (TauCeti.haarProb (ℕ → Circle)) := by
      simpa only [Function.comp_def, one_mul] using hid.comp continuous_norm.measurable
    have h_int_sum : Integrable (fun ω ↦ ‖∑ n ∈ Finset.Icc 1 N, f n ω‖) P :=
      h_norm_id.integrable_iff.mpr h_int_char
    have h_int_R : Integrable (fun ω ↦ ‖R N ω‖) P := by
      have h_eq : (fun ω ↦ ‖R N ω‖) = fun ω ↦
          ((ρ N : ℝ) / √(v N)) * ‖∑ n ∈ Finset.Icc 1 N, f n ω‖ := by
        ext ω
        dsimp only [R]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ρ N).2.1 (Real.sqrt_nonneg _))]
      rw [h_eq]
      exact h_int_sum.const_mul _
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _) h_int_R ε
    rw [← le_div_iff₀' hε] at hmark
    exact hmark
  have h_add := hW_conv.add_of_tendstoInMeasure_zero hR_aem hR_prob
  have h_eq_sum : (fun N ω ↦ (((v N).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 N,
      (centeredWeight N (ρ N : ℝ) (b N) n : ℂ) * f n ω) + R N ω) =
      fun N ω ↦ (((1 - (ρ N : ℝ)) * (ρ N : ℝ) * N).sqrt)⁻¹ •
        ∑ n ∈ subsetOfIndicators N (b N), f n ω := by
    ext N ω
    have hv_eq : v N = (1 - (ρ N : ℝ)) * (ρ N : ℝ) * N := by dsimp only [v]; ring
    have h_sum_eq : (∑ n ∈ Finset.Icc 1 N, (centeredWeight N (ρ N : ℝ) (b N) n : ℂ) * f n ω) +
        (ρ N : ℝ) • ∑ n ∈ Finset.Icc 1 N, f n ω =
        ∑ n ∈ subsetOfIndicators N (b N), f n ω := by
      rw [Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          (centeredWeight N (ρ N : ℝ) (b N) n : ℂ) * f n ω + ((ρ N : ℝ) : ℂ) * f n ω =
            if n ∈ subsetOfIndicators N (b N) then f n ω else 0 := fun n hn ↦ by
        rw [centeredWeight_apply_of_mem (ρ N : ℝ) (b N) hn]
        by_cases hn_mem : n ∈ subsetOfIndicators N (b N)
        · simp only [hn_mem, ↓reduceIte]
          push_cast
          ring
        · simp only [hn_mem, ↓reduceIte]
          push_cast
          ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (subsetOfIndicators_subset N (b N))]
    dsimp only [R]
    rw [hv_eq]
    have h_split : (((1 - (ρ N : ℝ)) * (ρ N : ℝ) * N).sqrt)⁻¹ •
          ∑ n ∈ Finset.Icc 1 N, (centeredWeight N (ρ N : ℝ) (b N) n : ℂ) * f n ω +
        ((ρ N : ℝ) / ((1 - (ρ N : ℝ)) * (ρ N : ℝ) * N).sqrt) •
          ∑ n ∈ Finset.Icc 1 N, f n ω =
        (((1 - (ρ N : ℝ)) * (ρ N : ℝ) * N).sqrt)⁻¹ •
          ((∑ n ∈ Finset.Icc 1 N, (centeredWeight N (ρ N : ℝ) (b N) n : ℂ) * f n ω) +
            (ρ N : ℝ) • ∑ n ∈ Finset.Icc 1 N, f n ω) := by
      rw [smul_add, smul_smul, div_eq_mul_inv, mul_comm (ρ N : ℝ) _]
    exact h_split.trans (congrArg _ h_sum_eq)
  exact h_eq_sum ▸ h_add

private lemma tendstoInDistribution_card_of_eventually_mem_goodSubsetEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    (hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
    {b : (N : ℕ) → Finset.Icc 1 N → Bool}
    (hb : ∀ᶠ N in atTop, b N ∈ goodSubsetEvent ρ (bernoulliThreshold ρ) N) :
    Tendsto (fun N ↦ ((subsetOfIndicators N (b N)).card : ℝ) / ((ρ N : ℝ) * N)) atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun N ω ↦ (((1 - (ρ N : ℝ)) * ((subsetOfIndicators N (b N)).card : ℝ)).sqrt)⁻¹ •
          ∑ n ∈ subsetOfIndicators N (b N), f n ω)
        atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  have hμ := tendsto_mul_one_sub_mul_nat_atTop hρ_lt hρN hρ_gap
  have hη := tendsto_bernoulliThreshold_zero hμ
  have h_card_ratio : Tendsto
      (fun N ↦ ((subsetOfIndicators N (b N)).card : ℝ) / ((ρ N : ℝ) * N)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hb.and (hη.eventually (Metric.ball_mem_nhds 0 hε)))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hbN, hηN⟩ := hN₀ N hN
    have h1 : |((subsetOfIndicators N (b N)).card : ℝ) / ((ρ N : ℝ) * N) - 1| ≤
        bernoulliThreshold ρ N := hbN.2
    rw [Real.dist_eq, sub_zero, abs_of_pos (bernoulliThreshold_pos ρ N)] at hηN
    rw [Real.dist_eq]
    exact h1.trans_lt hηN
  refine ⟨h_card_ratio, ?_⟩
  have h_rhoN_clt :=
    tendstoInDistribution_rhoN_of_eventually_mem_goodSubsetEvent hf hρ_lt hρN hρ_gap hb
  let s : ℕ → Ω → ℝ := fun N _ ↦ √(((ρ N : ℝ) * N) / ((subsetOfIndicators N (b N)).card : ℝ))
  have hs_lim : Tendsto (fun N ↦ √(((ρ N : ℝ) * N) / ((subsetOfIndicators N (b N)).card : ℝ)))
      atTop (𝓝 1) := by
    have hinv := h_card_ratio.inv₀ one_ne_zero
    simp only [inv_one, inv_div] at hinv
    simpa using hinv.sqrt
  have h_slutsky := h_rhoN_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℂ × ℝ ↦ p.2 • p.1) (continuous_snd.smul continuous_fst)
    (fun _ ↦ aemeasurable_const) (c := (1 : ℝ)) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds 1 hε)] with N hN
      have h_empty : {ω : Ω | ε ≤ dist (s N ω) (1 : ℝ)} = ∅ := by
        ext ω
        simp only [s, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hN
      rw [h_empty, measureReal_empty]
  have h_id_lim : (fun ω' : ℂ ↦ (1 : ℝ) • (id : ℂ → ℂ) ω') = id := by
    ext z; simp
  rw [h_id_lim] at h_slutsky
  have h_eq_ev : ∀ᶠ N in atTop,
      (fun ω ↦ s N ω • ((((1 - (ρ N : ℝ)) * (ρ N : ℝ) * N).sqrt)⁻¹ •
        ∑ n ∈ subsetOfIndicators N (b N), f n ω)) =
        fun ω ↦ (((1 - (ρ N : ℝ)) * ((subsetOfIndicators N (b N)).card : ℝ)).sqrt)⁻¹ •
          ∑ n ∈ subsetOfIndicators N (b N), f n ω := by
    filter_upwards [hρ_lt, hρN.eventually_gt_atTop 0,
      h_card_ratio.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
        N hlt hρN_pos hratio
    have h1p_pos : 0 < 1 - (ρ N : ℝ) := sub_pos.mpr hlt
    have hcard_pos : 0 < ((subsetOfIndicators N (b N)).card : ℝ) := by
      have : 0 < (((subsetOfIndicators N (b N)).card : ℝ) / ((ρ N : ℝ) * N)) *
          ((ρ N : ℝ) * N) := mul_pos (by linarith) hρN_pos
      simpa [div_mul_cancel₀ _ hρN_pos.ne'] using this
    ext ω
    dsimp only [s]
    rw [smul_smul, Real.sqrt_div (by positivity), mul_assoc ((1 - (ρ N : ℝ))),
      Real.sqrt_mul h1p_pos.le, Real.sqrt_mul h1p_pos.le]
    have hs1p : √(1 - (ρ N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
    have hsρN : √((ρ N : ℝ) * N) ≠ 0 := (Real.sqrt_pos.mpr hρN_pos).ne'
    have hsc : √((subsetOfIndicators N (b N)).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
    congr 1
    field_simp [hs1p, hsρN, hsc]
  refine ⟨fun N ↦ hf.aemeasurable_smul_sum
    (fun _ hn ↦ (Finset.mem_Icc.mp (subsetOfIndicators_subset N (b N) hn)).1) _,
    h_slutsky.aemeasurable_limit, ?_⟩
  refine h_slutsky.tendsto.congr' ?_
  filter_upwards [h_eq_ev] with N hN
  exact ProbabilityMeasure.toMeasure_injective (by simp only [ProbabilityMeasure.coe_mk]; rw [hN])

/-- **Theorem 2 (`\label{thm M2}`, most sets)**: let `f` be a Steinhaus random multiplicative
function (`IsSteinhausRMF f P`) and let `ρ : ℕ → I` satisfy `ρ N < 1` eventually,
`ρ N * N → ∞`, and `(1 - ρ N)⁻¹ = o((log (log N))^(1/2))`. Then for every neighborhood `U` of
$\mathcal{CN}(0, 1)$ in `ProbabilityMeasure ℂ` and every `δ > 0`, the Bernoulli(`ρ N`) probability
that `A_b = subsetOfIndicators N b` has asymptotic density `|A_b| / (ρ N * N) ∈ (1 - δ, 1 + δ)`
and normalized sum law in `U` tends to `1` as `N → ∞`. -/
theorem theorem_two_most_sets
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    (hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
    {U : Set (ProbabilityMeasure ℂ)}
    (hU : U ∈ 𝓝 stdComplexGaussianMeasure.toProbabilityMeasure)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (bernoulliSubsetMeasure N (ρ N)).real
      {b : Finset.Icc 1 N → Bool |
        (P.map (fun ω ↦ (((1 - (ρ N : ℝ)) * ((subsetOfIndicators N b).card : ℝ)).sqrt)⁻¹ •
            ∑ n ∈ subsetOfIndicators N b, f n ω)).toProbabilityMeasure ∈ U ∧
        |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| < δ})
      atTop (𝓝 1) := by
  classical
  have hμ := tendsto_mul_one_sub_mul_nat_atTop hρ_lt hρN hρ_gap
  let η := bernoulliThreshold ρ
  let G := fun N ↦ goodSubsetEvent ρ η N
  let T : (N : ℕ) → Set (Finset.Icc 1 N → Bool) := fun N ↦
    {b | (P.map (fun ω ↦ (((1 - (ρ N : ℝ)) * ((subsetOfIndicators N b).card : ℝ)).sqrt)⁻¹ •
        ∑ n ∈ subsetOfIndicators N b, f n ω)).toProbabilityMeasure ∈ U ∧
      |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| < δ}
  have hG_prob := tendsto_prob_goodSubsetEvent_one hμ
  have hG_sub : ∀ᶠ N in atTop, G N ⊆ T N := by
    refine eventually_subset_of_tendsto_measureReal_one (fun _ _ ↦ false) hG_prob
      fun b_seq hb_good ↦ ?_
    obtain ⟨hcard, hconv⟩ := tendstoInDistribution_card_of_eventually_mem_goodSubsetEvent
      hf hρ_lt hρN hρ_gap hb_good
    have hU' : U ∈ 𝓝 (stdComplexGaussianMeasure.map id).toProbabilityMeasure := by
      simpa only [Measure.map_id] using hU
    filter_upwards [hconv.tendsto.eventually hU',
      hcard.eventually (Metric.ball_mem_nhds 1 hδ)] with N hNU hNcard
    exact ⟨hNU, by simpa [Real.dist_eq] using hNcard⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hG_prob tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hG_sub] with N hN
  exact measureReal_mono hN

/-- **Theorem 2 (canonical polytorus model, most sets)**. -/
theorem theorem_two_steinhausChar_most_sets {ρ : ℕ → I}
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    (hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
    {U : Set (ProbabilityMeasure ℂ)}
    (hU : U ∈ 𝓝 stdComplexGaussianMeasure.toProbabilityMeasure)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (bernoulliSubsetMeasure N (ρ N)).real
      {b : Finset.Icc 1 N → Bool |
        ((TauCeti.haarProb (ℕ → Circle)).map
            (fun z ↦ (((1 - (ρ N : ℝ)) * ((subsetOfIndicators N b).card : ℝ)).sqrt)⁻¹ •
              ∑ n ∈ subsetOfIndicators N b, (steinhausChar n z : ℂ))).toProbabilityMeasure ∈ U ∧
        |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| < δ})
      atTop (𝓝 1) :=
  theorem_two_most_sets isSteinhausRMF_steinhausChar hρ_lt hρN hρ_gap hU hδ

/-- **Theorem 2 (`\label{thm M2}`, deterministic existence)**: under `ρ N < 1` eventually,
`ρ N * N → ∞`, and `(1 - ρ N)⁻¹ = o((log (log N))^(1/2))`, there exists a sequence of subsets
$A_N \subseteq \{1, \dots, N\}$ with $|A_N| / (\rho_N N) \to 1$ such that
$$((1 - \rho_N)|A_N|)^{-1/2} \sum_{n \in A_N} f(n) \xrightarrow{d} \mathcal{CN}(0, 1).$$ -/
theorem theorem_two_exists
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    (hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) :
    ∃ A : ℕ → Finset ℕ,
      (∀ N, A N ⊆ Finset.Icc 1 N) ∧
      Tendsto (fun N ↦ ((A N).card : ℝ) / ((ρ N : ℝ) * N)) atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun N ω ↦ (((1 - (ρ N : ℝ)) * ((A N).card : ℝ)).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
        atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  have hμ := tendsto_mul_one_sub_mul_nat_atTop hρ_lt hρN hρ_gap
  have hG_prob := tendsto_prob_goodSubsetEvent_one hμ
  have hG_ne := eventually_nonempty_of_tendsto_measureReal_one hG_prob
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hG_ne
  let b : (N : ℕ) → Finset.Icc 1 N → Bool := fun N ↦
    if hN : N₀ ≤ N then (hN₀ N hN).choose else fun _ ↦ false
  have hb_good : ∀ᶠ N in atTop, b N ∈ goodSubsetEvent ρ (bernoulliThreshold ρ) N := by
    rw [eventually_atTop]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    dsimp only [b]
    rw [dite_eq_left hN]
    exact (hN₀ N hN).choose_spec
  obtain ⟨hcard, hconv⟩ := tendstoInDistribution_card_of_eventually_mem_goodSubsetEvent
    hf hρ_lt hρN hρ_gap hb_good
  refine ⟨fun N ↦ subsetOfIndicators N (b N), fun N ↦ subsetOfIndicators_subset N (b N),
    hcard, hconv⟩

/-- **Theorem 2 (canonical polytorus model, deterministic existence)**. -/
theorem theorem_two_steinhausChar_exists {ρ : ℕ → I}
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    (hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) :
    ∃ A : ℕ → Finset ℕ,
      (∀ N, A N ⊆ Finset.Icc 1 N) ∧
      Tendsto (fun N ↦ ((A N).card : ℝ) / ((ρ N : ℝ) * N)) atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun N (z : ℕ → Circle) ↦ (((1 - (ρ N : ℝ)) * ((A N).card : ℝ)).sqrt)⁻¹ •
          ∑ n ∈ A N, (steinhausChar n z : ℂ))
        atTop (id : ℂ → ℂ) (fun _ ↦ TauCeti.haarProb (ℕ → Circle)) stdComplexGaussianMeasure :=
  theorem_two_exists isSteinhausRMF_steinhausChar hρ_lt hρN hρ_gap

/-! ### 4. Heuristic Joint Convergence in Distribution (`main.tex:209-210`) -/

/-- **Heuristic joint CLT (`main.tex:209-210`)**: on the product probability space
`(bernoulliSubsetMeasure N (ρ N)).prod P` of an independent Bernoulli($\rho_N$) random subset
$\mathcal{A}_b$ and a Steinhaus random multiplicative function $f$,
$$\frac{1}{\sqrt{(1 - \rho_N)\rho_N N}} \sum_{n \in \mathcal{A}_b} f(n) \xrightarrow{d}
  \mathcal{CN}(0, 1).$$ -/
theorem heuristic_joint_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    (hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) :
    TendstoInDistribution
      (fun N (q : (Finset.Icc 1 N → Bool) × Ω) ↦
        (((1 - (ρ N : ℝ)) * (ρ N : ℝ) * N).sqrt)⁻¹ •
          ∑ n ∈ subsetOfIndicators N q.1, f n q.2)
      atTop (id : ℂ → ℂ) (fun N ↦ (bernoulliSubsetMeasure N (ρ N)).prod P)
      stdComplexGaussianMeasure := by
  classical
  have hμ := tendsto_mul_one_sub_mul_nat_atTop hρ_lt hρN hρ_gap
  let Z : (N : ℕ) → (Finset.Icc 1 N → Bool) × Ω → ℂ := fun N q ↦
    (((1 - (ρ N : ℝ)) * (ρ N : ℝ) * N).sqrt)⁻¹ •
      ∑ n ∈ subsetOfIndicators N q.1, f n q.2
  have hZ_slice_aem : ∀ N (b : Finset.Icc 1 N → Bool), AEMeasurable (fun ω ↦ Z N (b, ω)) P :=
    fun N b ↦ hf.aemeasurable_smul_sum
      (fun _ hn ↦ (Finset.mem_Icc.mp (subsetOfIndicators_subset N b hn)).1) _
  have hZ_aem : ∀ N, AEMeasurable (Z N) ((bernoulliSubsetMeasure N (ρ N)).prod P) := by
    intro N
    let term : (Finset.Icc 1 N → Bool) → (Finset.Icc 1 N → Bool) × Ω → ℂ :=
      fun b q ↦ if q.1 = b then Z N (b, q.2) else 0
    have h_term_aem : ∀ b ∈ (Finset.univ : Finset (Finset.Icc 1 N → Bool)),
        AEStronglyMeasurable (term b) ((bernoulliSubsetMeasure N (ρ N)).prod P) := fun b _ ↦ by
      have h_ind : AEStronglyMeasurable
          (fun q : (Finset.Icc 1 N → Bool) × Ω ↦ if q.1 = b then (1 : ℂ) else 0)
          ((bernoulliSubsetMeasure N (ρ N)).prod P) :=
        ((measurable_of_finite (fun x : Finset.Icc 1 N → Bool ↦
          if x = b then (1 : ℂ) else 0)).comp measurable_fst).aestronglyMeasurable
      have h_snd : AEStronglyMeasurable (fun q : (Finset.Icc 1 N → Bool) × Ω ↦ Z N (b, q.2))
          ((bernoulliSubsetMeasure N (ρ N)).prod P) :=
        (hZ_slice_aem N b).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      refine (h_ind.mul h_snd).congr (.of_forall fun q ↦ ?_)
      dsimp only [term]
      by_cases hq : q.1 = b <;> simp [hq]
    have h_sum_aem := Finset.aestronglyMeasurable_sum Finset.univ h_term_aem
    refine (h_sum_aem.congr (.of_forall fun ⟨b₀, ω⟩ ↦ ?_)).aemeasurable
    rw [Finset.sum_apply, Finset.sum_eq_single b₀]
    · simp [term]
    · intro b _ hb; simp [term, hb.symm]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  refine ⟨hZ_aem, aemeasurable_id, ?_⟩
  change Tendsto
      (fun N ↦ (((bernoulliSubsetMeasure N (ρ N)).prod P).map (Z N)).toProbabilityMeasure)
      atTop (𝓝 (stdComplexGaussianMeasure.map id).toProbabilityMeasure)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hg_std : Integrable (fun z : ℂ ↦ g z) stdComplexGaussianMeasure :=
    g.integrable stdComplexGaussianMeasure
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id]
  let L : ℝ := ∫ z : ℂ, g z ∂stdComplexGaussianMeasure
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let stdProb : ProbabilityMeasure ℂ := stdComplexGaussianMeasure.toProbabilityMeasure
  let U : Set (ProbabilityMeasure ℂ) :=
    (fun ν : ProbabilityMeasure ℂ ↦ ∫ z : ℂ, g z ∂(ν : Measure ℂ)) ⁻¹' Metric.ball L (ε / 2)
  have hU : U ∈ 𝓝 stdProb :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id g)
      (Metric.ball_mem_nhds L hε2)
  let η := bernoulliThreshold ρ
  let G := fun N ↦ goodSubsetEvent ρ η N
  have hG_prob := tendsto_prob_goodSubsetEvent_one hμ
  let T : (N : ℕ) → Set (Finset.Icc 1 N → Bool) := fun N ↦
    {b | (P.map (fun ω ↦ Z N (b, ω))).toProbabilityMeasure ∈ U}
  have hG_sub : ∀ᶠ N in atTop, G N ⊆ T N := by
    refine eventually_subset_of_tendsto_measureReal_one (fun _ _ ↦ false) hG_prob
      fun b_seq hb_good ↦ ?_
    have hconv := tendstoInDistribution_rhoN_of_eventually_mem_goodSubsetEvent hf hρ_lt hρN hρ_gap
      hb_good
    have hU' : U ∈ 𝓝 (stdComplexGaussianMeasure.map id).toProbabilityMeasure := by
      simpa only [Measure.map_id] using hU
    filter_upwards [hconv.tendsto.eventually hU'] with N hN
    exact hN
  let Cg : ℝ := ‖g‖
  have hC_nn : 0 ≤ Cg := norm_nonneg g
  have h_compl_zero : Tendsto (fun N ↦ (bernoulliSubsetMeasure N (ρ N)).real (G N)ᶜ)
      atTop (𝓝 0) := by
    have h_eq : ∀ N, (bernoulliSubsetMeasure N (ρ N)).real (G N)ᶜ =
        1 - (bernoulliSubsetMeasure N (ρ N)).real (G N) := fun N ↦ by
      have hfin : (G N).Finite := Set.toFinite _
      rw [measureReal_compl hfin.measurableSet, probReal_univ]
    simp_rw [h_eq]
    dsimp only [G, η]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hG_prob
  have h_tail_small : ∀ᶠ N in atTop,
      2 * Cg * (bernoulliSubsetMeasure N (ρ N)).real (G N)ᶜ < ε / 2 := by
    have ht : Tendsto (fun N ↦ 2 * Cg * (bernoulliSubsetMeasure N (ρ N)).real (G N)ᶜ)
        atTop (𝓝 0) := by
      simpa using h_compl_zero.const_mul (2 * Cg)
    exact ht.eventually (gt_mem_nhds hε2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hG_sub.and h_tail_small)
  refine ⟨N₁, fun N hN ↦ ?_⟩
  obtain ⟨hG_U, h_tail⟩ := hN₁ N hN
  let μ_N := bernoulliSubsetMeasure N (ρ N)
  have h_int_map : Integrable (fun z : ℂ ↦ g z) ((μ_N.prod P).map (Z N)) :=
    g.integrable _
  rw [integral_map (hZ_aem N) g.continuous.aestronglyMeasurable]
  have h_int_prod : Integrable (fun q ↦ g (Z N q)) (μ_N.prod P) := by
    refine Integrable.of_bound
      ((g.continuous.measurable.comp_aemeasurable (hZ_aem N)).aestronglyMeasurable)
      Cg (Eventually.of_forall fun q ↦ g.norm_coe_le_norm (Z N q))
  rw [integral_prod _ h_int_prod]
  let h_slice : (Finset.Icc 1 N → Bool) → ℝ := fun b ↦ ∫ ω, g (Z N (b, ω)) ∂P
  have h_slice_eq : ∀ b, h_slice b =
      ∫ z : ℂ, g z ∂((P.map (fun ω ↦ Z N (b, ω)) : Measure ℂ)) := fun b ↦ by
    rw [integral_map (hZ_slice_aem N b) g.continuous.aestronglyMeasurable]
  have h_slice_bd : ∀ b, |h_slice b - L| ≤ 2 * Cg := fun b ↦ by
    have hb1 : |h_slice b| ≤ Cg := by
      calc |h_slice b| ≤ ∫ ω, |g (Z N (b, ω))| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω : Ω, Cg ∂P := integral_mono_of_nonneg (ae_of_all P fun _ ↦ abs_nonneg _)
            (integrable_const Cg) (ae_of_all P fun ω ↦ by
              simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (Z N (b, ω)))
        _ = Cg := by simp
    have hb2 : |L| ≤ Cg := by
      calc |L| ≤ ∫ z : ℂ, |g z| ∂stdComplexGaussianMeasure := abs_integral_le_integral_abs
        _ ≤ ∫ _z : ℂ, Cg ∂stdComplexGaussianMeasure := integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const Cg)
            (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm z)
        _ = Cg := by simp
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb1, abs_le.mp hb2]
  have h_slice_good : ∀ b ∈ G N, |h_slice b - L| < ε / 2 := fun b hbG ↦ by
    have hbU : (P.map (fun ω ↦ Z N (b, ω))).toProbabilityMeasure ∈ U := hG_U hbG
    change dist (∫ z : ℂ, g z ∂(P.map (fun ω ↦ Z N (b, ω)) : Measure ℂ)) L < ε / 2 at hbU
    rw [Real.dist_eq, ← h_slice_eq b] at hbU
    exact hbU
  have h_sub_int : ∫ b, h_slice b ∂μ_N - L = ∫ b, (h_slice b - L) ∂μ_N := by
    have hL_int : ∫ _b, L ∂μ_N = L := by
      rw [integral_const]
      change μ_N.real Set.univ • L = L
      rw [probReal_univ, one_smul]
    rw [integral_sub (integrable_bernoulliSubsetMeasure N (ρ N) h_slice : Integrable h_slice μ_N)
      (integrable_const L), hL_int]
  rw [Real.dist_eq, h_sub_int]
  have h_abs_le : |∫ b, (h_slice b - L) ∂μ_N| ≤
      ∫ b, (if b ∈ G N then ε / 2 else 2 * Cg) ∂μ_N := by
    calc |∫ b, (h_slice b - L) ∂μ_N|
        ≤ ∫ b, |h_slice b - L| ∂μ_N := abs_integral_le_integral_abs
      _ ≤ ∫ b, (if b ∈ G N then ε / 2 else 2 * Cg) ∂μ_N := by
          refine integral_mono (integrable_bernoulliSubsetMeasure N (ρ N) _)
            (integrable_bernoulliSubsetMeasure N (ρ N) _) fun b ↦ ?_
          by_cases hbG : b ∈ G N
          · simp only [hbG, ↓reduceIte]; exact (h_slice_good b hbG).le
          · simp only [hbG, ↓reduceIte]; exact h_slice_bd b
  have h_rhs_eq : ∫ b, (if b ∈ G N then ε / 2 else 2 * Cg) ∂μ_N =
      (ε / 2) * μ_N.real (G N) + (2 * Cg) * μ_N.real (G N)ᶜ := by
    have hsplit : (fun b ↦ if b ∈ G N then ε / 2 else 2 * Cg) =
        fun b ↦ (G N).indicator (fun _ ↦ ε / 2) b + (G N)ᶜ.indicator (fun _ ↦ 2 * Cg) b := by
      ext b
      by_cases hbG : b ∈ G N <;> simp [hbG]
    rw [hsplit, integral_add (integrable_bernoulliSubsetMeasure N (ρ N) _)
      (integrable_bernoulliSubsetMeasure N (ρ N) _)]
    have hfin1 : (G N).Finite := Set.toFinite _
    have hfin2 : (G N)ᶜ.Finite := Set.toFinite _
    rw [integral_indicator hfin1.measurableSet, integral_indicator hfin2.measurableSet,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm (ε / 2),
      mul_comm (2 * Cg)]
  have h_le_final : (ε / 2) * μ_N.real (G N) + (2 * Cg) * μ_N.real (G N)ᶜ < ε := by
    have h1 : (ε / 2) * μ_N.real (G N) ≤ ε / 2 :=
      mul_le_of_le_one_right hε2.le measureReal_le_one
    linarith
  exact lt_of_le_of_lt (h_abs_le.trans_eq h_rhs_eq) h_le_final

end Papers.arxiv_2605_21737

end
