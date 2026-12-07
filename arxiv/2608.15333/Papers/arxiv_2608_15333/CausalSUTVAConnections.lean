module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15333.CausalSUTVAOptimality

/-!
# SUTVA Noiseless Optimality, Naive Benchmarks, and Hajek Connections

Formalizes inverse-probability-weighted bases for noiseless potential outcomes (Corollary EC.1),
naive arm-wise control-variate variance-gap benchmarks (Examples EC.3–EC.4), the Bernoulli IPW
zero-gap characterization and `n = 3` counterexample, and first-order Taylor equivalence with the
SUTVA Hajek estimator from Sections EC.1.4–EC.1.5 of Jinglong Zhao, *"Optimal Control Variates for
Survey Sampling and Causal Inference"* (`arXiv:2608.15333v2`), under standard Lean axioms.

## Formalization notes

- Example EC.3 (`main.tex:2059`) relies on Proposition
  EC.1 (`main.tex:2010`), and hence requires $\lambda_2(M) > 0$ or $\Sigma \succ 0$.
- Example EC.4 (`main.tex:2073–2090`) implicitly uses an independent
  Bernoulli design (`bernoulliDesignMeasure π`) and characterizes zero variance gap by constant
  $\pi_i$ or constant $(Y_i(1), Y_i(0))$. For $n \ge 3$, the gap vanishes iff $\pi_i$ is constant
  or $\Theta(1) = \Theta(0) = 0$, which admits nonconstant $\pi_i$ and nonconstant outcomes on
  `Fin 3` (`exists_ipwNaiveGap_zero_nonconst_pi_and_outcomes`), while coinciding with constant
  outcomes when $n = 2$ (`exa_naiveBenchmark_ipwBases_eq_zero_iff_two`); see
  `Papers/arxiv_2608_15333/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2608_15333

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

private lemma variance_const_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) : variance (fun _ ↦ c) P = 0 := by
  have h : (fun _ : Ω ↦ c) = fun ω ↦ (0 : Ω → ℝ) ω + c := funext fun _ ↦ (zero_add c).symm
  rw [h, variance_add_const aestronglyMeasurable_zero, variance_zero]

/-! ### 1. Corollary EC.1: Noiseless Potential Outcomes (lines 2029–2041, 4858–4869) -/

section NoiselessPotentialOutcomes
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

/-- Inverse-probability-weighted treatment basis $a_i(1) = 1 / \pi_i$. -/
noncomputable def sutvaIPWBasis₁ (P : Measure Ω) (W : Fin n → Ω → Bool) : Fin n → ℝ :=
  fun i ↦ 1 / sutvaPi P W i
theorem sutvaIPWBasis₁_def (P : Measure Ω) (W : Fin n → Ω → Bool) :
    sutvaIPWBasis₁ P W = fun i ↦ 1 / sutvaPi P W i := by rfl
@[simp, grind =] theorem sutvaIPWBasis₁_apply (P : Measure Ω) (W : Fin n → Ω → Bool) (i : Fin n) :
    sutvaIPWBasis₁ P W i = 1 / sutvaPi P W i := by rfl

/-- Inverse-probability-weighted control basis $a_i(0) = -1 / (1 - \pi_i)$. -/
noncomputable def sutvaIPWBasis₀ (P : Measure Ω) (W : Fin n → Ω → Bool) : Fin n → ℝ :=
  fun i ↦ -1 / (1 - sutvaPi P W i)
theorem sutvaIPWBasis₀_def (P : Measure Ω) (W : Fin n → Ω → Bool) :
    sutvaIPWBasis₀ P W = fun i ↦ -1 / (1 - sutvaPi P W i) := by rfl
@[simp, grind =] theorem sutvaIPWBasis₀_apply (P : Measure Ω) (W : Fin n → Ω → Bool) (i : Fin n) :
    sutvaIPWBasis₀ P W i = -1 / (1 - sutvaPi P W i) := by rfl

/-- Zero design variance of `(sutvaIPWBasis₁, sutvaIPWBasis₀)` for constant potential outcomes
$Y_i(1) = y_1$ and $Y_i(0) = y_0$. -/
theorem variance_sutvaCV_sutvaIPWBasis_const_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (y₁ y₀ : ℝ) :
    variance (sutvaCV P W (fun _ ↦ y₁) (fun _ ↦ y₀) (sutvaIPWBasis₁ P W) (sutvaIPWBasis₀ P W)
      ![y₁, y₀]) P = 0 ∧
      variance (sutvaCV P W (fun _ ↦ y₁) (fun _ ↦ y₀) (sutvaIPWBasis₁ P W) (sutvaIPWBasis₀ P W)
        (sutvaOptGamma P W (fun _ ↦ y₁) (fun _ ↦ y₀)
          (sutvaIPWBasis₁ P W) (sutvaIPWBasis₀ P W))) P = 0 := by
  have hconst : sutvaCV P W (fun _ ↦ y₁) (fun _ ↦ y₀) (sutvaIPWBasis₁ P W) (sutvaIPWBasis₀ P W)
      ![y₁, y₀] = fun _ ↦ sutvaATE (fun _ : Fin n ↦ y₁) (fun _ ↦ y₀) := by
    ext ω; have hsub := sutvaCV_sub_sutvaATE hpi (fun _ ↦ y₁) (fun _ ↦ y₀) (sutvaIPWBasis₁ P W)
      (sutvaIPWBasis₀ P W) ![y₁, y₀] ω
    have hz : ∀ i : Fin n, sutvaBaselineG P W (fun _ ↦ y₁) (fun _ ↦ y₀) i -
        ∑ r : Fin 2, (![y₁, y₀] r) * sutvaBasisMatrix (sutvaIPWBasis₁ P W)
          (sutvaIPWBasis₀ P W) i r = 0 := fun i ↦ by
      rw [sutvaBaselineG_apply hpi, Fin.sum_univ_two]; simp; ring
    simp only [hz, zero_mul, Finset.sum_const_zero, mul_zero] at hsub; linarith
  have hv1 : variance (sutvaCV P W (fun _ ↦ y₁) (fun _ ↦ y₀) (sutvaIPWBasis₁ P W)
      (sutvaIPWBasis₀ P W) ![y₁, y₀]) P = 0 := by rw [hconst, variance_const_zero]
  exact ⟨hv1, le_antisymm
    ((variance_sutvaCV_sutvaOptGamma_le hn hW hpi _ _ _ _ ![y₁, y₀]).trans_eq hv1)
    (variance_nonneg _ P)⟩

/-- Corollary EC.1: for noiseless constant potential outcomes $Y_i(1) = y_1$ and $Y_i(0) = y_0$,
`(sutvaIPWBasis₁, sutvaIPWBasis₀)` achieves global minimum variance `0` over all `(b₁, b₀)`. -/
theorem noiseless_outcomes_sutvaIPWBasis_optimal {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (y₁ y₀ : ℝ) (b₁ b₀ : Fin n → ℝ) :
    variance (sutvaCV P W (fun _ ↦ y₁) (fun _ ↦ y₀) (sutvaIPWBasis₁ P W) (sutvaIPWBasis₀ P W)
      (sutvaOptGamma P W (fun _ ↦ y₁) (fun _ ↦ y₀) (sutvaIPWBasis₁ P W) (sutvaIPWBasis₀ P W))) P ≤
      variance (sutvaCV P W (fun _ ↦ y₁) (fun _ ↦ y₀) b₁ b₀
        (sutvaOptGamma P W (fun _ ↦ y₁) (fun _ ↦ y₀) b₁ b₀)) P := by
  rw [(variance_sutvaCV_sutvaIPWBasis_const_eq_zero hn hW hpi y₁ y₀).2]; exact variance_nonneg _ P

end NoiselessPotentialOutcomes

/-! ### 2. Section EC.1.5: Naive Control Variates, Examples EC.3–EC.4 & SUTVA Hajek Estimator -/

section NaiveAndHajek
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

/-- Naive arm-wise control-variate coefficients
$\gamma^{\mathrm{Naive}}(1) = \mathrm{Cov}(\widehat{\mu}^{\mathrm{HT}}(1), \widehat{X}(1)) /
\mathrm{Var}(\widehat{X}(1))$ and
$\gamma^{\mathrm{Naive}}(0) = -\mathrm{Cov}(\widehat{\mu}^{\mathrm{HT}}(0), \widehat{X}(0)) /
\mathrm{Var}(\widehat{X}(0))$. -/
noncomputable def sutvaNaiveGamma (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) : Fin 2 → ℝ := fun r ↦
  if r = 0 then covariance (sutvaHT₁ P W Y₁ Y₀) (sutvaBasisCV₁ W a₁) P /
      variance (sutvaBasisCV₁ W a₁) P
  else -covariance (sutvaHT₀ P W Y₁ Y₀) (sutvaBasisCV₀ W a₀) P / variance (sutvaBasisCV₀ W a₀) P
theorem sutvaNaiveGamma_def (P : Measure Ω) (W : Fin n → Ω → Bool) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀ = fun r ↦
      if r = 0 then covariance (sutvaHT₁ P W Y₁ Y₀) (sutvaBasisCV₁ W a₁) P /
          variance (sutvaBasisCV₁ W a₁) P
      else -covariance (sutvaHT₀ P W Y₁ Y₀) (sutvaBasisCV₀ W a₀) P /
          variance (sutvaBasisCV₀ W a₀) P := by rfl
@[simp, grind =] theorem sutvaNaiveGamma_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) (r : Fin 2) :
    sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀ r =
      if r = 0 then covariance (sutvaHT₁ P W Y₁ Y₀) (sutvaBasisCV₁ W a₁) P /
          variance (sutvaBasisCV₁ W a₁) P
      else -covariance (sutvaHT₀ P W Y₁ Y₀) (sutvaBasisCV₀ W a₀) P /
          variance (sutvaBasisCV₀ W a₀) P := by rfl

/-- Matrix-vector ratio expression for `sutvaNaiveGamma`. -/
theorem sutvaNaiveGamma_eq_dotProduct {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀ 0 =
        dotProduct ((sutvaPi₁ P W)⁻¹.mulVec Y₁) ((sutvaCovMatrix P W).mulVec a₁) /
          dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁) ∧
      sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀ 1 =
        -dotProduct ((sutvaPi₀ P W)⁻¹.mulVec Y₀) ((sutvaCovMatrix P W).mulVec a₀) /
          dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) := by
  have hc : (1 / (n : ℝ) ^ 2) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))
  refine ⟨?_, ?_⟩
  · simp only [sutvaNaiveGamma_apply, ↓reduceIte,
      covariance_sutvaHT₁_sutvaBasisCV₁_eq hW (fun i ↦ (hpi i).1), variance_sutvaBasisCV₁_eq hW]
    exact mul_div_mul_left _ _ hc
  · simp only [sutvaNaiveGamma_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      covariance_sutvaHT₀_sutvaBasisCV₀_eq hW (fun i ↦ (hpi i).2), variance_sutvaBasisCV₀_eq hW]
    rw [neg_div, neg_div, mul_div_mul_left _ _ hc]

/-- Optimal SUTVA control-variate coefficients never have larger variance than naive coefficients.
-/
theorem variance_sutvaCV_sutvaOptGamma_le_sutvaNaiveGamma {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) P ≤
      variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀)) P := by
  exact variance_sutvaCV_sutvaOptGamma_le hn hW hpi Y₁ Y₀ a₁ a₀
    (sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀)

/-- Orthonormal-basis naive-vs-optimal variance gap LHS in Example EC.3 (`2 ≤ n`). -/
noncomputable def sutvaOrthonormalNaiveGapLHS (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (Y₁ Y₀ : Fin n → ℝ) (hn : 2 ≤ n) : ℝ :=
  let a₁ := sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
  let a₀ := sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
  variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀)) P -
    variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) P
theorem sutvaOrthonormalNaiveGapLHS_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (Y₁ Y₀ : Fin n → ℝ) (hn : 2 ≤ n) :
    sutvaOrthonormalNaiveGapLHS P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn =
      let a₁ := sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
      let a₀ := sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
      variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀)) P -
        variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) P := by
  rfl

/-- Orthonormal-basis naive-vs-optimal variance gap RHS in Example EC.3 (`2 ≤ n`). -/
noncomputable def sutvaOrthonormalNaiveGap (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (Y₁ Y₀ : Fin n → ℝ) (hn : 2 ≤ n) : ℝ :=
  let M := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  (1 / (n : ℝ) ^ 2) *
    ((dotProduct ((sutvaPi₀ P W)⁻¹.mulVec Y₀)
      ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨0, by omega⟩))) ^ 2 +
    (dotProduct ((sutvaPi₁ P W)⁻¹.mulVec Y₁)
      ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨1, by omega⟩))) ^ 2)
theorem sutvaOrthonormalNaiveGap_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (Y₁ Y₀ : Fin n → ℝ) (hn : 2 ≤ n) :
    sutvaOrthonormalNaiveGap P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn =
      let M := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
      (1 / (n : ℝ) ^ 2) *
        ((dotProduct ((sutvaPi₀ P W)⁻¹.mulVec Y₀)
          ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨0, by omega⟩))) ^ 2 +
        (dotProduct ((sutvaPi₁ P W)⁻¹.mulVec Y₁)
          ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨1, by omega⟩))) ^ 2) := by
  rfl

private lemma exa_naiveBenchmark_orthonormalBases_core {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 2 ≤ n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ)
    (Y₁ Y₀ : Fin n → ℝ)
    (hG : (sutvaBasisMatrix (sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn)
        (sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn))ᵀ * sutvaCovMatrix P W *
      sutvaBasisMatrix (sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn)
        (sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn) = (n : ℝ) • 1)
    (h11 : dotProduct (sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn)
      ((sutvaCovMatrix P W).mulVec (sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn)) =
        (n : ℝ))
    (h00 : dotProduct (sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn)
      ((sutvaCovMatrix P W).mulVec (sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn)) =
        (n : ℝ))
    (hp0 : (psdRangeProj (sutvaCovMatrix P W)).mulVec
      (sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨0, by omega⟩) =
        sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨0, by omega⟩)
    (hp1 : (psdRangeProj (sutvaCovMatrix P W)).mulVec
      (sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by omega⟩) =
        sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by omega⟩) :
    sutvaOrthonormalNaiveGapLHS P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn =
      sutvaOrthonormalNaiveGap P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn := by
  rw [sutvaOrthonormalNaiveGapLHS_def]
  let a₁ := sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
  let a₀ := sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
  let M := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hS := posSemidef_sutvaCovMatrix (P := P) hW
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hSa1 : (sutvaCovMatrix P W).mulVec a₁ =
      Real.sqrt (n : ℝ) • (psdSqrt (sutvaCovMatrix P W)).mulVec
        (sortedEigenvector M ⟨0, by omega⟩) := by
    dsimp only [a₁]; rw [sutvaOrthonormalBasis₁_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    nth_rw 1 [← psdSqrt_mul_self hS]
    rw [Matrix.mul_assoc, ← psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hS, ← Matrix.mulVec_mulVec, hp0]
  have hSa0 : (sutvaCovMatrix P W).mulVec a₀ =
      -Real.sqrt (n : ℝ) • (psdSqrt (sutvaCovMatrix P W)).mulVec
        (sortedEigenvector M ⟨1, by omega⟩) := by
    dsimp only [a₀]; rw [sutvaOrthonormalBasis₀_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    nth_rw 1 [← psdSqrt_mul_self hS]
    rw [Matrix.mul_assoc, ← psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hS, ← Matrix.mulVec_mulVec, hp1]
  have hGpinv : psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀) =
      (n : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hG, psdPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have h1 : ((n : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((n : ℝ)⁻¹ • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hn_pos.ne', one_smul]
    have h2 : ((n : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((n : ℝ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ hn_pos.ne', one_smul]
    exact ⟨by rw [h1, Matrix.one_mul], by rw [h2, Matrix.one_mul],
      by rw [h1]; exact Matrix.isHermitian_one, by rw [h2]; exact Matrix.isHermitian_one⟩
  have hAtSG : ∀ r : Fin 2, (((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec
      (sutvaBaselineG P W Y₁ Y₀)) r =
      dotProduct (sutvaBaselineG P W Y₁ Y₀)
        ((sutvaCovMatrix P W).mulVec (fun j ↦ sutvaBasisMatrix a₁ a₀ j r)) := fun r ↦ by
    have htr : (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W =
        (sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀)ᵀ := by
      rw [Matrix.transpose_mul, (isSymm_sutvaCovMatrix P W).eq]
    rw [htr, Matrix.mulVec_transpose]; rfl
  have hopt0 : sutvaOptGamma P W Y₁ Y₀ a₁ a₀ 0 = (Real.sqrt (n : ℝ))⁻¹ *
      (dotProduct ((sutvaPi₁ P W)⁻¹.mulVec Y₁)
        ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨0, by omega⟩)) +
      dotProduct ((sutvaPi₀ P W)⁻¹.mulVec Y₀)
        ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨0, by omega⟩))) := by
    rw [sutvaOptGamma_def, hGpinv, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, hAtSG 0, show (fun j ↦ sutvaBasisMatrix a₁ a₀ j 0) = a₁ by ext j; simp,
      hSa1, sutvaBaselineG_def, add_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    field_simp [hn_pos.ne', hsq_pos.ne']; simp only [Real.sq_sqrt hn_pos.le]
  have hopt1 : sutvaOptGamma P W Y₁ Y₀ a₁ a₀ 1 = (Real.sqrt (n : ℝ))⁻¹ *
      (dotProduct ((sutvaPi₁ P W)⁻¹.mulVec Y₁)
        ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨1, by omega⟩)) +
      dotProduct ((sutvaPi₀ P W)⁻¹.mulVec Y₀)
        ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨1, by omega⟩))) := by
    rw [sutvaOptGamma_def, hGpinv, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, hAtSG 1, show (fun j ↦ sutvaBasisMatrix a₁ a₀ j 1) = -a₀ by ext j; simp,
      Matrix.mulVec_neg, hSa0, neg_smul, neg_neg, sutvaBaselineG_def, add_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp [hn_pos.ne', hsq_pos.ne']; simp only [Real.sq_sqrt hn_pos.le]
  have hnv := sutvaNaiveGamma_eq_dotProduct (by omega) hW hpi Y₁ Y₀ a₁ a₀
  have hdiff0 : sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀ 0 - sutvaOptGamma P W Y₁ Y₀ a₁ a₀ 0 =
      -(Real.sqrt (n : ℝ))⁻¹ * dotProduct ((sutvaPi₀ P W)⁻¹.mulVec Y₀)
        ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨0, by omega⟩)) := by
    rw [hnv.1, h11, hSa1, dotProduct_smul, smul_eq_mul, hopt0]
    field_simp [hn_pos.ne', hsq_pos.ne']; simp only [Real.sq_sqrt hn_pos.le]; ring
  have hdiff1 : sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀ 1 - sutvaOptGamma P W Y₁ Y₀ a₁ a₀ 1 =
      -(Real.sqrt (n : ℝ))⁻¹ * dotProduct ((sutvaPi₁ P W)⁻¹.mulVec Y₁)
        ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨1, by omega⟩)) := by
    rw [hnv.2, h00, hSa0, dotProduct_smul, smul_eq_mul, hopt1]
    field_simp [hn_pos.ne', hsq_pos.ne']; simp only [Real.sq_sqrt hn_pos.le]; ring
  change variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀)) P -
      variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) P = _
  rw [variance_sutvaCV_sub_sutvaOptGamma (by omega) hW hpi Y₁ Y₀ a₁ a₀, hG, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
    Pi.sub_apply, hdiff0, hdiff1, sutvaOrthonormalNaiveGap_def]
  field_simp [hn_pos.ne', hsq_pos.ne']; simp only [Real.sq_sqrt hn_pos.le]; ring

/-- Example EC.3 ($\lambda_2(M) > 0$ regime): exact variance gap between naive and optimal
coefficients on the orthonormalized optimal bases
`(sutvaOrthonormalBasis₁, sutvaOrthonormalBasis₀)`. -/
theorem exa_naiveBenchmark_orthonormalBases_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 2 ≤ n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) {μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ}
    (hl₂ : 0 < sortedEigenvalue (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by omega⟩)
    (Y₁ Y₀ : Fin n → ℝ) :
    sutvaOrthonormalNaiveGapLHS P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn =
      sutvaOrthonormalNaiveGap P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn := by
  have hreg := sutvaOrthonormalBasis_regularity_of_eigenvalue_pos hn hW hl₂
  have hS := posSemidef_sutvaCovMatrix (P := P) hW
  have hE := isSymm_sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hM := sutvaM_eq_sandwich P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hl₁ : 0 < sortedEigenvalue (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨0, by omega⟩ :=
    hl₂.trans_le (sortedEigenvalue_antitone (isSymm_sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀)
      (Fin.mk_le_mk.mpr zero_le_one))
  exact exa_naiveBenchmark_orthonormalBases_core hn hW hpi μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀
    hreg.2.2.2.1 hreg.2.1 hreg.2.2.1
    (by have := psdRangeProj_mulVec_sortedEigenvector_of_pos hS hE (hM ▸ hl₁); rwa [← hM] at this)
    (by have := psdRangeProj_mulVec_sortedEigenvector_of_pos hS hE (hM ▸ hl₂); rwa [← hM] at this)

/-- Example EC.3 ($\Sigma \succ 0$ regime): exact variance gap between naive and optimal
coefficients on the orthonormalized optimal bases without requiring $\lambda_2(M) > 0$. -/
theorem exa_naiveBenchmark_orthonormalBases_eq_of_posDef {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 2 ≤ n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (hpos : (sutvaCovMatrix P W).PosDef)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (Y₁ Y₀ : Fin n → ℝ) :
    sutvaOrthonormalNaiveGapLHS P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn =
      sutvaOrthonormalNaiveGap P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn := by
  have hreg := sutvaOrthonormalBasis_regularity_of_posDef hn hW hpos μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  exact exa_naiveBenchmark_orthonormalBases_core hn hW hpi μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀
    hreg.2.2.2.1 hreg.2.1 hreg.2.2.1
    (by rw [psdRangeProj_eq_one_of_posDef hpos, Matrix.one_mulVec])
    (by rw [psdRangeProj_eq_one_of_posDef hpos, Matrix.one_mulVec])

/-- Non-degenerate joint non-vacuity witness for Proposition EC.1 and Example EC.3: on `Fin 2`
under homogeneous `Bernoulli(1/2)` assignment (`IsSUTVADesign ... (1/2) 1 0 0`) and non-degenerate
i.i.d. symmetric Rademacher potential outcomes (`σ₁² = 1 > 0`, `σ₀² = 1 > 0`),
`sutvaCovMatrix P W = (1/4) I_2` is positive definite, `sutvaM = 2 • I_2` has second eigenvalue
`2 > 0`, and both Proposition EC.1 and Example EC.3 hold non-trivially. -/
theorem exists_sutvaOrthonormalBasis_posDef_witness :
    ∃ (n : ℕ) (hn : 2 ≤ n) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (W : Fin n → Ω → Bool)
      (N : Fin n → Finset (Fin n)) (ΩY : Type) (_ : MeasurableSpace ΩY)
      (PY : Measure ΩY) (_ : IsProbabilityMeasure PY) (Y : Fin n → ΩY → ℝ × ℝ),
      (∀ i, Measurable (W i)) ∧ (∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) ∧
      IsSUTVADesign P W N (1 / 2) 1 0 0 ∧ (sutvaCovMatrix P W).PosDef ∧
      (∀ i, Measurable (Y i)) ∧ iIndepFun Y PY ∧
      (∀ i, IdentDistrib (Y i) (Y ⟨0, by omega⟩) PY PY) ∧
      MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).1) 2 PY ∧
      MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).2) 2 PY ∧
      (let mom := sutvaOutcomeMoments PY (by omega) Y
       let M := sutvaM P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2
       let a₁ := sutvaOrthonormalBasis₁ P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2 hn
       let a₀ := sutvaOrthonormalBasis₀ P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2 hn
       0 < mom.2.2.1 ∧ 0 < mom.2.2.2.1 ∧ 0 < sortedEigenvalue M ⟨1, by omega⟩ ∧
       dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₀) = 0 ∧
       dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁) = (n : ℝ) ∧
       dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) = (n : ℝ)) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : Measure (Fin 2 → Bool) := bernoulliDesignMeasure (fun _ : Fin 2 ↦ pHalf)
  let W : Fin 2 → (Fin 2 → Bool) → Bool := bernoulliCoord
  let PY : Measure (Fin 4 → Bool) := bernoulliDesignMeasure (fun _ : Fin 4 ↦ pHalf)
  let rad : (Fin 4 → Bool) → Fin 4 → ℝ :=
    fun ωY k ↦ 2 * boolIndicator bernoulliCoord k ωY - 1
  let Y : Fin 2 → (Fin 4 → Bool) → ℝ × ℝ :=
    fun i ωY ↦ (rad ωY ⟨2 * i.1, by omega⟩, rad ωY ⟨2 * i.1 + 1, by omega⟩)
  have hpi : ∀ i : Fin 2, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1 :=
    fun i ↦ by simp [P, W, pHalf]; norm_num
  have hcov_eq : sutvaCovMatrix P W = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
    dsimp only [P, W]; rw [sutvaCovMatrix_bernoulliDesignMeasure]
    ext i j; by_cases hij : i = j <;> simp [hij, pHalf]; norm_num
  have hCov : (sutvaCovMatrix P W).PosDef := by
    rw [hcov_eq]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hindY : iIndepFun Y PY := by
    have hind01 : IndepFun (Y 0) (Y 1) PY := by
      have hY0 : Y 0 = (fun v : ∀ _ : ({0, 1} : Finset (Fin 4)), Bool ↦
          (2 * (if v ⟨0, by decide⟩ then (1 : ℝ) else 0) - 1,
           2 * (if v ⟨1, by decide⟩ then (1 : ℝ) else 0) - 1)) ∘
          fun a (i : ({0, 1} : Finset (Fin 4))) ↦ bernoulliCoord i.1 a := by
        ext ωY <;>
          simp only [Function.comp_apply, Y, rad, boolIndicator_apply, bernoulliCoord_apply] <;>
          rfl
      have hY1 : Y 1 = (fun v : ∀ _ : ({2, 3} : Finset (Fin 4)), Bool ↦
          (2 * (if v ⟨2, by decide⟩ then (1 : ℝ) else 0) - 1,
           2 * (if v ⟨3, by decide⟩ then (1 : ℝ) else 0) - 1)) ∘
          fun a (i : ({2, 3} : Finset (Fin 4))) ↦ bernoulliCoord i.1 a := by
        ext ωY <;>
          simp only [Function.comp_apply, Y, rad, boolIndicator_apply, bernoulliCoord_apply] <;>
          rfl
      rw [hY0, hY1]
      exact ((iIndepFun_bernoulliCoord (fun _ : Fin 4 ↦ pHalf)).indepFun_finset {0, 1} {2, 3}
        (by decide) measurable_bernoulliCoord).comp
        Measurable.of_discrete Measurable.of_discrete
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hmeas; fin_cases s
    · simp
    · change PY (⋂ i ∈ ({0} : Finset (Fin 2)), Y i ⁻¹' sets i) =
        ∏ i ∈ ({0} : Finset (Fin 2)), PY (Y i ⁻¹' sets i); simp
    · change PY (⋂ i ∈ ({1} : Finset (Fin 2)), Y i ⁻¹' sets i) =
        ∏ i ∈ ({1} : Finset (Fin 2)), PY (Y i ⁻¹' sets i); simp
    · simpa [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] using
        hind01.measure_inter_preimage_eq_mul _ _ (hmeas 0 (by simp)) (hmeas 1 (by simp))
  have hidentY : ∀ i : Fin 2, IdentDistrib (Y i) (Y 0) PY PY := by
    intro i; fin_cases i
    · exact IdentDistrib.refl (Measurable.of_discrete).aemeasurable
    · let e : Fin 4 ≃ Fin 4 :=
        { toFun := fun k ↦ ⟨(k.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
          invFun := fun k ↦ ⟨(k.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
          left_inv := fun k ↦ Fin.ext (by fin_cases k <;> decide)
          right_inv := fun k ↦ Fin.ext (by fin_cases k <;> decide) }
      have hmp :
          MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ Bool) e) PY PY := by
        simpa [PY, bernoulliDesignMeasure_def] using
          measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ bernoulliMeasure true false pHalf) e
      change IdentDistrib (Y 1) (Y 0) PY PY
      rw [show Y 1 = Y 0 ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ Bool) e by
        ext ωY <;> (simp only [Function.comp_apply, Y, rad, boolIndicator_apply,
          bernoulliCoord_apply]; congr 3; simp [e]; rfl)]
      exact ⟨(Measurable.of_discrete (f := Y 0 ∘ _)).aemeasurable,
        (Measurable.of_discrete (f := Y 0)).aemeasurable,
        by rw [← Measure.map_map (Measurable.of_discrete) hmp.measurable, hmp.map_eq]⟩
  have hrad_int : ∀ k : Fin 4, ∫ ωY, rad ωY k ∂PY = 0 := fun k ↦ by
    dsimp only [rad]
    rw [integral_sub ((memLp_two_boolIndicator measurable_bernoulliCoord k).integrable
        one_le_two |>.const_mul 2) (integrable_const 1),
      integral_const_mul, integral_boolIndicator_eq_measureReal measurable_bernoulliCoord k,
      integral_const, probReal_univ, one_smul]
    simp only [bernoulliCoord_apply, PY, bernoulliDesignMeasure_real_coord_true]
    norm_num [pHalf]
  have hrad_var : ∀ k : Fin 4, variance (fun ωY ↦ rad ωY k) PY = 1 := fun k ↦ by
    rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable (hrad_int k)]
    have hsq1 : (fun ωY ↦ (rad ωY k) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ωY; dsimp only [rad]; rw [boolIndicator_apply, bernoulliCoord_apply]
      cases ωY k <;> norm_num
    rw [hsq1, integral_const, probReal_univ, one_smul]
  have hrad_cov01 : covariance (fun ωY ↦ rad ωY 0) (fun ωY ↦ rad ωY 1) PY = 0 := by
    have hind := (iIndepFun_bernoulliCoord (fun _ : Fin 4 ↦ pHalf)).indepFun
      (by decide : (0 : Fin 4) ≠ 1)
    have hind_rad : IndepFun (fun ωY ↦ rad ωY 0) (fun ωY ↦ rad ωY 1) PY := by
      rw [show (fun ωY ↦ rad ωY 0) =
            (fun b : Bool ↦ 2 * (if b then (1 : ℝ) else 0) - 1) ∘ bernoulliCoord 0 from
          funext fun ωY ↦ by
            simp only [Function.comp_apply, rad, boolIndicator_apply, bernoulliCoord_apply],
        show (fun ωY ↦ rad ωY 1) =
            (fun b : Bool ↦ 2 * (if b then (1 : ℝ) else 0) - 1) ∘ bernoulliCoord 1 from
          funext fun ωY ↦ by
            simp only [Function.comp_apply, rad, boolIndicator_apply, bernoulliCoord_apply]]
      exact hind.comp Measurable.of_discrete Measurable.of_discrete
    exact hind_rad.covariance_eq_zero
      (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Eventually.of_forall fun ωY ↦ by
          dsimp only [rad]; rw [boolIndicator_apply, bernoulliCoord_apply]
          cases ωY 0 <;> norm_num))
      (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Eventually.of_forall fun ωY ↦ by
          dsimp only [rad]; rw [boolIndicator_apply, bernoulliCoord_apply]
          cases ωY 1 <;> norm_num))
  have hmem1 : MemLp (fun ωY ↦ (Y ⟨0, by decide⟩ ωY).1) 2 PY :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Eventually.of_forall fun ωY ↦ by
      change |rad ωY 0| ≤ 1; dsimp only [rad]; rw [boolIndicator_apply, bernoulliCoord_apply]
      cases ωY 0 <;> norm_num)
  have hmem2 : MemLp (fun ωY ↦ (Y ⟨0, by decide⟩ ωY).2) 2 PY :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Eventually.of_forall fun ωY ↦ by
      change |rad ωY 1| ≤ 1; dsimp only [rad]; rw [boolIndicator_apply, bernoulliCoord_apply]
      cases ωY 1 <;> norm_num)
  have hmom : sutvaOutcomeMoments PY (by decide) Y = (0, 0, 1, 1, 0) := by
    rw [sutvaOutcomeMoments_def]
    change (∫ ωY, rad ωY 0 ∂PY, ∫ ωY, rad ωY 1 ∂PY,
      variance (fun ωY ↦ rad ωY 0) PY, variance (fun ωY ↦ rad ωY 1) PY,
      covariance (fun ωY ↦ rad ωY 0) (fun ωY ↦ rad ωY 1) PY) = (0, 0, 1, 1, 0)
    rw [hrad_int 0, hrad_int 1, hrad_var 0, hrad_var 1, hrad_cov01]
  have hM_eq : sutvaM P W 0 0 1 1 0 = (2 : ℝ) • 1 := by
    have hsqrt : psdSqrt (sutvaCovMatrix P W) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      have h1 : (Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ))).PosSemidef :=
        Matrix.PosSemidef.diagonal fun _ ↦ by norm_num
      have h2 : (Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ))).PosSemidef :=
        Matrix.PosSemidef.diagonal fun _ ↦ by norm_num
      rw [hcov_eq, psdSqrt_def]; refine ((h1.eq_covSqrt_iff h2).mpr ?_).symm
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
    have hp1 : (sutvaPi₁ P W)⁻¹ = Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
      rw [inv_sutvaPi₁ fun i ↦ (hpi i).1]; ext i j
      by_cases hij : i = j <;> simp [hij, P, W, pHalf, sutvaPi_apply,
        bernoulliDesignMeasure_real_coord_true]
    have hp0 : (sutvaPi₀ P W)⁻¹ = Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
      rw [inv_sutvaPi₀ fun i ↦ (hpi i).2]; ext i j
      by_cases hij : i = j <;> simp [hij, P, W, pHalf, sutvaPi_apply,
        bernoulliDesignMeasure_real_coord_true]; norm_num
    rw [sutvaM_def, hsqrt, hp1, hp0]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have heig2 : sortedEigenvalue (sutvaM P W 0 0 1 1 0) ⟨1, by decide⟩ = 2 := by
    have hIs : Matrix.IsSortedEigenDecomp ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ : Fin 2 ↦ (2 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨one_mem _, fun _ _ _ ↦ le_rfl, by
        ext r s; fin_cases r <;> fin_cases s <;> simp⟩
    have hlam := sortedEigenvalue_eq_of_isSortedEigenDecomp hIs
    rw [hM_eq]; exact congrFun hlam ⟨1, by decide⟩
  have hreg := sutvaOrthonormalBasis_regularity_of_posDef (by decide : 2 ≤ 2)
    measurable_bernoulliCoord hCov 0 0 1 1 0
  refine ⟨2, by decide, Fin 2 → Bool, inferInstance, P, inferInstance, W, fun i ↦ {i},
    Fin 4 → Bool, inferInstance, PY, inferInstance, Y, measurable_bernoulliCoord, hpi,
    isSUTVADesign_bernoulliDesignMeasure (fun _ : Fin 2 ↦ pHalf) (by norm_num)
      (fun _ ↦ le_rfl) (fun _ ↦ by norm_num [pHalf]) le_rfl zero_lt_one le_rfl zero_lt_one,
    hCov, fun _ ↦ Measurable.of_discrete, hindY, hidentY, hmem1, hmem2, ?_⟩
  dsimp only; rw [hmom]
  exact ⟨zero_lt_one, zero_lt_one, by rw [heig2]; norm_num,
    hreg.1, hreg.2.1, hreg.2.2.1⟩

/-- Zero-gap characterization for Example EC.3: the naive-vs-optimal variance gap vanishes iff both
cross inner products vanish. -/
theorem exa_naiveBenchmark_orthonormalBases_eq_zero_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 2 ≤ n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) {μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ}
    (hl₂ : 0 < sortedEigenvalue (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by omega⟩)
    (Y₁ Y₀ : Fin n → ℝ) :
    let M := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    let a₁ := sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
    let a₀ := sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
    variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaNaiveGamma P W Y₁ Y₀ a₁ a₀)) P -
        variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) P = 0 ↔
      dotProduct ((sutvaPi₀ P W)⁻¹.mulVec Y₀)
          ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨0, by omega⟩)) = 0 ∧
        dotProduct ((sutvaPi₁ P W)⁻¹.mulVec Y₁)
          ((psdSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M ⟨1, by omega⟩)) = 0 := by
  intro M a₁ a₀
  change sutvaOrthonormalNaiveGapLHS P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Y₁ Y₀ hn = 0 ↔ _
  rw [exa_naiveBenchmark_orthonormalBases_eq hn hW hpi hl₂ Y₁ Y₀, sutvaOrthonormalNaiveGap_def]
  have hc : (1 / (n : ℝ) ^ 2) ≠ 0 :=
    one_div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
  rw [mul_eq_zero, or_iff_right hc, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]

/-- Treatment-arm imbalance functional $\Theta(1)$ from Example EC.4. -/
noncomputable def sutvaTheta₁ (π Y₁ : Fin n → ℝ) : ℝ :=
  ((n : ℝ) * ∑ i : Fin n, ((1 - π i) / π i) * Y₁ i) / (∑ i : Fin n, (1 - π i) / π i) -
    ∑ i : Fin n, Y₁ i
private theorem sutvaTheta₁_def (π Y₁ : Fin n → ℝ) : sutvaTheta₁ π Y₁ =
    ((n : ℝ) * ∑ i : Fin n, ((1 - π i) / π i) * Y₁ i) / (∑ i : Fin n, (1 - π i) / π i) -
      ∑ i : Fin n, Y₁ i := by rfl

/-- Control-arm imbalance functional $\Theta(0)$ from Example EC.4. -/
noncomputable def sutvaTheta₀ (π Y₀ : Fin n → ℝ) : ℝ :=
  ((n : ℝ) * ∑ i : Fin n, (π i / (1 - π i)) * Y₀ i) / (∑ i : Fin n, π i / (1 - π i)) -
    ∑ i : Fin n, Y₀ i
private theorem sutvaTheta₀_def (π Y₀ : Fin n → ℝ) : sutvaTheta₀ π Y₀ =
    ((n : ℝ) * ∑ i : Fin n, (π i / (1 - π i)) * Y₀ i) / (∑ i : Fin n, π i / (1 - π i)) -
      ∑ i : Fin n, Y₀ i := by rfl

/-- Determinant nonnegativity and equality characterization for the Bernoulli IPW Gram matrix:
$(\sum_i \frac{1-\pi_i}{\pi_i})(\sum_i \frac{\pi_i}{1-\pi_i}) - n^2 \ge 0$, with equality iff
$\pi_i$ is constant. -/
theorem det_gram_sutvaIPWBasis_nonneg_and_eq_zero_iff (π : Fin n → unitInterval)
    (hpi : ∀ i, 0 < (π i : ℝ) ∧ (π i : ℝ) < 1) :
    0 ≤ (∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)) *
          (∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))) - (n : ℝ) ^ 2 ∧
      ((∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)) *
          (∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))) - (n : ℝ) ^ 2 = 0 ↔
        ∀ i j : Fin n, π i = π j) := by
  let a : Fin n → ℝ := fun i ↦ Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ))
  let b : Fin n → ℝ := fun i ↦ Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ)))
  have ha2 : ∀ i, a i ^ 2 = (1 - (π i : ℝ)) / (π i : ℝ) := fun i ↦
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hpi i).2.le) (hpi i).1.le)
  have hb2 : ∀ i, b i ^ 2 = (π i : ℝ) / (1 - (π i : ℝ)) := fun i ↦
    Real.sq_sqrt (div_nonneg (hpi i).1.le (sub_nonneg.mpr (hpi i).2.le))
  have hab : ∀ i, a i * b i = 1 := fun i ↦ by
    rw [← Real.sqrt_mul (div_nonneg (sub_nonneg.mpr (hpi i).2.le) (hpi i).1.le)]
    have h1 : (1 - (π i : ℝ)) / (π i : ℝ) * ((π i : ℝ) / (1 - (π i : ℝ))) = 1 := by
      field_simp [(hpi i).1.ne', (sub_pos.mpr (hpi i).2).ne']
    rw [h1, Real.sqrt_one]
  have hlag : (∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) - (∑ i : Fin n, a i * b i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) - (∑ i : Fin n, a i * b i) ^ 2) := by
      have hterm : ∀ x y : Fin n, (a x * b y - a y * b x) ^ 2 =
          (a x ^ 2 * b y ^ 2 + a y ^ 2 * b x ^ 2) - 2 * ((a x * b x) * (a y * b y)) :=
        fun x y ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ x : Fin n, ∑ y : Fin n, a x ^ 2 * b y ^ 2 =
          (∑ x : Fin n, a x ^ 2) * (∑ y : Fin n, b y ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
      have hB : ∑ x : Fin n, ∑ y : Fin n, a y ^ 2 * b x ^ 2 =
          (∑ x : Fin n, a x ^ 2) * (∑ y : Fin n, b y ^ 2) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.mul_sum]
      have hC : ∑ x : Fin n, ∑ y : Fin n, 2 * ((a x * b x) * (a y * b y)) =
          2 * ((∑ x : Fin n, a x * b x) ^ 2) := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hA, hB, hC]; ring
    linarith
  have hdet : (∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)) *
        (∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))) - (n : ℝ) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 := by
    simpa [ha2, hb2, hab] using hlag
  rw [hdet]
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    sq_nonneg _), ?_⟩
  rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _]
  constructor
  · intro h i j
    have hij := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (a i * b k - a k * b i)) |>.mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hsq : a i ^ 2 * b j ^ 2 = a j ^ 2 * b i ^ 2 := by
      have h0 : a i * b j = a j * b i := sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
      have h0sq : (a i * b j) ^ 2 = (a j * b i) ^ 2 := congrArg (· ^ 2) h0
      linarith
    rw [ha2, ha2, hb2, hb2] at hsq
    have h1 : (1 - (π i : ℝ)) * (π j : ℝ) = (1 - (π j : ℝ)) * (π i : ℝ) := by
      have hp := mul_pos (hpi i).1 (sub_pos.mpr (hpi i).2)
      have hq := mul_pos (hpi j).1 (sub_pos.mpr (hpi j).2)
      have hc : ((1 - (π i : ℝ)) * (π j : ℝ)) ^ 2 = ((1 - (π j : ℝ)) * (π i : ℝ)) ^ 2 := by
        field_simp [(hpi i).1.ne', (sub_pos.mpr (hpi i).2).ne', (hpi j).1.ne',
          (sub_pos.mpr (hpi j).2).ne'] at hsq; nlinarith
      have hnn1 : 0 ≤ (1 - (π i : ℝ)) * (π j : ℝ) :=
        mul_nonneg (sub_nonneg.mpr (hpi i).2.le) (hpi j).1.le
      have hnn2 : 0 ≤ (1 - (π j : ℝ)) * (π i : ℝ) :=
        mul_nonneg (sub_nonneg.mpr (hpi j).2.le) (hpi i).1.le
      nlinarith
    exact Subtype.ext (by linarith)
  · intro h i _
    exact Finset.sum_eq_zero fun j _ ↦ by simp [a, b, h i j]

private lemma gram_and_res_bernoulli_ipw {n : ℕ} (hn : 0 < n) (π : Fin n → unitInterval)
    (hpi : ∀ i, 0 < (π i : ℝ) ∧ (π i : ℝ) < 1) (Y₁ Y₀ : Fin n → ℝ) :
    let P := bernoulliDesignMeasure π
    let a₁ := sutvaIPWBasis₁ P bernoulliCoord
    let a₀ := sutvaIPWBasis₀ P bernoulliCoord
    let S₁ := ∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)
    let S₀ := ∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))
    let G := (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀
    G 0 0 = S₁ ∧ G 0 1 = (n : ℝ) ∧ G 1 0 = (n : ℝ) ∧ G 1 1 = S₀ ∧
      (G.mulVec (sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀) -
        ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord).mulVec
          (sutvaBaselineG P bernoulliCoord Y₁ Y₀)) =
        ![sutvaTheta₀ (fun j ↦ (π j : ℝ)) Y₀, sutvaTheta₁ (fun j ↦ (π j : ℝ)) Y₁] := by
  intro P a₁ a₀ S₁ S₀ G
  have hpi' : ∀ i, 0 < sutvaPi P bernoulliCoord i ∧ sutvaPi P bernoulliCoord i < 1 :=
    fun i ↦ by simpa [P] using hpi i
  have hS : sutvaCovMatrix P bernoulliCoord =
      Matrix.diagonal (fun i ↦ (π i : ℝ) * (1 - (π i : ℝ))) :=
    sutvaCovMatrix_bernoulliDesignMeasure π
  have hS1pos : 0 < S₁ := Finset.sum_pos (fun i _ ↦ div_pos (sub_pos.mpr (hpi i).2) (hpi i).1)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS0pos : 0 < S₀ := Finset.sum_pos (fun i _ ↦ div_pos (hpi i).1 (sub_pos.mpr (hpi i).2))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have ha1 : ∀ i, a₁ i = 1 / (π i : ℝ) := fun i ↦ by
    simp only [a₁, sutvaIPWBasis₁_apply, P, sutvaPi_bernoulliDesignMeasure]
  have ha0 : ∀ i, a₀ i = -1 / (1 - (π i : ℝ)) := fun i ↦ by
    simp only [a₀, sutvaIPWBasis₀_apply, P, sutvaPi_bernoulliDesignMeasure]
  have hAtSa1 : ∀ x : Fin n,
      ∑ j : Fin n, (sutvaBasisMatrix a₁ a₀)ᵀ 0 j * sutvaCovMatrix P bernoulliCoord j x =
        ((1 - (π x : ℝ))) := fun x ↦ by
    rw [hS]; simp only [Matrix.transpose_apply, sutvaBasisMatrix_apply, ↓reduceIte,
      Matrix.diagonal_apply, mul_ite, mul_zero, ha1, Finset.sum_ite_eq', Finset.mem_univ]
    field_simp [(hpi x).1.ne']
  have hAtSa0 : ∀ x : Fin n,
      ∑ j : Fin n, (sutvaBasisMatrix a₁ a₀)ᵀ 1 j * sutvaCovMatrix P bernoulliCoord j x =
        (π x : ℝ) := fun x ↦ by
    rw [hS]; simp only [Matrix.transpose_apply, sutvaBasisMatrix_apply,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.diagonal_apply, mul_ite, mul_zero,
      ha0, Finset.sum_ite_eq', Finset.mem_univ]
    field_simp [(sub_pos.mpr (hpi x).2).ne']
  have hG00 : G 0 0 = S₁ := by
    change ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord *
      sutvaBasisMatrix a₁ a₀) 0 0 = S₁
    simp only [Matrix.mul_apply, hAtSa1, sutvaBasisMatrix_apply, ↓reduceIte, ha1, S₁]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(hpi i).1.ne']
  have hG01 : G 0 1 = (n : ℝ) := by
    change ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord *
      sutvaBasisMatrix a₁ a₀) 0 1 = (n : ℝ)
    simp only [Matrix.mul_apply, hAtSa1, sutvaBasisMatrix_apply, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, ha0]
    rw [show ∑ x : Fin n, (1 - (π x : ℝ)) * -(-1 / (1 - (π x : ℝ))) = ∑ _x : Fin n, (1 : ℝ) from
      Finset.sum_congr rfl fun i _ ↦ by field_simp [(sub_pos.mpr (hpi i).2).ne']]
    simp
  have hG10 : G 1 0 = (n : ℝ) := by
    have hsymm : G.IsSymm := by
      dsimp only [G]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, (isSymm_sutvaCovMatrix P bernoulliCoord).eq, Matrix.mul_assoc]
    have hsym : Gᵀ 0 1 = G 0 1 := congrArg (fun M ↦ M 0 1) hsymm.eq
    exact hsym.trans hG01
  have hG11 : G 1 1 = S₀ := by
    change ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord *
      sutvaBasisMatrix a₁ a₀) 1 1 = S₀
    simp only [Matrix.mul_apply, hAtSa0, sutvaBasisMatrix_apply, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, ha0, S₀]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(sub_pos.mpr (hpi i).2).ne']
  have hnv := sutvaNaiveGamma_eq_dotProduct hn measurable_bernoulliCoord hpi' Y₁ Y₀ a₁ a₀
  have hnv0 : sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀ 0 =
      (∑ i : Fin n, ((1 - (π i : ℝ)) / (π i : ℝ)) * Y₁ i) / S₁ := by
    rw [hnv.1, hS, inv_sutvaPi₁ (fun i ↦ (hpi' i).1)]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal, ha1, P, sutvaPi_bernoulliDesignMeasure]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(hpi i).1.ne']
    · simp only [dotProduct, Matrix.mulVec_diagonal, ha1, S₁]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(hpi i).1.ne']
  have hnv1 : sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀ 1 =
      (∑ i : Fin n, ((π i : ℝ) / (1 - (π i : ℝ))) * Y₀ i) / S₀ := by
    rw [hnv.2, hS, inv_sutvaPi₀ (fun i ↦ (hpi' i).2)]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal, ha0, P, sutvaPi_bernoulliDesignMeasure,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(sub_pos.mpr (hpi i).2).ne']
    · simp only [dotProduct, Matrix.mulVec_diagonal, ha0, S₀]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(sub_pos.mpr (hpi i).2).ne']
  refine ⟨hG00, hG01, hG10, hG11, ?_⟩
  ext r; revert r; rw [Fin.forall_fin_two]; constructor
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.cons_val_zero]
    rw [hG00, hG01, hnv0, hnv1, mul_div_cancel₀ _ hS1pos.ne']
    simp_rw [hAtSa1, sutvaBaselineG_apply hpi', P, sutvaPi_bernoulliDesignMeasure]
    have hsum : ∑ x : Fin n, (1 - (π x : ℝ)) * (Y₁ x / (π x : ℝ) + Y₀ x / (1 - (π x : ℝ))) =
        (∑ x : Fin n, ((1 - (π x : ℝ)) / (π x : ℝ)) * Y₁ x) + ∑ x : Fin n, Y₀ x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        field_simp [(hpi i).1.ne', (sub_pos.mpr (hpi i).2).ne']
    rw [hsum, sutvaTheta₀_def, mul_div_assoc']; dsimp only [S₀]; ring
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hG10, hG11, hnv0, hnv1, mul_div_cancel₀ _ hS0pos.ne']
    simp_rw [hAtSa0, sutvaBaselineG_apply hpi', P, sutvaPi_bernoulliDesignMeasure]
    have hsum : ∑ x : Fin n, (π x : ℝ) * (Y₁ x / (π x : ℝ) + Y₀ x / (1 - (π x : ℝ))) =
        (∑ x : Fin n, Y₁ x) + ∑ x : Fin n, ((π x : ℝ) / (1 - (π x : ℝ))) * Y₀ x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        field_simp [(hpi i).1.ne', (sub_pos.mpr (hpi i).2).ne']
    rw [hsum, sutvaTheta₁_def, mul_div_assoc']; dsimp only [S₁]; ring

/-- IPW naive-vs-optimal variance gap under independent Bernoulli randomization in Example EC.4. -/
noncomputable def sutvaIPWNaiveGap {n : ℕ} (π : Fin n → unitInterval)
    (Y₁ Y₀ : Fin n → ℝ) : ℝ :=
  let P := bernoulliDesignMeasure π
  let a₁ := sutvaIPWBasis₁ P bernoulliCoord
  let a₀ := sutvaIPWBasis₀ P bernoulliCoord
  variance (sutvaCV P bernoulliCoord Y₁ Y₀ a₁ a₀
      (sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀)) P -
    variance (sutvaCV P bernoulliCoord Y₁ Y₀ a₁ a₀
      (sutvaOptGamma P bernoulliCoord Y₁ Y₀ a₁ a₀)) P
theorem sutvaIPWNaiveGap_def {n : ℕ} (π : Fin n → unitInterval) (Y₁ Y₀ : Fin n → ℝ) :
    sutvaIPWNaiveGap π Y₁ Y₀ =
      let P := bernoulliDesignMeasure π
      let a₁ := sutvaIPWBasis₁ P bernoulliCoord
      let a₀ := sutvaIPWBasis₀ P bernoulliCoord
      variance (sutvaCV P bernoulliCoord Y₁ Y₀ a₁ a₀
          (sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀)) P -
        variance (sutvaCV P bernoulliCoord Y₁ Y₀ a₁ a₀
          (sutvaOptGamma P bernoulliCoord Y₁ Y₀ a₁ a₀)) P := by
  rfl

/-- Example EC.4 (nonconstant propensities): when `∃ i j, π i ≠ π j`, the IPW Gram determinant is
strictly positive and the naive-vs-optimal variance gap satisfies the exact closed-form identity. -/
theorem exa_naiveBenchmark_ipwBases_of_ne (hn : 0 < n) (π : Fin n → unitInterval)
    (hpi : ∀ i, 0 < (π i : ℝ) ∧ (π i : ℝ) < 1) (hne : ∃ i j : Fin n, π i ≠ π j)
    (Y₁ Y₀ : Fin n → ℝ) :
    let θ₁ := sutvaTheta₁ (fun j ↦ (π j : ℝ)) Y₁
    let θ₀ := sutvaTheta₀ (fun j ↦ (π j : ℝ)) Y₀
    0 < (∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)) *
          (∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))) - (n : ℝ) ^ 2 ∧
      sutvaIPWNaiveGap π Y₁ Y₀ =
      (1 / ((n : ℝ) ^ 2 * ((∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)) *
          (∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))) - (n : ℝ) ^ 2))) *
        ∑ i : Fin n, (Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ)) * θ₁ -
          Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) * θ₀) ^ 2 := by
  intro θ₁ θ₀
  rw [sutvaIPWNaiveGap_def]
  let P := bernoulliDesignMeasure π
  let a₁ := sutvaIPWBasis₁ P bernoulliCoord
  let a₀ := sutvaIPWBasis₀ P bernoulliCoord
  have hpi' : ∀ i, 0 < sutvaPi P bernoulliCoord i ∧ sutvaPi P bernoulliCoord i < 1 :=
    fun i ↦ by simpa [P] using hpi i
  have hdet0 := det_gram_sutvaIPWBasis_nonneg_and_eq_zero_iff π hpi
  have hdet_pos : 0 < (∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)) *
      (∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))) - (n : ℝ) ^ 2 :=
    lt_of_le_of_ne hdet0.1 (Ne.symm (mt hdet0.2.mp
      (by rcases hne with ⟨i, j, hij⟩; exact fun h ↦ hij (h i j))))
  refine ⟨hdet_pos, ?_⟩
  let S₁ := ∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)
  let S₀ := ∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))
  let D := S₁ * S₀ - (n : ℝ) ^ 2
  let G := (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀
  have hgr := gram_and_res_bernoulli_ipw hn π hpi Y₁ Y₀
  have hG00 : G 0 0 = S₁ := hgr.1
  have hG01 : G 0 1 = (n : ℝ) := hgr.2.1
  have hG10 : G 1 0 = (n : ℝ) := hgr.2.2.1
  have hG11 : G 1 1 = S₀ := hgr.2.2.2.1
  have hGres : G.mulVec (sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀) -
      ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord).mulVec
        (sutvaBaselineG P bernoulliCoord Y₁ Y₀) = ![θ₀, θ₁] := hgr.2.2.2.2
  have hD_ne : S₁ * S₀ - (n : ℝ) ^ 2 ≠ 0 := hdet_pos.ne'
  let Ginv : Matrix (Fin 2) (Fin 2) ℝ := D⁻¹ • Matrix.of ![![S₀, -(n : ℝ)], ![-(n : ℝ), S₁]]
  have hGGinv : G * Ginv = 1 := by
    ext r s; revert r s; simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [Ginv, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_neg, Matrix.smul_empty,
        Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero]
    · rw [hG00, hG01]; dsimp only [D]; field_simp [hD_ne]; ring
    · rw [hG00, hG01]; ring
    · rw [hG10, hG11]; ring
    · rw [hG10, hG11]; dsimp only [D]; field_simp [hD_ne]; ring
  have hGinvG : Ginv * G = 1 := by
    ext r s; revert r s; simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [Ginv, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, mul_neg, Matrix.smul_empty,
        Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero]
    · rw [hG00, hG10]; dsimp only [D]; field_simp [hD_ne]; ring
    · rw [hG01, hG11]; ring
    · rw [hG00, hG10]; ring
    · rw [hG01, hG11]; dsimp only [D]; field_simp [hD_ne]; ring
  have hpinv : psdPinv G = Ginv := by
    rw [psdPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    exact ⟨by rw [hGGinv, Matrix.one_mul], by rw [hGinvG, Matrix.one_mul],
      hGGinv ▸ Matrix.isHermitian_one, hGinvG ▸ Matrix.isHermitian_one⟩
  have hdiff : sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀ -
      sutvaOptGamma P bernoulliCoord Y₁ Y₀ a₁ a₀ = Ginv.mulVec ![θ₀, θ₁] := by
    rw [sutvaOptGamma_def]; change _ - (psdPinv G).mulVec _ = _
    rw [hpinv, ← hGres, Matrix.mulVec_sub]
    simp only [Matrix.mulVec_mulVec, hGinvG, Matrix.one_mulVec]
  change variance (sutvaCV P bernoulliCoord Y₁ Y₀ a₁ a₀
      (sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀)) P -
    variance (sutvaCV P bernoulliCoord Y₁ Y₀ a₁ a₀
      (sutvaOptGamma P bernoulliCoord Y₁ Y₀ a₁ a₀)) P = _
  rw [variance_sutvaCV_sub_sutvaOptGamma hn measurable_bernoulliCoord hpi' Y₁ Y₀ a₁ a₀, hdiff,
    Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec, dotProduct_comm]
  have hquad : dotProduct ![θ₀, θ₁] (Ginv.mulVec ![θ₀, θ₁]) =
      D⁻¹ * (S₁ * θ₁ ^ 2 - 2 * (n : ℝ) * θ₁ * θ₀ + S₀ * θ₀ ^ 2) := by
    simp [Ginv, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hsum : ∑ i : Fin n, (Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ)) * θ₁ -
      Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) * θ₀) ^ 2 =
      S₁ * θ₁ ^ 2 - 2 * (n : ℝ) * θ₁ * θ₀ + S₀ * θ₀ ^ 2 := by
    have hterm : ∀ i : Fin n, (Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ)) * θ₁ -
        Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) * θ₀) ^ 2 =
        ((1 - (π i : ℝ)) / (π i : ℝ)) * θ₁ ^ 2 - 2 * θ₁ * θ₀ +
          ((π i : ℝ) / (1 - (π i : ℝ))) * θ₀ ^ 2 := fun i ↦ by
      have ha := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hpi i).2.le) (hpi i).1.le)
      have hb := Real.sq_sqrt (div_nonneg (hpi i).1.le (sub_nonneg.mpr (hpi i).2.le))
      have hab : Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ)) *
          Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg (sub_nonneg.mpr (hpi i).2.le) (hpi i).1.le),
          show (1 - (π i : ℝ)) / (π i : ℝ) * ((π i : ℝ) / (1 - (π i : ℝ))) = 1 by
            field_simp [(hpi i).1.ne', (sub_pos.mpr (hpi i).2).ne'], Real.sqrt_one]
      have hexp : (Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ)) * θ₁ -
          Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) * θ₀) ^ 2 =
          (Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ))) ^ 2 * θ₁ ^ 2 -
          2 * (Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ)) *
            Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ)))) * θ₁ * θ₀ +
          (Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ)))) ^ 2 * θ₀ ^ 2 := by ring
      rw [hexp, ha, hb, hab]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [S₁, S₀]; ring
  rw [hquad, hsum]; dsimp only [D]; field_simp [hD_ne]; ring

/-- Example EC.4 (constant propensities): when `∀ i j, π i = π j`, naive and optimal coefficients
yield identical variance on the IPW bases. -/
theorem exa_naiveBenchmark_ipwBases_of_const_pi (hn : 0 < n) (π : Fin n → unitInterval)
    (hpi : ∀ i, 0 < (π i : ℝ) ∧ (π i : ℝ) < 1) (hconst : ∀ i j : Fin n, π i = π j)
    (Y₁ Y₀ : Fin n → ℝ) : sutvaIPWNaiveGap π Y₁ Y₀ = 0 := by
  rw [sutvaIPWNaiveGap_def]
  let P := bernoulliDesignMeasure π
  let a₁ := sutvaIPWBasis₁ P bernoulliCoord
  let a₀ := sutvaIPWBasis₀ P bernoulliCoord
  have hpi' : ∀ i, 0 < sutvaPi P bernoulliCoord i ∧ sutvaPi P bernoulliCoord i < 1 :=
    fun i ↦ by simpa [P] using hpi i
  have hgr := gram_and_res_bernoulli_ipw hn π hpi Y₁ Y₀
  have hres0 : ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord *
      sutvaBasisMatrix a₁ a₀).mulVec (sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀) =
      ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord).mulVec
        (sutvaBaselineG P bernoulliCoord Y₁ Y₀) := by
    refine sub_eq_zero.mp (hgr.2.2.2.2.trans ?_)
    have hp : ∀ i : Fin n, (π i : ℝ) = (π ⟨0, hn⟩ : ℝ) := fun i ↦ congrArg Subtype.val (hconst i _)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hθ₁ : sutvaTheta₁ (fun j ↦ (π j : ℝ)) Y₁ = 0 := by
      have hc : (1 - (π ⟨0, hn⟩ : ℝ)) / (π ⟨0, hn⟩ : ℝ) ≠ 0 :=
        (div_pos (sub_pos.mpr (hpi ⟨0, hn⟩).2) (hpi ⟨0, hn⟩).1).ne'
      simp only [sutvaTheta₁_def, hp, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_mul_left _ _ hn0, mul_div_cancel_left₀ _ hc, sub_self]
    have hθ₀ : sutvaTheta₀ (fun j ↦ (π j : ℝ)) Y₀ = 0 := by
      have hc : (π ⟨0, hn⟩ : ℝ) / (1 - (π ⟨0, hn⟩ : ℝ)) ≠ 0 :=
        (div_pos (hpi ⟨0, hn⟩).1 (sub_pos.mpr (hpi ⟨0, hn⟩).2)).ne'
      simp only [sutvaTheta₀_def, hp, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_mul_left _ _ hn0, mul_div_cancel_left₀ _ hc, sub_self]
    ext r; fin_cases r <;> simp [hθ₁, hθ₀]
  have hnorm : ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord *
      sutvaBasisMatrix a₁ a₀).mulVec (sutvaOptGamma P bernoulliCoord Y₁ Y₀ a₁ a₀) =
      ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord).mulVec
        (sutvaBaselineG P bernoulliCoord Y₁ Y₀) := by
    have hX : ∀ r : Fin 2, MemLp (if r = 0 then sutvaBasisCV₁ bernoulliCoord a₁
        else sutvaBasisCV₀ bernoulliCoord a₀) 2 P := fun r ↦ by
      fin_cases r
      · rw [sutvaBasisCV₁_def]
        exact (memLp_finsetSum Finset.univ fun i _ ↦
          (memLp_two_boolIndicator measurable_bernoulliCoord i).const_mul _).const_mul _
      · rw [sutvaBasisCV₀_def]
        exact (memLp_finsetSum Finset.univ fun i _ ↦
          (memLp_two_boolNegIndicator measurable_bernoulliCoord i).const_mul _).const_mul _
    have hθ : MemLp (sutvaHT P bernoulliCoord Y₁ Y₀) 2 P := by
      simp_rw [sutvaHT_def, sutvaHT₁_eq, sutvaHT₀_eq, ← div_mul_eq_mul_div]
      exact ((memLp_finsetSum Finset.univ fun i _ ↦
        (memLp_two_boolIndicator measurable_bernoulliCoord i).const_mul _).const_mul _).sub
        ((memLp_finsetSum Finset.univ fun i _ ↦
          (memLp_two_boolNegIndicator measurable_bernoulliCoord i).const_mul _).const_mul _)
    have hcn := covMatrixOfRV_mulVec_optControlVariateCoeff hθ hX
    have hc : (1 / (n : ℝ) ^ 2) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))
    have hopt_eq : optControlVariateCoeff P (sutvaHT P bernoulliCoord Y₁ Y₀)
        (fun r : Fin 2 ↦ if r = 0 then sutvaBasisCV₁ bernoulliCoord a₁
          else sutvaBasisCV₀ bernoulliCoord a₀) =
        sutvaOptGamma P bernoulliCoord Y₁ Y₀ a₁ a₀ := by
      rw [optControlVariateCoeff_def, covMatrixOfRV_sutvaBasisCV measurable_bernoulliCoord a₁ a₀,
        covariance_sutvaHT_sutvaBasisCV measurable_bernoulliCoord hpi' Y₁ Y₀ a₁ a₀,
        show psdPinv ((1 / (n : ℝ) ^ 2) • ((sutvaBasisMatrix a₁ a₀)ᵀ *
            sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀)) =
          (1 / (n : ℝ) ^ 2)⁻¹ • psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ *
            sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀) by
          rw [psdPinv_def, psdPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse,
            Matrix.isMoorePenroseInverse_iff]
          have h1 : ((1 / (n : ℝ) ^ 2) • ((sutvaBasisMatrix a₁ a₀)ᵀ *
              sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀)) *
              ((1 / (n : ℝ) ^ 2)⁻¹ • ((sutvaBasisMatrix a₁ a₀)ᵀ *
              sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀).pinv) =
              ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord *
              sutvaBasisMatrix a₁ a₀) * ((sutvaBasisMatrix a₁ a₀)ᵀ *
              sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀).pinv := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
          have h2 : ((1 / (n : ℝ) ^ 2)⁻¹ • ((sutvaBasisMatrix a₁ a₀)ᵀ *
              sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀).pinv) *
              ((1 / (n : ℝ) ^ 2) • ((sutvaBasisMatrix a₁ a₀)ᵀ *
              sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀)) =
              ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord *
              sutvaBasisMatrix a₁ a₀).pinv * ((sutvaBasisMatrix a₁ a₀)ᵀ *
              sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
          exact ⟨by rw [h1, Matrix.mul_smul, Matrix.mul_pinv_mul_self],
            by rw [h2, Matrix.mul_smul, Matrix.pinv_mul_self_mul_pinv],
            h1 ▸ Matrix.isHermitian_mul_pinv _, h2 ▸ Matrix.isHermitian_pinv_mul _⟩,
        Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        sutvaOptGamma_def]
    rw [covMatrixOfRV_sutvaBasisCV measurable_bernoulliCoord a₁ a₀, hopt_eq,
      covariance_sutvaHT_sutvaBasisCV measurable_bernoulliCoord hpi' Y₁ Y₀ a₁ a₀,
      Matrix.smul_mulVec] at hcn
    exact smul_right_injective (Fin 2 → ℝ) hc hcn
  change variance (sutvaCV P bernoulliCoord Y₁ Y₀ a₁ a₀
      (sutvaNaiveGamma P bernoulliCoord Y₁ Y₀ a₁ a₀)) P -
    variance (sutvaCV P bernoulliCoord Y₁ Y₀ a₁ a₀
      (sutvaOptGamma P bernoulliCoord Y₁ Y₀ a₁ a₀)) P = 0
  rw [variance_sutvaCV_sub_sutvaOptGamma hn measurable_bernoulliCoord hpi' Y₁ Y₀ a₁ a₀,
    Matrix.mulVec_sub, hres0, hnorm, sub_self, dotProduct_zero, mul_zero]

/-- Exact zero-gap characterization for Example EC.4 (all `n > 0`): the IPW naive-vs-optimal
variance gap vanishes iff `π` is constant or `Θ(1) = Θ(0) = 0` (which is implied by, but for
`n ≥ 3` strictly weaker than, constant outcomes). -/
theorem exa_naiveBenchmark_ipwBases_eq_zero_iff (hn : 0 < n) (π : Fin n → unitInterval)
    (hpi : ∀ i, 0 < (π i : ℝ) ∧ (π i : ℝ) < 1) (Y₁ Y₀ : Fin n → ℝ) :
    (sutvaIPWNaiveGap π Y₁ Y₀ = 0 ↔
      (∀ i j : Fin n, π i = π j) ∨
        (sutvaTheta₁ (fun j ↦ (π j : ℝ)) Y₁ = 0 ∧ sutvaTheta₀ (fun j ↦ (π j : ℝ)) Y₀ = 0)) ∧
      ((∀ i j : Fin n, Y₁ i = Y₁ j) ∧ (∀ i j : Fin n, Y₀ i = Y₀ j) →
        sutvaTheta₁ (fun j ↦ (π j : ℝ)) Y₁ = 0 ∧ sutvaTheta₀ (fun j ↦ (π j : ℝ)) Y₀ = 0) := by
  refine ⟨?_, ?_⟩
  · by_cases hconst : ∀ i j : Fin n, π i = π j
    · rw [iff_true_intro (Or.inl hconst), iff_true]
      exact exa_naiveBenchmark_ipwBases_of_const_pi hn π hpi hconst Y₁ Y₀
    · have hne : ∃ i j : Fin n, π i ≠ π j := by
        by_contra h; push Not at h; exact hconst h
      have hgap := exa_naiveBenchmark_ipwBases_of_ne hn π hpi hne Y₁ Y₀
      dsimp only at hgap; rw [hgap.2, or_iff_right hconst]
      have hfac : 0 < 1 / ((n : ℝ) ^ 2 * ((∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ)) *
          (∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ))) - (n : ℝ) ^ 2)) :=
        one_div_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr hn) 2) hgap.1)
      rw [mul_eq_zero, or_iff_right hfac.ne',
        Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
      constructor
      · intro h0; rcases hne with ⟨i, j, hij⟩
        have hi := sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))
        have hj := sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 j (Finset.mem_univ j)))
        have hi' : (1 - (π i : ℝ)) * sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ =
            (π i : ℝ) * sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ := by
          have hb := Real.sq_sqrt (div_nonneg (hpi i).1.le (sub_nonneg.mpr (hpi i).2.le))
          have hm := congrArg (Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) * ·) hi
          have hab : Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) *
              Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ)) = 1 := by
            rw [← Real.sqrt_mul (div_nonneg (hpi i).1.le (sub_nonneg.mpr (hpi i).2.le)),
              show (π i : ℝ) / (1 - (π i : ℝ)) * ((1 - (π i : ℝ)) / (π i : ℝ)) = 1 by
                field_simp [(hpi i).1.ne', (sub_pos.mpr (hpi i).2).ne'], Real.sqrt_one]
          have h1 : sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ =
              ((π i : ℝ) / (1 - (π i : ℝ))) * sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ := by
            calc sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁
              _ = (Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) *
                    Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ))) *
                    sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ := by rw [hab, one_mul]
              _ = Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) *
                    (Real.sqrt ((1 - (π i : ℝ)) / (π i : ℝ)) *
                    sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁) := by ring
              _ = Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) *
                    (Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ))) *
                    sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀) := hm
              _ = (Real.sqrt ((π i : ℝ) / (1 - (π i : ℝ)))) ^ 2 *
                    sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ := by ring
              _ = ((π i : ℝ) / (1 - (π i : ℝ))) * sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ := by rw [hb]
          field_simp [(sub_pos.mpr (hpi i).2).ne'] at h1; linarith
        have hj' : (1 - (π j : ℝ)) * sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ =
            (π j : ℝ) * sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ := by
          have hb := Real.sq_sqrt (div_nonneg (hpi j).1.le (sub_nonneg.mpr (hpi j).2.le))
          have hm := congrArg (Real.sqrt ((π j : ℝ) / (1 - (π j : ℝ))) * ·) hj
          have hab : Real.sqrt ((π j : ℝ) / (1 - (π j : ℝ))) *
              Real.sqrt ((1 - (π j : ℝ)) / (π j : ℝ)) = 1 := by
            rw [← Real.sqrt_mul (div_nonneg (hpi j).1.le (sub_nonneg.mpr (hpi j).2.le)),
              show (π j : ℝ) / (1 - (π j : ℝ)) * ((1 - (π j : ℝ)) / (π j : ℝ)) = 1 by
                field_simp [(hpi j).1.ne', (sub_pos.mpr (hpi j).2).ne'], Real.sqrt_one]
          have h1 : sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ =
              ((π j : ℝ) / (1 - (π j : ℝ))) * sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ := by
            calc sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁
              _ = (Real.sqrt ((π j : ℝ) / (1 - (π j : ℝ))) *
                    Real.sqrt ((1 - (π j : ℝ)) / (π j : ℝ))) *
                    sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ := by rw [hab, one_mul]
              _ = Real.sqrt ((π j : ℝ) / (1 - (π j : ℝ))) *
                    (Real.sqrt ((1 - (π j : ℝ)) / (π j : ℝ)) *
                    sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁) := by ring
              _ = Real.sqrt ((π j : ℝ) / (1 - (π j : ℝ))) *
                    (Real.sqrt ((π j : ℝ) / (1 - (π j : ℝ))) *
                    sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀) := hm
              _ = (Real.sqrt ((π j : ℝ) / (1 - (π j : ℝ)))) ^ 2 *
                    sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ := by ring
              _ = ((π j : ℝ) / (1 - (π j : ℝ))) * sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ := by rw [hb]
          field_simp [(sub_pos.mpr (hpi j).2).ne'] at h1; linarith
        have hdiff : ((π i : ℝ) - (π j : ℝ)) *
            (sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ + sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀) = 0 := by
          linarith
        have hpne : (π i : ℝ) - (π j : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hij)
        have hsum0 : sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ + sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀ = 0 :=
          (mul_eq_zero.mp hdiff).resolve_left hpne
        have hj'' : (π j : ℝ) * (sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ +
            sutvaTheta₀ (fun k ↦ (π k : ℝ)) Y₀) = 0 := by rw [hsum0, mul_zero]
        have h1z : sutvaTheta₁ (fun k ↦ (π k : ℝ)) Y₁ = 0 := by linarith [hj', hj'']
        exact ⟨h1z, by linarith [hsum0, h1z]⟩
      · rintro ⟨h1, h0⟩ i _; simp [h1, h0]
  · rintro ⟨hc1, hc0⟩
    have hS1 : 0 < ∑ i : Fin n, (1 - (π i : ℝ)) / (π i : ℝ) :=
      Finset.sum_pos (fun i _ ↦ div_pos (sub_pos.mpr (hpi i).2) (hpi i).1)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hS0 : 0 < ∑ i : Fin n, (π i : ℝ) / (1 - (π i : ℝ)) :=
      Finset.sum_pos (fun i _ ↦ div_pos (hpi i).1 (sub_pos.mpr (hpi i).2))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hc1' : ∀ i : Fin n, Y₁ i = Y₁ ⟨0, hn⟩ := fun i ↦ hc1 i _
    have hc0' : ∀ i : Fin n, Y₀ i = Y₀ ⟨0, hn⟩ := fun i ↦ hc0 i _
    constructor
    · simp_rw [sutvaTheta₁_def, hc1', ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hS1.ne']; ring
    · simp_rw [sutvaTheta₀_def, hc0', ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hS0.ne']; ring

/-- For $n = 2$, the zero-gap condition of Example EC.4 coincides exactly with constant $\pi$ or
constant $(Y_1, Y_0)$. -/
theorem exa_naiveBenchmark_ipwBases_eq_zero_iff_two (π : Fin 2 → unitInterval)
    (hpi : ∀ i, 0 < (π i : ℝ) ∧ (π i : ℝ) < 1) (Y₁ Y₀ : Fin 2 → ℝ) :
    sutvaIPWNaiveGap π Y₁ Y₀ = 0 ↔
      (∀ i j : Fin 2, π i = π j) ∨
        ((∀ i j : Fin 2, Y₁ i = Y₁ j) ∧ (∀ i j : Fin 2, Y₀ i = Y₀ j)) := by
  have heq := exa_naiveBenchmark_ipwBases_eq_zero_iff (by decide : 0 < 2) π hpi Y₁ Y₀
  rw [heq.1]
  refine ⟨?_, fun h ↦ h.imp_right heq.2⟩
  rintro (hc | ⟨h1, h0⟩)
  · exact Or.inl hc
  · by_cases hp : π 0 = π 1
    · exact Or.inl fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hp]
    · right
      have hpne : (π 0 : ℝ) ≠ (π 1 : ℝ) := Subtype.coe_ne_coe.mpr hp
      have hS1 : (1 - (π 0 : ℝ)) / (π 0 : ℝ) + (1 - (π 1 : ℝ)) / (π 1 : ℝ) ≠ 0 :=
        (add_pos (div_pos (sub_pos.mpr (hpi 0).2) (hpi 0).1)
          (div_pos (sub_pos.mpr (hpi 1).2) (hpi 1).1)).ne'
      have hS0 : (π 0 : ℝ) / (1 - (π 0 : ℝ)) + (π 1 : ℝ) / (1 - (π 1 : ℝ)) ≠ 0 :=
        (add_pos (div_pos (hpi 0).1 (sub_pos.mpr (hpi 0).2))
          (div_pos (hpi 1).1 (sub_pos.mpr (hpi 1).2))).ne'
      simp only [sutvaTheta₁_def, sutvaTheta₀_def, Fin.sum_univ_two, Nat.cast_ofNat] at h1 h0
      have hy1 : Y₁ 0 = Y₁ 1 := by
        have h1' : ((1 - (π 0 : ℝ)) / (π 0 : ℝ) - (1 - (π 1 : ℝ)) / (π 1 : ℝ)) *
            (Y₁ 0 - Y₁ 1) = 0 := by
          have hmul := congrArg (· * ((1 - (π 0 : ℝ)) / (π 0 : ℝ) +
            (1 - (π 1 : ℝ)) / (π 1 : ℝ))) h1
          simp only [zero_mul, sub_mul, div_mul_cancel₀ _ hS1] at hmul
          linarith
        have hw : (1 - (π 0 : ℝ)) / (π 0 : ℝ) - (1 - (π 1 : ℝ)) / (π 1 : ℝ) ≠ 0 := by
          intro hz; field_simp [(hpi 0).1.ne', (hpi 1).1.ne'] at hz; exact hpne (by linarith)
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hw)
      have hy0 : Y₀ 0 = Y₀ 1 := by
        have h0' : ((π 0 : ℝ) / (1 - (π 0 : ℝ)) - (π 1 : ℝ) / (1 - (π 1 : ℝ))) *
            (Y₀ 0 - Y₀ 1) = 0 := by
          have hmul := congrArg (· * ((π 0 : ℝ) / (1 - (π 0 : ℝ)) +
            (π 1 : ℝ) / (1 - (π 1 : ℝ)))) h0
          simp only [zero_mul, sub_mul, div_mul_cancel₀ _ hS0] at hmul
          linarith
        have hw : (π 0 : ℝ) / (1 - (π 0 : ℝ)) - (π 1 : ℝ) / (1 - (π 1 : ℝ)) ≠ 0 := by
          intro hz; field_simp [(sub_pos.mpr (hpi 0).2).ne', (sub_pos.mpr (hpi 1).2).ne'] at hz
          exact hpne (by linarith)
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left hw)
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hy1],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hy0]⟩

/-- Compiling counterexample to the stated `n ≥ 3` equality condition of Example EC.4:
on `Fin 3` with `π = ![1/4, 1/2, 1/2]` and `Y₁ = Y₀ = ![0, 1, -1]`, both `π` and `(Y₁, Y₀)` are
nonconstant yet `Θ(1) = Θ(0) = 0` so the naive-vs-optimal variance gap is `0`. -/
theorem exists_ipwNaiveGap_zero_nonconst_pi_and_outcomes :
    ∃ (π : Fin 3 → unitInterval) (Y₁ Y₀ : Fin 3 → ℝ),
      IsSUTVADesign (bernoulliDesignMeasure π) bernoulliCoord (fun i ↦ {i}) (1 / 4) 1 0 0 ∧
      π 0 ≠ π 1 ∧ Y₁ 1 ≠ Y₁ 2 ∧ Y₀ 1 ≠ Y₀ 2 ∧
      sutvaIPWNaiveGap π Y₁ Y₀ = 0 := by
  let π : Fin 3 → unitInterval :=
    ![⟨1 / 4, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
  let Y₁ : Fin 3 → ℝ := ![0, 1, -1]
  have hpi : ∀ i : Fin 3, 0 < (π i : ℝ) ∧ (π i : ℝ) < 1 := fun i ↦ by
    fin_cases i <;> simp [π] <;> norm_num
  have hdes : IsSUTVADesign (bernoulliDesignMeasure π) bernoulliCoord (fun i ↦ {i}) (1 / 4) 1 0 0 :=
    isSUTVADesign_bernoulliDesignMeasure π (by norm_num)
      (fun i ↦ by fin_cases i <;> simp [π] <;> norm_num)
      (fun i ↦ by fin_cases i <;> simp [π] <;> norm_num) le_rfl zero_lt_one le_rfl zero_lt_one
  refine ⟨π, Y₁, Y₁, hdes, by intro h; have := congrArg Subtype.val h; norm_num [π] at this,
    by norm_num [Y₁], by norm_num [Y₁], ?_⟩
  rw [(exa_naiveBenchmark_ipwBases_eq_zero_iff (by decide : 0 < 3) π hpi Y₁ Y₁).1]
  right; constructor
  · simp [sutvaTheta₁_def, Fin.sum_univ_three, π, Y₁]
  · simp [sutvaTheta₀_def, Fin.sum_univ_three, π, Y₁]

/-- Treatment-arm Horvitz–Thompson sample-size normalization $\widehat{1}(1)$. -/
noncomputable def sutvaHatOne₁ (P : Measure Ω) (W : Fin n → Ω → Bool) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator W i ω / sutvaPi P W i
theorem sutvaHatOne₁_def (P : Measure Ω) (W : Fin n → Ω → Bool) :
    sutvaHatOne₁ P W =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator W i ω / sutvaPi P W i := by rfl
@[simp, grind =] theorem sutvaHatOne₁_apply (P : Measure Ω) (W : Fin n → Ω → Bool) (ω : Ω) :
    sutvaHatOne₁ P W ω = (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator W i ω / sutvaPi P W i := by rfl

/-- Control-arm Horvitz–Thompson sample-size normalization $\widehat{1}(0)$. -/
noncomputable def sutvaHatOne₀ (P : Measure Ω) (W : Fin n → Ω → Bool) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, boolNegIndicator W i ω / (1 - sutvaPi P W i)
theorem sutvaHatOne₀_def (P : Measure Ω) (W : Fin n → Ω → Bool) : sutvaHatOne₀ P W =
    fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, boolNegIndicator W i ω / (1 - sutvaPi P W i) := by rfl
@[simp, grind =] theorem sutvaHatOne₀_apply (P : Measure Ω) (W : Fin n → Ω → Bool) (ω : Ω) :
    sutvaHatOne₀ P W ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, boolNegIndicator W i ω / (1 - sutvaPi P W i) := by rfl

/-- SUTVA Hajek average-treatment-effect estimator
$\widehat{\tau}^{\mathrm{Hajek}} = \widehat{\mu}^{\mathrm{HT}}(1) / \widehat{1}(1) -
\widehat{\mu}^{\mathrm{HT}}(0) / \widehat{1}(0)$. -/
noncomputable def sutvaHajek (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ : Fin n → ℝ) (ω : Ω) : ℝ :=
  sutvaHT₁ P W Y₁ Y₀ ω / sutvaHatOne₁ P W ω - sutvaHT₀ P W Y₁ Y₀ ω / sutvaHatOne₀ P W ω
theorem sutvaHajek_def (P : Measure Ω) (W : Fin n → Ω → Bool) (Y₁ Y₀ : Fin n → ℝ) :
    sutvaHajek P W Y₁ Y₀ = fun ω ↦
      sutvaHT₁ P W Y₁ Y₀ ω / sutvaHatOne₁ P W ω - sutvaHT₀ P W Y₁ Y₀ ω / sutvaHatOne₀ P W ω := by
  rfl
@[simp, grind =] theorem sutvaHajek_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ : Fin n → ℝ) (ω : Ω) :
    sutvaHajek P W Y₁ Y₀ ω =
      sutvaHT₁ P W Y₁ Y₀ ω / sutvaHatOne₁ P W ω - sutvaHT₀ P W Y₁ Y₀ ω / sutvaHatOne₀ P W ω := by
  rfl

/-- First-order Taylor approximation to `sutvaHajek` around $\widehat{1}(1) = 1$ and
$\widehat{1}(0) = 1$. -/
noncomputable def sutvaHajekFirstOrder (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ : Fin n → ℝ) (ω : Ω) : ℝ :=
  sutvaHT P W Y₁ Y₀ ω - sutvaHT₁ P W Y₁ Y₀ ω * (sutvaHatOne₁ P W ω - 1) +
    sutvaHT₀ P W Y₁ Y₀ ω * (sutvaHatOne₀ P W ω - 1)
theorem sutvaHajekFirstOrder_def (P : Measure Ω) (W : Fin n → Ω → Bool) (Y₁ Y₀ : Fin n → ℝ) :
    sutvaHajekFirstOrder P W Y₁ Y₀ = fun ω ↦
      sutvaHT P W Y₁ Y₀ ω - sutvaHT₁ P W Y₁ Y₀ ω * (sutvaHatOne₁ P W ω - 1) +
        sutvaHT₀ P W Y₁ Y₀ ω * (sutvaHatOne₀ P W ω - 1) := by rfl
@[simp, grind =] theorem sutvaHajekFirstOrder_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ : Fin n → ℝ) (ω : Ω) :
    sutvaHajekFirstOrder P W Y₁ Y₀ ω =
      sutvaHT P W Y₁ Y₀ ω - sutvaHT₁ P W Y₁ Y₀ ω * (sutvaHatOne₁ P W ω - 1) +
        sutvaHT₀ P W Y₁ Y₀ ω * (sutvaHatOne₀ P W ω - 1) := by rfl

/-- Horvitz–Thompson plug-in estimator $\widehat{\gamma}^{\mathrm{Naive}}$ for naive arm-wise
control-variate coefficients. -/
noncomputable def sutvaNaiveGammaHat (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) (ω : Ω) : Fin 2 → ℝ := fun r ↦
  if r = 0 then
    dotProduct (fun i ↦ sutvaObs W Y₁ Y₀ i ω * boolIndicator W i ω / (sutvaPi P W i) ^ 2)
      ((sutvaCovMatrix P W).mulVec a₁) / dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁)
  else
    -dotProduct (fun i ↦ sutvaObs W Y₁ Y₀ i ω * boolNegIndicator W i ω / (1 - sutvaPi P W i) ^ 2)
      ((sutvaCovMatrix P W).mulVec a₀) / dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀)
theorem sutvaNaiveGammaHat_def (P : Measure Ω) (W : Fin n → Ω → Bool) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ)
    (ω : Ω) : sutvaNaiveGammaHat P W Y₁ Y₀ a₁ a₀ ω = fun r ↦
  if r = 0 then
    dotProduct (fun i ↦ sutvaObs W Y₁ Y₀ i ω * boolIndicator W i ω / (sutvaPi P W i) ^ 2)
      ((sutvaCovMatrix P W).mulVec a₁) / dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁)
  else
    -dotProduct (fun i ↦ sutvaObs W Y₁ Y₀ i ω * boolNegIndicator W i ω / (1 - sutvaPi P W i) ^ 2)
      ((sutvaCovMatrix P W).mulVec a₀) / dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) := by rfl
@[simp, grind =] theorem sutvaNaiveGammaHat_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) (ω : Ω) (r : Fin 2) : sutvaNaiveGammaHat P W Y₁ Y₀ a₁ a₀ ω r =
  if r = 0 then
    dotProduct (fun i ↦ sutvaObs W Y₁ Y₀ i ω * boolIndicator W i ω / (sutvaPi P W i) ^ 2)
      ((sutvaCovMatrix P W).mulVec a₁) / dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁)
  else
    -dotProduct (fun i ↦ sutvaObs W Y₁ Y₀ i ω * boolNegIndicator W i ω / (1 - sutvaPi P W i) ^ 2)
      ((sutvaCovMatrix P W).mulVec a₀) / dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) := by rfl

/-- On IPW bases `(sutvaIPWBasis₁, sutvaIPWBasis₀)`, `sutvaCV` simplifies to the Hajek-style
linear correction with `sutvaHatOne₁ - 1` and `sutvaHatOne₀ - 1`. -/
theorem sutvaCV_sutvaIPWBasis_eq {P : Measure Ω} {W : Fin n → Ω → Bool} (hn : 0 < n)
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ : Fin n → ℝ)
    (γ : Fin 2 → ℝ) (ω : Ω) :
    sutvaCV P W Y₁ Y₀ (sutvaIPWBasis₁ P W) (sutvaIPWBasis₀ P W) γ ω =
      sutvaHT P W Y₁ Y₀ ω - γ 0 * (sutvaHatOne₁ P W ω - 1) +
        γ 1 * (sutvaHatOne₀ P W ω - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : sutvaBasisCV₁ W (sutvaIPWBasis₁ P W) ω = sutvaHatOne₁ P W ω := by
    simp only [sutvaBasisCV₁_apply, sutvaHatOne₁_apply, sutvaIPWBasis₁_apply]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h0 : sutvaBasisCV₀ W (sutvaIPWBasis₀ P W) ω = -sutvaHatOne₀ P W ω := by
    simp only [sutvaBasisCV₀_apply, sutvaHatOne₀_apply, sutvaIPWBasis₀_apply, ← mul_neg,
      ← Finset.sum_neg_distrib]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have he1 : (1 / (n : ℝ)) * ∑ i : Fin n, sutvaIPWBasis₁ P W i * sutvaPi P W i = 1 := by
    rw [show ∑ i : Fin n, sutvaIPWBasis₁ P W i * sutvaPi P W i = ∑ _i : Fin n, (1 : ℝ) from
      Finset.sum_congr rfl fun i _ ↦ by simp [(hpi i).1.ne']]; simp [hn0]
  have he0 : (1 / (n : ℝ)) * ∑ i : Fin n, sutvaIPWBasis₀ P W i * (1 - sutvaPi P W i) = -1 := by
    rw [show ∑ i : Fin n, sutvaIPWBasis₀ P W i * (1 - sutvaPi P W i) = ∑ _i : Fin n, (-1 : ℝ) from
      Finset.sum_congr rfl fun i _ ↦ by simp [(sub_pos.mpr (hpi i).2).ne']]; simp [hn0]
  rw [sutvaCV_apply, h1, h0, he1, he0]; ring

/-- Under a constant-propensity Bernoulli experiment ($p \in (0, 1)$), the HT plug-in naive
coefficients on IPW bases equal `![sutvaHT₁, sutvaHT₀]`. -/
theorem sutvaNaiveGammaHat_bernoulli_const_eq (hn : 0 < n) (p : unitInterval)
    (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1) (Y₁ Y₀ : Fin n → ℝ) (ω : Fin n → Bool) :
    let P := bernoulliDesignMeasure (fun _ : Fin n ↦ p)
    sutvaNaiveGammaHat P bernoulliCoord Y₁ Y₀ (sutvaIPWBasis₁ P bernoulliCoord)
        (sutvaIPWBasis₀ P bernoulliCoord) ω =
      ![sutvaHT₁ P bernoulliCoord Y₁ Y₀ ω, sutvaHT₀ P bernoulliCoord Y₁ Y₀ ω] := by
  intro P
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp0 : (p : ℝ) ≠ 0 := hp.1.ne'; have h1p : 1 - (p : ℝ) ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hS := sutvaCovMatrix_bernoulliDesignMeasure (fun _ : Fin n ↦ p)
  have hSa1 : ∀ i : Fin n,
      ((sutvaCovMatrix P bernoulliCoord).mulVec (sutvaIPWBasis₁ P bernoulliCoord)) i =
        1 - (p : ℝ) := fun i ↦ by
    rw [show P = bernoulliDesignMeasure (fun _ : Fin n ↦ p) from rfl, hS, Matrix.mulVec_diagonal,
      sutvaIPWBasis₁_apply, sutvaPi_bernoulliDesignMeasure]
    field_simp [hp0]
  have hSa0 : ∀ i : Fin n,
      ((sutvaCovMatrix P bernoulliCoord).mulVec (sutvaIPWBasis₀ P bernoulliCoord)) i =
        -(p : ℝ) := fun i ↦ by
    rw [show P = bernoulliDesignMeasure (fun _ : Fin n ↦ p) from rfl, hS, Matrix.mulVec_diagonal,
      sutvaIPWBasis₀_apply, sutvaPi_bernoulliDesignMeasure]
    field_simp [h1p]
  have hpi_eq : ∀ i, sutvaPi P bernoulliCoord i = (p : ℝ) := fun i ↦ by
    simp only [P, sutvaPi_bernoulliDesignMeasure]
  ext r; fin_cases r
  · change (dotProduct (fun i ↦ sutvaObs bernoulliCoord Y₁ Y₀ i ω *
        boolIndicator bernoulliCoord i ω / (sutvaPi P bernoulliCoord i) ^ 2)
      ((sutvaCovMatrix P bernoulliCoord).mulVec (sutvaIPWBasis₁ P bernoulliCoord)) /
      dotProduct (sutvaIPWBasis₁ P bernoulliCoord)
        ((sutvaCovMatrix P bernoulliCoord).mulVec (sutvaIPWBasis₁ P bernoulliCoord))) =
      sutvaHT₁ P bernoulliCoord Y₁ Y₀ ω
    simp_rw [dotProduct, hSa1, sutvaIPWBasis₁_apply, sutvaHT₁_apply, hpi_eq]
    have hden : ∑ _i : Fin n, 1 / (p : ℝ) * (1 - (p : ℝ)) =
        (n : ℝ) * ((1 - (p : ℝ)) / (p : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnum : ∑ i : Fin n, sutvaObs bernoulliCoord Y₁ Y₀ i ω * boolIndicator bernoulliCoord i ω /
          (p : ℝ) ^ 2 * (1 - (p : ℝ)) =
        ((1 - (p : ℝ)) / (p : ℝ)) * ∑ i : Fin n, sutvaObs bernoulliCoord Y₁ Y₀ i ω *
          boolIndicator bernoulliCoord i ω / (p : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hp0]
    rw [hden, hnum]; field_simp [hn0, hp0, h1p]
  · change (-dotProduct (fun i ↦ sutvaObs bernoulliCoord Y₁ Y₀ i ω *
        boolNegIndicator bernoulliCoord i ω / (1 - sutvaPi P bernoulliCoord i) ^ 2)
      ((sutvaCovMatrix P bernoulliCoord).mulVec (sutvaIPWBasis₀ P bernoulliCoord)) /
      dotProduct (sutvaIPWBasis₀ P bernoulliCoord)
        ((sutvaCovMatrix P bernoulliCoord).mulVec (sutvaIPWBasis₀ P bernoulliCoord))) =
      sutvaHT₀ P bernoulliCoord Y₁ Y₀ ω
    simp_rw [dotProduct, hSa0, sutvaIPWBasis₀_apply, sutvaHT₀_apply, hpi_eq]
    have hden : ∑ _i : Fin n, -1 / (1 - (p : ℝ)) * -(p : ℝ) =
        (n : ℝ) * ((p : ℝ) / (1 - (p : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnum : -∑ i : Fin n, sutvaObs bernoulliCoord Y₁ Y₀ i ω *
          boolNegIndicator bernoulliCoord i ω / (1 - (p : ℝ)) ^ 2 * -(p : ℝ) =
        ((p : ℝ) / (1 - (p : ℝ))) * ∑ i : Fin n, sutvaObs bernoulliCoord Y₁ Y₀ i ω *
          boolNegIndicator bernoulliCoord i ω / (1 - (p : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [h1p]
    rw [hden, hnum]; field_simp [hn0, hp0, h1p]

/-- Under a constant-propensity Bernoulli experiment, the IPW control-variate estimator with naive
HT plug-in coefficients coincides identically with `sutvaHajekFirstOrder`. -/
theorem sutvaCV_sutvaNaiveGammaHat_bernoulli_const_eq_sutvaHajekFirstOrder (hn : 0 < n)
    (p : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1) (Y₁ Y₀ : Fin n → ℝ) (ω : Fin n → Bool) :
    let P := bernoulliDesignMeasure (fun _ : Fin n ↦ p)
    sutvaCV P bernoulliCoord Y₁ Y₀ (sutvaIPWBasis₁ P bernoulliCoord)
        (sutvaIPWBasis₀ P bernoulliCoord)
        (sutvaNaiveGammaHat P bernoulliCoord Y₁ Y₀ (sutvaIPWBasis₁ P bernoulliCoord)
          (sutvaIPWBasis₀ P bernoulliCoord) ω) ω =
      sutvaHajekFirstOrder P bernoulliCoord Y₁ Y₀ ω := by
  intro P
  rw [sutvaCV_sutvaIPWBasis_eq hn (fun _ ↦ by simpa [P] using hp),
    sutvaNaiveGammaHat_bernoulli_const_eq hn p hp, sutvaHajekFirstOrder_apply]
  rfl

/-- Exact second-order remainder between `sutvaHajek` and `sutvaHajekFirstOrder`. -/
theorem sutvaHajek_sub_sutvaHajekFirstOrder (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ : Fin n → ℝ) (ω : Ω)
    (h1 : sutvaHatOne₁ P W ω ≠ 0) (h0 : sutvaHatOne₀ P W ω ≠ 0) :
    sutvaHajek P W Y₁ Y₀ ω - sutvaHajekFirstOrder P W Y₁ Y₀ ω =
      sutvaHT₁ P W Y₁ Y₀ ω * (sutvaHatOne₁ P W ω - 1) ^ 2 / sutvaHatOne₁ P W ω -
        sutvaHT₀ P W Y₁ Y₀ ω * (sutvaHatOne₀ P W ω - 1) ^ 2 / sutvaHatOne₀ P W ω := by
  rw [sutvaHajek_apply, sutvaHajekFirstOrder_apply, sutvaHT_apply]; field_simp [h1, h0]; ring

end NaiveAndHajek

end Papers.arxiv_2608_15333
