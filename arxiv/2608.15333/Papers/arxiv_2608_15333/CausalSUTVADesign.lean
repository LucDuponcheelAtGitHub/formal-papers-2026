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

public import Papers.arxiv_2608_15333.BernoulliDesign
public import Papers.arxiv_2608_15333.ControlVariateAsymptotics

/-!
# Experimental Design and Control Variate Estimators for Causal Inference under SUTVA

Finite-population causal inference under SUTVA, Horvitz–Thompson and two-basis control variate
estimators for the average treatment effect, Moore–Penrose variance-minimizing coefficients,
plug-in estimation, optimal-coefficient growth bounds, consistency, first-order variance
equivalence, and Studentized asymptotic normality from Section EC.1 of Jinglong Zhao, *"Optimal
Control Variates for Survey Sampling and Causal Inference"* (`arXiv:2608.15333v2`), under standard
Lean axioms.

## Main declarations & source correspondence (`main.tex`)

- Sec. EC.1.1, Asp. EC.1, Ex. EC.1: `sutvaObs`, `sutvaATE`, `sutvaPi`, `sutvaPi₁`, `sutvaPi₀`,
  `sutvaCovMatrix`, `IsSUTVADesign`, `isSUTVADesign_bernoulliDesignMeasure`.
- Sec. EC.1.2 & Lem. EC.1:
  `sutvaHT₁`, `sutvaHT₀`, `sutvaHT`, `sutvaBaselineG`, `sutvaBasisCV₁`, `sutvaBasisCV₀`,
  `sutvaBasisMatrix`, `sutvaCV`, `sutvaOptGamma`, `variance_sutvaCV_sutvaOptGamma_le`,
  `variance_sutvaCV_sutvaOptGamma_eq`.
- Sec. EC.1.3, Asp. EC.2,
  Lem. EC.8, & Thm. EC.1:
  `sutvaGHat`, `sutvaGammaHat`, `sutvaPlugInCV`, `IsSUTVARegularBases`, `abs_sutvaOptGamma_le`,
  `tendsto_sutvaPlugInCV_consistency`, `tendsto_sutvaPlugInCV_variance_sub`,
  `tendstoInDistribution_sutvaPlugInCV_studentized`.
- Formalization notes (`Papers/arxiv_2608_15333/README.md`, `## Formalization Notes`):
  Claim 3 of Theorem EC.1 invokes Lemma EC.2 via
  `HasDependencyNeighborhoods`.
-/

public section

namespace Papers.arxiv_2608_15333

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Experimental Design under SUTVA (Section EC.1.1, Assumption EC.1, Example EC.1) -/

section ExperimentalDesign
variable {Ω : Type*} {n : ℕ}

/-- Observed outcome $Y_i = Y_i(1)$ if $W_i(\omega) = \mathrm{true}$ and $Y_i(0)$ otherwise. -/
def sutvaObs (W : Fin n → Ω → Bool) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  if W i ω then Y₁ i else Y₀ i
theorem sutvaObs_def (W : Fin n → Ω → Bool) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n) :
    sutvaObs W Y₁ Y₀ i = fun ω ↦ if W i ω then Y₁ i else Y₀ i := by rfl
@[simp, grind =] theorem sutvaObs_apply (W : Fin n → Ω → Bool) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n)
    (ω : Ω) : sutvaObs W Y₁ Y₀ i ω = if W i ω then Y₁ i else Y₀ i := by rfl
/-- Multiplying `sutvaObs` by the treatment indicator selects `Y₁ i`. -/
theorem sutvaObs_mul_boolIndicator (W : Fin n → Ω → Bool) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n)
    (ω : Ω) : sutvaObs W Y₁ Y₀ i ω * boolIndicator W i ω = Y₁ i * boolIndicator W i ω := by
  by_cases h : W i ω = true <;> simp [h]
/-- Multiplying `sutvaObs` by the control indicator selects `Y₀ i`. -/
theorem sutvaObs_mul_boolNegIndicator (W : Fin n → Ω → Bool) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n)
    (ω : Ω) : sutvaObs W Y₁ Y₀ i ω * boolNegIndicator W i ω = Y₀ i * boolNegIndicator W i ω := by
  by_cases h : W i ω = true <;> simp [h]

/-- Finite-population average treatment effect $\tau = \frac{1}{n} \sum_i (Y_i(1) - Y_i(0))$. -/
noncomputable def sutvaATE (Y₁ Y₀ : Fin n → ℝ) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (Y₁ i - Y₀ i)
theorem sutvaATE_def (Y₁ Y₀ : Fin n → ℝ) :
    sutvaATE Y₁ Y₀ = (1 / (n : ℝ)) * ∑ i : Fin n, (Y₁ i - Y₀ i) := by rfl

section MeasurableDesign
variable [MeasurableSpace Ω]

section DesignDefs
variable (P : Measure Ω) (W : Fin n → Ω → Bool)

/-- Marginal treatment probability $\pi_i = \mathbb{P}(W_i = \mathrm{true})$ of unit $i$. -/
noncomputable def sutvaPi (i : Fin n) : ℝ := P.real {ω | W i ω = true}
theorem sutvaPi_def : sutvaPi P W = fun i ↦ P.real {ω | W i ω = true} := by rfl
theorem sutvaPi_apply (i : Fin n) : sutvaPi P W i = P.real {ω | W i ω = true} := by rfl
/-- Diagonal matrix $\Pi(1) = \mathrm{diag}(\pi_1, \dots, \pi_n)$ of treatment probabilities. -/
noncomputable def sutvaPi₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (sutvaPi P W)
theorem sutvaPi₁_def : sutvaPi₁ P W = Matrix.diagonal (sutvaPi P W) := by rfl
@[simp, grind =] theorem sutvaPi₁_apply (i j : Fin n) :
    sutvaPi₁ P W i j = if i = j then sutvaPi P W i else 0 := by
  rw [sutvaPi₁_def, Matrix.diagonal_apply]
/-- Control probability diagonal matrix $\Pi(0) = \mathrm{diag}(1 - \pi_1, \dots, 1 - \pi_n)$. -/
noncomputable def sutvaPi₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ 1 - sutvaPi P W i
theorem sutvaPi₀_def : sutvaPi₀ P W = Matrix.diagonal (fun i ↦ 1 - sutvaPi P W i) := by rfl
@[simp, grind =] theorem sutvaPi₀_apply (i j : Fin n) :
    sutvaPi₀ P W i j = if i = j then 1 - sutvaPi P W i else 0 := by
  rw [sutvaPi₀_def, Matrix.diagonal_apply]
/-- Design covariance matrix $\Sigma = \mathrm{Cov}_P(D)$ of the treatment indicators. -/
noncomputable def sutvaCovMatrix : Matrix (Fin n) (Fin n) ℝ := covMatrixOfRV P (boolIndicator W)
theorem sutvaCovMatrix_def : sutvaCovMatrix P W = covMatrixOfRV P (boolIndicator W) := by rfl
@[simp, grind =] theorem sutvaCovMatrix_apply (i j : Fin n) :
    sutvaCovMatrix P W i j = covariance (boolIndicator W i) (boolIndicator W j) P := by
  rw [sutvaCovMatrix_def, covMatrixOfRV_apply]
/-- The design covariance matrix `sutvaCovMatrix P W` is symmetric. -/
theorem isSymm_sutvaCovMatrix : (sutvaCovMatrix P W).IsSymm := by
  rw [sutvaCovMatrix_def]; exact isSymm_covMatrixOfRV P (boolIndicator W)
end DesignDefs

/-- When all marginal treatment probabilities are positive, `(sutvaPi₁ P W)⁻¹` is diagonal. -/
theorem inv_sutvaPi₁ {P : Measure Ω} {W : Fin n → Ω → Bool} (hpi : ∀ i, 0 < sutvaPi P W i) :
    (sutvaPi₁ P W)⁻¹ = Matrix.diagonal (fun i ↦ (sutvaPi P W i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [sutvaPi₁_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hpi i).ne'
/-- When all marginal treatment probabilities are `< 1`, `(sutvaPi₀ P W)⁻¹` is diagonal. -/
theorem inv_sutvaPi₀ {P : Measure Ω} {W : Fin n → Ω → Bool} (hpi : ∀ i, sutvaPi P W i < 1) :
    (sutvaPi₀ P W)⁻¹ = Matrix.diagonal (fun i ↦ (1 - sutvaPi P W i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [sutvaPi₀_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (sub_pos.mpr (hpi i)).ne'
/-- On a probability space with measurable assignments, `sutvaCovMatrix P W` is PSD. -/
theorem posSemidef_sutvaCovMatrix {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i)) : (sutvaCovMatrix P W).PosSemidef := by
  rw [sutvaCovMatrix_def]; exact posSemidef_covMatrixOfRV (memLp_two_boolIndicator hW)
/-- Control-indicator covariance matrix $\Sigma(0, 0)$ coincides with $\Sigma = \Sigma(1, 1)$. -/
theorem covMatrixOfRV_boolNegIndicator_eq_sutvaCovMatrix {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i)) :
    covMatrixOfRV P (boolNegIndicator W) = sutvaCovMatrix P W := by
  ext i j; rw [covMatrixOfRV_apply, sutvaCovMatrix_apply]
  exact covariance_boolNegIndicator_self_eq hW i j

/-- Experimental-design positivity ($\pi_i, 1 - \pi_i \ge \underline{\pi} n^{-\beta}$) and
dependency-neighborhood ($|N_i| \le \overline{d} n^\alpha$) conditions under SUTVA. -/
structure IsSUTVADesign (P : Measure Ω) (W : Fin n → Ω → Bool) (N : Fin n → Finset (Fin n))
    (π_lo d_bar α β : ℝ) : Prop where
  /-- Positivity constant `π_lo` is strictly positive. -/
  π_lo_pos : 0 < π_lo
  /-- Propensity decay rate exponent `β` is nonnegative. -/
  β_nonneg : 0 ≤ β
  /-- Propensity decay rate exponent `β` is strictly less than `1`. -/
  β_lt_one : β < 1
  /-- Marginal treatment probabilities satisfy `π_lo * n^(-β) ≤ π_i`. -/
  positivity_treat : ∀ i : Fin n, π_lo * (n : ℝ) ^ (-β) ≤ sutvaPi P W i
  /-- Marginal control probabilities satisfy `π_lo * n^(-β) ≤ 1 - π_i`. -/
  positivity_ctrl : ∀ i : Fin n, π_lo * (n : ℝ) ^ (-β) ≤ 1 - sutvaPi P W i
  /-- Dependency-neighborhood degree constant `d_bar` is strictly positive. -/
  d_bar_pos : 0 < d_bar
  /-- Dependency-neighborhood growth exponent `α` is nonnegative. -/
  α_nonneg : 0 ≤ α
  /-- Dependency-neighborhood growth exponent `α` is strictly less than `1`. -/
  α_lt_one : α < 1
  /-- Treatment assignments admit dependency neighborhoods `N` under `P`. -/
  dep : HasDependencyNeighborhoods P W N
  /-- Every dependency neighborhood has cardinality at most `d_bar * n^α`. -/
  card_le : ∀ i : Fin n, ((N i).card : ℝ) ≤ d_bar * (n : ℝ) ^ α

/-- Every coordinate assignment `W i` in an `IsSUTVADesign` is measurable. -/
theorem IsSUTVADesign.measurable {P : Measure Ω} {W : Fin n → Ω → Bool}
    {N : Fin n → Finset (Fin n)} {π_lo d_bar α β : ℝ} (h : IsSUTVADesign P W N π_lo d_bar α β)
    (i : Fin n) : Measurable (W i) := by exact h.dep.measurable i
/-- Under `IsSUTVADesign`, `{0, 1}` treatment indicators inherit dependency neighborhoods `N`. -/
theorem IsSUTVADesign.dep_boolIndicator {P : Measure Ω} {W : Fin n → Ω → Bool}
    {N : Fin n → Finset (Fin n)} {π_lo d_bar α β : ℝ} (h : IsSUTVADesign P W N π_lo d_bar α β) :
    HasDependencyNeighborhoods P (boolIndicator W) N := by
  have h1 : boolIndicator W = fun i ω ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 0) (W i ω) := by
    ext i ω; exact boolIndicator_apply W i ω
  rw [h1]
  exact h.dep.comp fun _ ↦ Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
/-- Under `IsSUTVADesign`, every marginal treatment probability strictly lies in `(0, 1)`. -/
theorem IsSUTVADesign.sutvaPi_pos_and_lt_one {P : Measure Ω} {W : Fin n → Ω → Bool}
    {N : Fin n → Finset (Fin n)} {π_lo d_bar α β : ℝ} (h : IsSUTVADesign P W N π_lo d_bar α β)
    (i : Fin n) : 0 < sutvaPi P W i ∧ sutvaPi P W i < 1 := by
  have hlo : 0 < π_lo * (n : ℝ) ^ (-β) :=
    mul_pos h.π_lo_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr i.pos) (-β))
  exact ⟨hlo.trans_le (h.positivity_treat i), sub_pos.mp (hlo.trans_le (h.positivity_ctrl i))⟩
end MeasurableDesign

/-- Marginal treatment probabilities under `bernoulliDesignMeasure π` equal `π i`. -/
@[simp] theorem sutvaPi_bernoulliDesignMeasure (π : Fin n → unitInterval) (i : Fin n) :
    sutvaPi (bernoulliDesignMeasure π) bernoulliCoord i = (π i : ℝ) := by
  rw [sutvaPi_apply]; simp only [bernoulliCoord_apply]
  exact bernoulliDesignMeasure_real_coord_true π i
/-- Design covariance matrix under `bernoulliDesignMeasure π` equals `diag(π_i (1 - π_i))`. -/
theorem sutvaCovMatrix_bernoulliDesignMeasure (π : Fin n → unitInterval) :
    sutvaCovMatrix (bernoulliDesignMeasure π) bernoulliCoord =
      Matrix.diagonal (fun i ↦ (π i : ℝ) * (1 - (π i : ℝ))) := by
  rw [sutvaCovMatrix_def]; exact covMatrixOfRV_bernoulliDesignMeasure π
/-- Independent Bernoulli experiments with propensities bounded away from `0` and `1` by `π_lo > 0`
satisfy `IsSUTVADesign` with singleton neighborhoods `{i}` and `d_bar = 1`. -/
theorem isSUTVADesign_bernoulliDesignMeasure (π : Fin n → unitInterval) {π_lo α β : ℝ}
    (hπ_lo : 0 < π_lo) (htreat : ∀ i : Fin n, π_lo ≤ (π i : ℝ))
    (hctrl : ∀ i : Fin n, π_lo ≤ 1 - (π i : ℝ)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsSUTVADesign (bernoulliDesignMeasure π) bernoulliCoord (fun i ↦ {i}) π_lo 1 α β := by
  have hr (i : Fin n) : π_lo * (n : ℝ) ^ (-β) ≤ π_lo := mul_le_of_le_one_right hπ_lo.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast i.pos) (neg_nonpos.mpr hβ0))
  exact ⟨hπ_lo, hβ0, hβ1, fun i ↦ by simpa using (hr i).trans (htreat i),
    fun i ↦ by simpa using (hr i).trans (hctrl i), zero_lt_one, hα0, hα1,
    hasDependencyNeighborhoods_bernoulliCoord π,
    fun i ↦ by simpa using Real.one_le_rpow (by exact_mod_cast i.pos : (1 : ℝ) ≤ n) hα0⟩
end ExperimentalDesign

/-! ### 2. Horvitz–Thompson and Control Variate Estimators (Section EC.1.2, Lemma EC.1) -/

section ControlVariateEstimators
variable {Ω : Type*} {n : ℕ}

/-- Treatment-arm indicator control variate $\widehat{X}(1) = \frac{1}{n} \sum_i a_i(1) D_i$. -/
noncomputable def sutvaBasisCV₁ (W : Fin n → Ω → Bool) (a₁ : Fin n → ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * boolIndicator W i ω
theorem sutvaBasisCV₁_def (W : Fin n → Ω → Bool) (a₁ : Fin n → ℝ) :
    sutvaBasisCV₁ W a₁ = fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * boolIndicator W i ω := by
  rfl
@[simp, grind =] theorem sutvaBasisCV₁_apply (W : Fin n → Ω → Bool) (a₁ : Fin n → ℝ) (ω : Ω) :
    sutvaBasisCV₁ W a₁ ω = (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * boolIndicator W i ω := by rfl

/-- Control-arm indicator control variate $\widehat{X}(0) = \frac{1}{n} \sum_i a_i(0) (1 - D_i)$. -/
noncomputable def sutvaBasisCV₀ (W : Fin n → Ω → Bool) (a₀ : Fin n → ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * boolNegIndicator W i ω
theorem sutvaBasisCV₀_def (W : Fin n → Ω → Bool) (a₀ : Fin n → ℝ) :
    sutvaBasisCV₀ W a₀ = fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * boolNegIndicator W i ω := by
  rfl
@[simp, grind =] theorem sutvaBasisCV₀_apply (W : Fin n → Ω → Bool) (a₀ : Fin n → ℝ) (ω : Ω) :
    sutvaBasisCV₀ W a₀ ω = (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * boolNegIndicator W i ω := by rfl

/-- Two-column control-variate basis matrix $A = [a(1), -a(0)] \in \mathbb{R}^{n \times 2}$. -/
def sutvaBasisMatrix (a₁ a₀ : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i r ↦ if r = 0 then a₁ i else -a₀ i
theorem sutvaBasisMatrix_def (a₁ a₀ : Fin n → ℝ) :
    sutvaBasisMatrix a₁ a₀ = fun i r ↦ if r = 0 then a₁ i else -a₀ i := by rfl
@[simp, grind =] theorem sutvaBasisMatrix_apply (a₁ a₀ : Fin n → ℝ) (i : Fin n) (r : Fin 2) :
    sutvaBasisMatrix a₁ a₀ i r = if r = 0 then a₁ i else -a₀ i := by rfl

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide
private lemma sutvaBasisCV_eq_linear_add_const (W : Fin n → Ω → Bool) (a₁ a₀ : Fin n → ℝ)
    (r : Fin 2) : (if r = 0 then sutvaBasisCV₁ W a₁ else sutvaBasisCV₀ W a₀) =
      fun ω ↦ (1 / (n : ℝ)) * (∑ i : Fin n, sutvaBasisMatrix a₁ a₀ i r * boolIndicator W i ω) +
        (if r = 0 then 0 else (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i) := by
  ext ω; by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, sutvaBasisCV₀_apply, sutvaBasisMatrix_apply,
      boolNegIndicator_eq_one_sub]
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

section MeasurableEstimators
variable [MeasurableSpace Ω]

section EstimatorDefs
variable (P : Measure Ω) (W : Fin n → Ω → Bool) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ)

/-- Treatment-arm Horvitz–Thompson estimator $\widehat{\mu}^{\mathrm{HT}}(1)$. -/
noncomputable def sutvaHT₁ (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, sutvaObs W Y₁ Y₀ i ω * boolIndicator W i ω / sutvaPi P W i
theorem sutvaHT₁_def : sutvaHT₁ P W Y₁ Y₀ = fun ω ↦
  (1 / (n : ℝ)) * ∑ i : Fin n, sutvaObs W Y₁ Y₀ i ω * boolIndicator W i ω / sutvaPi P W i := by rfl
@[simp, grind =] theorem sutvaHT₁_apply (ω : Ω) : sutvaHT₁ P W Y₁ Y₀ ω =
  (1 / (n : ℝ)) * ∑ i : Fin n, sutvaObs W Y₁ Y₀ i ω * boolIndicator W i ω / sutvaPi P W i := by rfl
/-- Potential-outcome form of `sutvaHT₁` in terms of `Y₁` alone. -/
theorem sutvaHT₁_eq (ω : Ω) : sutvaHT₁ P W Y₁ Y₀ ω =
    (1 / (n : ℝ)) * ∑ i : Fin n, Y₁ i * boolIndicator W i ω / sutvaPi P W i := by
  simp only [sutvaHT₁_apply, sutvaObs_mul_boolIndicator]

/-- Control-arm Horvitz–Thompson estimator $\widehat{\mu}^{\mathrm{HT}}(0)$. -/
noncomputable def sutvaHT₀ (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, sutvaObs W Y₁ Y₀ i ω * boolNegIndicator W i ω / (1 - sutvaPi P W i)
theorem sutvaHT₀_def : sutvaHT₀ P W Y₁ Y₀ = fun ω ↦ (1 / (n : ℝ)) *
  ∑ i : Fin n, sutvaObs W Y₁ Y₀ i ω * boolNegIndicator W i ω / (1 - sutvaPi P W i) := by rfl
@[simp, grind =] theorem sutvaHT₀_apply (ω : Ω) : sutvaHT₀ P W Y₁ Y₀ ω = (1 / (n : ℝ)) *
  ∑ i : Fin n, sutvaObs W Y₁ Y₀ i ω * boolNegIndicator W i ω / (1 - sutvaPi P W i) := by rfl
/-- Potential-outcome form of `sutvaHT₀` in terms of `Y₀` alone. -/
theorem sutvaHT₀_eq (ω : Ω) : sutvaHT₀ P W Y₁ Y₀ ω =
    (1 / (n : ℝ)) * ∑ i : Fin n, Y₀ i * boolNegIndicator W i ω / (1 - sutvaPi P W i) := by
  simp only [sutvaHT₀_apply, sutvaObs_mul_boolNegIndicator]

/-- Horvitz–Thompson ATE contrast estimator $\widehat{\tau}^{\mathrm{HT}}$. -/
noncomputable def sutvaHT (ω : Ω) : ℝ := sutvaHT₁ P W Y₁ Y₀ ω - sutvaHT₀ P W Y₁ Y₀ ω
theorem sutvaHT_def : sutvaHT P W Y₁ Y₀ = fun ω ↦ sutvaHT₁ P W Y₁ Y₀ ω - sutvaHT₀ P W Y₁ Y₀ ω := by
  rfl
@[simp, grind =] theorem sutvaHT_apply (ω : Ω) :
    sutvaHT P W Y₁ Y₀ ω = sutvaHT₁ P W Y₁ Y₀ ω - sutvaHT₀ P W Y₁ Y₀ ω := by rfl

/-- Baseline outcome vector $G = \Pi(1)^{-1} Y(1) + \Pi(0)^{-1} Y(0)$ under SUTVA. -/
noncomputable def sutvaBaselineG : Fin n → ℝ :=
  (sutvaPi₁ P W)⁻¹.mulVec Y₁ + (sutvaPi₀ P W)⁻¹.mulVec Y₀
theorem sutvaBaselineG_def :
    sutvaBaselineG P W Y₁ Y₀ = (sutvaPi₁ P W)⁻¹.mulVec Y₁ + (sutvaPi₀ P W)⁻¹.mulVec Y₀ := by rfl

/-- Two-basis SUTVA control variate estimator $\widehat{\tau}^{\mathrm{CV}}(\gamma)$. -/
noncomputable def sutvaCV (γ : Fin 2 → ℝ) (ω : Ω) : ℝ := sutvaHT P W Y₁ Y₀ ω -
  γ 0 * (sutvaBasisCV₁ W a₁ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * sutvaPi P W i) -
  γ 1 * (sutvaBasisCV₀ W a₀ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * (1 - sutvaPi P W i))
theorem sutvaCV_def (γ : Fin 2 → ℝ) : sutvaCV P W Y₁ Y₀ a₁ a₀ γ = fun ω ↦ sutvaHT P W Y₁ Y₀ ω -
  γ 0 * (sutvaBasisCV₁ W a₁ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * sutvaPi P W i) -
  γ 1 * (sutvaBasisCV₀ W a₀ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * (1 - sutvaPi P W i)) := by rfl
@[simp, grind =] theorem sutvaCV_apply (γ : Fin 2 → ℝ) (ω : Ω) :
    sutvaCV P W Y₁ Y₀ a₁ a₀ γ ω = sutvaHT P W Y₁ Y₀ ω -
      γ 0 * (sutvaBasisCV₁ W a₁ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * sutvaPi P W i) -
      γ 1 * (sutvaBasisCV₀ W a₀ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * (1 - sutvaPi P W i)) := by
  rfl

/-- Moore–Penrose variance-minimizing coefficients $\gamma^* = (A^T \Sigma A)^+ A^T \Sigma G$. -/
noncomputable def sutvaOptGamma : Fin 2 → ℝ :=
  (psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀)).mulVec
    (((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec (sutvaBaselineG P W Y₁ Y₀))
theorem sutvaOptGamma_def : sutvaOptGamma P W Y₁ Y₀ a₁ a₀ =
  (psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀)).mulVec
    (((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec (sutvaBaselineG P W Y₁ Y₀)) := by rfl

private noncomputable def sutvaXCentered (r : Fin 2) (ω : Ω) : ℝ :=
  if r = 0 then sutvaBasisCV₁ W a₁ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * sutvaPi P W i
  else sutvaBasisCV₀ W a₀ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * (1 - sutvaPi P W i)
private lemma sutvaXCentered_eq (r : Fin 2) (ω : Ω) : sutvaXCentered P W a₁ a₀ r ω = (1 / (n : ℝ)) *
    ∑ i : Fin n, sutvaBasisMatrix a₁ a₀ i r * (boolIndicator W i ω - sutvaPi P W i) := by
  by_cases hr : r = 0 <;> simp only [sutvaXCentered, sutvaBasisMatrix_apply, hr, ↓reduceIte,
    sutvaBasisCV₁_apply, sutvaBasisCV₀_apply, boolNegIndicator_eq_one_sub]
  · rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end EstimatorDefs

/-- Measurability of `sutvaHT` when coordinate assignments are measurable. -/
theorem measurable_sutvaHT (P : Measure Ω) {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (Y₁ Y₀ : Fin n → ℝ) : Measurable (sutvaHT P W Y₁ Y₀) := by
  simp_rw [sutvaHT_def, sutvaHT₁_eq, sutvaHT₀_eq]
  exact ((Finset.measurable_sum _ fun i _ ↦
    ((measurable_boolIndicator hW i).const_mul _).div_const _).const_mul _).sub
    ((Finset.measurable_sum _ fun i _ ↦
      ((measurable_boolNegIndicator hW i).const_mul _).div_const _).const_mul _)

/-- Coordinatewise formula $G_i = Y_i(1) / \pi_i + Y_i(0) / (1 - \pi_i)$. -/
theorem sutvaBaselineG_apply {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hpi : ∀ j, 0 < sutvaPi P W j ∧ sutvaPi P W j < 1) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n) :
    sutvaBaselineG P W Y₁ Y₀ i = Y₁ i / sutvaPi P W i + Y₀ i / (1 - sutvaPi P W i) := by
  rw [sutvaBaselineG_def, Pi.add_apply, inv_sutvaPi₁ fun j ↦ (hpi j).1,
    inv_sutvaPi₀ fun j ↦ (hpi j).2, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]; ring

/-- Centered representation of $\widehat{\tau}^{\mathrm{HT}}(\omega) - \tau$ via $G$. -/
theorem sutvaHT_sub_sutvaATE {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ : Fin n → ℝ) (ω : Ω) :
    sutvaHT P W Y₁ Y₀ ω - sutvaATE Y₁ Y₀ = (1 / (n : ℝ)) *
      ∑ i : Fin n, sutvaBaselineG P W Y₁ Y₀ i * (boolIndicator W i ω - sutvaPi P W i) := by
  simp only [sutvaHT_apply, sutvaHT₁_eq, sutvaHT₀_eq, sutvaATE_def]
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sutvaBaselineG_apply hpi Y₁ Y₀ i, boolNegIndicator_eq_one_sub]
  field_simp [(hpi i).1.ne', (sub_pos.mpr (hpi i).2).ne']; ring

private lemma sutvaHT_eq_linear_add_const {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ : Fin n → ℝ) :
    sutvaHT P W Y₁ Y₀ = fun ω ↦
      (1 / (n : ℝ)) * (∑ i : Fin n, sutvaBaselineG P W Y₁ Y₀ i * boolIndicator W i ω) +
        (sutvaATE Y₁ Y₀ -
          (1 / (n : ℝ)) * ∑ i : Fin n, sutvaBaselineG P W Y₁ Y₀ i * sutvaPi P W i) := by
  ext ω; have hsub := sutvaHT_sub_sutvaATE hpi Y₁ Y₀ ω
  simp only [mul_sub, Finset.sum_sub_distrib] at hsub ⊢; linarith

/-- Centered linear expansion of `sutvaCV P W Y₁ Y₀ a₁ a₀ γ ω - sutvaATE Y₁ Y₀`. -/
theorem sutvaCV_sub_sutvaATE {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ)
    (γ : Fin 2 → ℝ) (ω : Ω) : sutvaCV P W Y₁ Y₀ a₁ a₀ γ ω - sutvaATE Y₁ Y₀ =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (sutvaBaselineG P W Y₁ Y₀ i - ∑ r : Fin 2, γ r * sutvaBasisMatrix a₁ a₀ i r) *
          (boolIndicator W i ω - sutvaPi P W i) := by
  have hht := sutvaHT_sub_sutvaATE hpi Y₁ Y₀ ω
  have hx0 := sutvaXCentered_eq P W a₁ a₀ 0 ω; have hx1 := sutvaXCentered_eq P W a₁ a₀ 1 ω
  simp only [sutvaXCentered, ↓reduceIte, fin2_one_ne_zero] at hx0 hx1
  calc sutvaCV P W Y₁ Y₀ a₁ a₀ γ ω - sutvaATE Y₁ Y₀
      = (sutvaHT P W Y₁ Y₀ ω - sutvaATE Y₁ Y₀) - γ 0 * (sutvaBasisCV₁ W a₁ ω - (1 / (n : ℝ)) *
          ∑ i, a₁ i * sutvaPi P W i) - γ 1 * (sutvaBasisCV₀ W a₀ ω - (1 / (n : ℝ)) *
          ∑ i, a₀ i * (1 - sutvaPi P W i)) := by rw [sutvaCV_apply]; ring
    _ = _ := by
      rw [hht, hx0, hx1]; simp only [Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma gram_sutvaBasisMatrix_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (a₁ a₀ : Fin n → ℝ) (r s : Fin 2) :
    ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀) r s = dotProduct
      (fun i ↦ sutvaBasisMatrix a₁ a₀ i r)
      ((sutvaCovMatrix P W).mulVec (fun j ↦ sutvaBasisMatrix a₁ a₀ j s)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma transpose_mul_sutvaCovMatrix_mulVec (P : Measure Ω) (W : Fin n → Ω → Bool)
    (A : Matrix (Fin n) (Fin 2) ℝ) (v : Fin n → ℝ) (r : Fin 2) :
    ((Aᵀ * sutvaCovMatrix P W).mulVec v) r =
      dotProduct v ((sutvaCovMatrix P W).mulVec (fun j ↦ A j r)) := by
  have h : Aᵀ * sutvaCovMatrix P W = (sutvaCovMatrix P W * A)ᵀ := by
    rw [Matrix.transpose_mul, (isSymm_sutvaCovMatrix P W).eq]
  rw [h, Matrix.mulVec_transpose]; rfl
private lemma quad_sutvaCov_transpose_eq (P : Measure Ω) (W : Fin n → Ω → Bool)
    (A : Matrix (Fin n) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) (G : Fin n → ℝ) :
    dotProduct ((Aᵀ * sutvaCovMatrix P W).mulVec G)
        (Q.mulVec ((Aᵀ * sutvaCovMatrix P W).mulVec G)) =
      dotProduct G ((sutvaCovMatrix P W * A * Q * Aᵀ * sutvaCovMatrix P W).mulVec G) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_sutvaCovMatrix P W).eq, dotProduct_comm,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
private lemma psdPinv_smul_of_ne_zero {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0)
    (M : Matrix ι ι ℝ) : psdPinv (c • M) = c⁻¹ • psdPinv M := by
  rw [psdPinv_def, psdPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse,
    Matrix.isMoorePenroseInverse_iff]
  have hAG : (c • M) * (c⁻¹ • M.pinv) = M * M.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hGA : (c⁻¹ • M.pinv) * (c • M) = M.pinv * M := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact ⟨by rw [hAG, Matrix.mul_smul, Matrix.mul_pinv_mul_self],
    by rw [hGA, Matrix.mul_smul, Matrix.pinv_mul_self_mul_pinv],
    hAG ▸ Matrix.isHermitian_mul_pinv M, hGA ▸ Matrix.isHermitian_pinv_mul M⟩

section ProbEstimators
variable {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}

private lemma integral_boolIndicator_sub_sutvaPi (hW : ∀ i, Measurable (W i)) (i : Fin n) :
    ∫ ω, (boolIndicator W i ω - sutvaPi P W i) ∂P = 0 := by
  rw [integral_sub ((memLp_two_boolIndicator hW i).integrable one_le_two) (integrable_const _),
    integral_boolIndicator_eq_measureReal hW i, ← sutvaPi_apply, integral_const, probReal_univ,
    one_smul, sub_self]
private lemma memLp_two_sutvaHT (hW : ∀ i, Measurable (W i)) (Y₁ Y₀ : Fin n → ℝ) :
    MemLp (sutvaHT P W Y₁ Y₀) 2 P := by
  simp_rw [sutvaHT_def, sutvaHT₁_eq, sutvaHT₀_eq, ← div_mul_eq_mul_div]
  exact ((memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_two_boolIndicator hW i).const_mul _).const_mul _).sub ((memLp_finsetSum Finset.univ
      fun i _ ↦ (memLp_two_boolNegIndicator hW i).const_mul _).const_mul _)

/-- Unbiasedness of `sutvaHT`: when `0 < sutvaPi P W i < 1`, `E[sutvaHT] = sutvaATE Y₁ Y₀`. -/
theorem integral_sutvaHT (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ : Fin n → ℝ) :
    ∫ ω, sutvaHT P W Y₁ Y₀ ω ∂P = sutvaATE Y₁ Y₀ := by
  have hint (i : Fin n) : Integrable
      (fun ω ↦ sutvaBaselineG P W Y₁ Y₀ i * (boolIndicator W i ω - sutvaPi P W i)) P :=
    (((memLp_two_boolIndicator hW i).integrable one_le_two).sub (integrable_const _)).const_mul _
  have h0 : ∫ ω, (sutvaHT P W Y₁ Y₀ ω - sutvaATE Y₁ Y₀) ∂P = 0 := by
    simp_rw [sutvaHT_sub_sutvaATE hpi Y₁ Y₀, integral_const_mul]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    simp_rw [integral_const_mul, integral_boolIndicator_sub_sutvaPi hW, mul_zero,
      Finset.sum_const_zero, mul_zero]
  rw [integral_sub ((memLp_two_sutvaHT hW Y₁ Y₀).integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h0; exact sub_eq_zero.mp h0

/-- Exact variance $\mathrm{Var}_P(\widehat{\tau}^{\mathrm{HT}}) = \frac{1}{n^2} G^T \Sigma G$. -/
theorem variance_sutvaHT_eq (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ : Fin n → ℝ) :
    variance (sutvaHT P W Y₁ Y₀) P = (1 / (n : ℝ) ^ 2) * dotProduct (sutvaBaselineG P W Y₁ Y₀)
      ((sutvaCovMatrix P W).mulVec (sutvaBaselineG P W Y₁ Y₀)) := by
  have hS : MemLp (fun ω ↦ ∑ i : Fin n, sutvaBaselineG P W Y₁ Y₀ i * boolIndicator W i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (memLp_two_boolIndicator hW i).const_mul _
  rw [sutvaHT_eq_linear_add_const hpi Y₁ Y₀,
    variance_add_const (hS.const_mul (1 / (n : ℝ))).aestronglyMeasurable, variance_const_mul,
    one_div_pow, variance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_boolIndicator hW)]; rfl

private lemma memLp_two_sutvaBasisCV₁ (hW : ∀ i, Measurable (W i)) (a₁ : Fin n → ℝ) :
    MemLp (sutvaBasisCV₁ W a₁) 2 P := by
  rw [sutvaBasisCV₁_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_two_boolIndicator hW i).const_mul _).const_mul _
private lemma memLp_two_sutvaBasisCV₀ (hW : ∀ i, Measurable (W i)) (a₀ : Fin n → ℝ) :
    MemLp (sutvaBasisCV₀ W a₀) 2 P := by
  rw [sutvaBasisCV₀_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_two_boolNegIndicator hW i).const_mul _).const_mul _
private lemma memLp_two_sutvaBasisCV_ite (hW : ∀ i, Measurable (W i)) (a₁ a₀ : Fin n → ℝ)
    (r : Fin 2) : MemLp (if r = 0 then sutvaBasisCV₁ W a₁ else sutvaBasisCV₀ W a₀) 2 P := by
  by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte]
  · exact memLp_two_sutvaBasisCV₁ hW a₁
  · exact memLp_two_sutvaBasisCV₀ hW a₀
private lemma integral_sutvaBasisCV₁ (hW : ∀ i, Measurable (W i)) (a₁ : Fin n → ℝ) :
    ∫ ω, sutvaBasisCV₁ W a₁ ω ∂P = (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * sutvaPi P W i := by
  simp only [sutvaBasisCV₁_apply]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    ((memLp_two_boolIndicator hW i).integrable one_le_two).const_mul (a₁ i)]
  simp_rw [integral_const_mul, integral_boolIndicator_eq_measureReal hW, sutvaPi_apply]
private lemma integral_sutvaBasisCV₀ (hW : ∀ i, Measurable (W i)) (a₀ : Fin n → ℝ) :
    ∫ ω, sutvaBasisCV₀ W a₀ ω ∂P = (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * (1 - sutvaPi P W i) := by
  simp only [sutvaBasisCV₀_apply]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    ((memLp_two_boolNegIndicator hW i).integrable one_le_two).const_mul (a₀ i)]
  simp_rw [integral_const_mul, integral_boolNegIndicator_eq hW, sutvaPi_apply]

/-- Covariance matrix $\mathrm{Cov}_P(\widehat{X}) = \frac{1}{n^2} A^T \Sigma A$. -/
theorem covMatrixOfRV_sutvaBasisCV (hW : ∀ i, Measurable (W i)) (a₁ a₀ : Fin n → ℝ) :
    covMatrixOfRV P (fun r : Fin 2 ↦ if r = 0 then sutvaBasisCV₁ W a₁ else sutvaBasisCV₀ W a₀) =
      (1 / (n : ℝ) ^ 2) •
        ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀) := by
  ext r s; have hmem (t : Fin 2) :
      MemLp (fun ω ↦ ∑ i : Fin n, sutvaBasisMatrix a₁ a₀ i t * boolIndicator W i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (memLp_two_boolIndicator hW i).const_mul _
  rw [covMatrixOfRV_apply, sutvaBasisCV_eq_linear_add_const W a₁ a₀ r,
    sutvaBasisCV_eq_linear_add_const W a₁ a₀ s,
    covariance_add_const_left ((hmem r).const_mul _ |>.integrable one_le_two),
    covariance_add_const_right ((hmem s).const_mul _ |>.integrable one_le_two),
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_boolIndicator hW),
    Matrix.smul_apply, smul_eq_mul, gram_sutvaBasisMatrix_apply]
  rw [sutvaCovMatrix_def]; ring

/-- Variance of `sutvaBasisCV₁` equals $\frac{1}{n^2} a(1)^T \Sigma a(1)$. -/
theorem variance_sutvaBasisCV₁_eq (hW : ∀ i, Measurable (W i)) (a₁ : Fin n → ℝ) :
    variance (sutvaBasisCV₁ W a₁) P =
      (1 / (n : ℝ) ^ 2) * dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁) := by
  simpa only [covMatrixOfRV_apply, ↓reduceIte,
    covariance_self (memLp_two_sutvaBasisCV₁ hW a₁).aemeasurable, Matrix.smul_apply, smul_eq_mul,
    gram_sutvaBasisMatrix_apply, sutvaBasisMatrix_apply] using
    congrArg (fun M ↦ M 0 0) (covMatrixOfRV_sutvaBasisCV (P := P) hW a₁ 0)

/-- Variance of `sutvaBasisCV₀` equals $\frac{1}{n^2} a(0)^T \Sigma a(0)$. -/
theorem variance_sutvaBasisCV₀_eq (hW : ∀ i, Measurable (W i)) (a₀ : Fin n → ℝ) :
    variance (sutvaBasisCV₀ W a₀) P =
      (1 / (n : ℝ) ^ 2) * dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) := by
  have h := congrArg (fun M ↦ M 1 1) (covMatrixOfRV_sutvaBasisCV (P := P) hW 0 a₀)
  simp only [covMatrixOfRV_apply, fin2_one_ne_zero, ↓reduceIte,
    covariance_self (memLp_two_sutvaBasisCV₀ hW a₀).aemeasurable, Matrix.smul_apply, smul_eq_mul,
    gram_sutvaBasisMatrix_apply, sutvaBasisMatrix_apply] at h
  have hneg : (fun i ↦ -a₀ i) = -a₀ := rfl
  simpa only [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] using h

/-- Cross-covariance of `sutvaBasisCV₁` and `sutvaBasisCV₀`. -/
theorem covariance_sutvaBasisCV₁_sutvaBasisCV₀_eq (hW : ∀ i, Measurable (W i)) (a₁ a₀ : Fin n → ℝ) :
    covariance (sutvaBasisCV₁ W a₁) (sutvaBasisCV₀ W a₀) P =
      -(1 / (n : ℝ) ^ 2) * dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₀) := by
  have h := congrArg (fun M ↦ M 0 1) (covMatrixOfRV_sutvaBasisCV (P := P) hW a₁ a₀)
  simp only [covMatrixOfRV_apply, ↓reduceIte, fin2_one_ne_zero, Matrix.smul_apply, smul_eq_mul,
    gram_sutvaBasisMatrix_apply, sutvaBasisMatrix_apply] at h
  have hneg : (fun j ↦ -a₀ j) = -a₀ := rfl; rw [h, hneg, Matrix.mulVec_neg, dotProduct_neg]; ring

/-- Cross-covariance between `sutvaHT₁` and `sutvaBasisCV₁`. -/
theorem covariance_sutvaHT₁_sutvaBasisCV₁_eq (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i) (Y₁ Y₀ a₁ : Fin n → ℝ) :
    covariance (sutvaHT₁ P W Y₁ Y₀) (sutvaBasisCV₁ W a₁) P = (1 / (n : ℝ) ^ 2) *
      dotProduct ((sutvaPi₁ P W)⁻¹.mulVec Y₁) ((sutvaCovMatrix P W).mulVec a₁) := by
  have h1 : sutvaHT₁ P W Y₁ Y₀ = fun ω ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, ((sutvaPi₁ P W)⁻¹.mulVec Y₁) i * boolIndicator W i ω := by
    ext ω; rw [sutvaHT₁_eq, inv_sutvaPi₁ hpi]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mulVec_diagonal]; ring
  rw [h1, sutvaBasisCV₁_def, covariance_const_mul_left, covariance_const_mul_right,
    covariance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_boolIndicator hW)]
  rw [sutvaCovMatrix_def]; ring

/-- Cross-covariance between `sutvaHT₀` and `sutvaBasisCV₀`. -/
theorem covariance_sutvaHT₀_sutvaBasisCV₀_eq (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, sutvaPi P W i < 1) (Y₁ Y₀ a₀ : Fin n → ℝ) :
    covariance (sutvaHT₀ P W Y₁ Y₀) (sutvaBasisCV₀ W a₀) P = (1 / (n : ℝ) ^ 2) *
      dotProduct ((sutvaPi₀ P W)⁻¹.mulVec Y₀) ((sutvaCovMatrix P W).mulVec a₀) := by
  have h0 : sutvaHT₀ P W Y₁ Y₀ = fun ω ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, ((sutvaPi₀ P W)⁻¹.mulVec Y₀) i * boolNegIndicator W i ω := by
    ext ω; rw [sutvaHT₀_eq, inv_sutvaPi₀ hpi]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mulVec_diagonal]; ring
  rw [h0, sutvaBasisCV₀_def, covariance_const_mul_left, covariance_const_mul_right,
    covariance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_boolNegIndicator hW),
    covMatrixOfRV_boolNegIndicator_eq_sutvaCovMatrix hW]; ring

/-- Cross-covariance vector $\mathrm{Cov}_P(\widehat{\tau}^{\mathrm{HT}}, \widehat{X})$ equals
$\frac{1}{n^2} A^T \Sigma G$. -/
theorem covariance_sutvaHT_sutvaBasisCV (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    (fun r : Fin 2 ↦ covariance (sutvaHT P W Y₁ Y₀)
        (if r = 0 then sutvaBasisCV₁ W a₁ else sutvaBasisCV₀ W a₀) P) =
      (1 / (n : ℝ) ^ 2) •
        (((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec (sutvaBaselineG P W Y₁ Y₀)) := by
  ext r; have hS : MemLp (fun ω ↦ ∑ i : Fin n, sutvaBaselineG P W Y₁ Y₀ i * boolIndicator W i ω) 2
      P := memLp_finsetSum Finset.univ fun i _ ↦ (memLp_two_boolIndicator hW i).const_mul _
  have hX : MemLp (fun ω ↦ ∑ i : Fin n, sutvaBasisMatrix a₁ a₀ i r * boolIndicator W i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (memLp_two_boolIndicator hW i).const_mul _
  rw [sutvaHT_eq_linear_add_const hpi Y₁ Y₀, sutvaBasisCV_eq_linear_add_const W a₁ a₀ r,
    covariance_add_const_left ((hS.const_mul _).integrable one_le_two),
    covariance_add_const_right ((hX.const_mul _).integrable one_le_two),
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_boolIndicator hW),
    Pi.smul_apply, smul_eq_mul, transpose_mul_sutvaCovMatrix_mulVec]
  rw [sutvaCovMatrix_def]; ring

private lemma sutvaCV_eq_controlVariate (hW : ∀ i, Measurable (W i)) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ)
    (γ : Fin 2 → ℝ) : sutvaCV P W Y₁ Y₀ a₁ a₀ γ = controlVariate P (sutvaHT P W Y₁ Y₀)
      (fun r : Fin 2 ↦ if r = 0 then sutvaBasisCV₁ W a₁ else sutvaBasisCV₀ W a₀) γ := by
  ext ω; rw [sutvaCV_apply, controlVariate_apply, Fin.sum_univ_two]
  simp only [↓reduceIte, fin2_one_ne_zero, integral_sutvaBasisCV₁ hW, integral_sutvaBasisCV₀ hW]
  ring

/-- Unbiasedness of `sutvaCV`: for any deterministic `γ`, `E[sutvaCV] = sutvaATE Y₁ Y₀`. -/
theorem integral_sutvaCV (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) :
    ∫ ω, sutvaCV P W Y₁ Y₀ a₁ a₀ γ ω ∂P = sutvaATE Y₁ Y₀ := by
  rw [sutvaCV_eq_controlVariate hW, integral_controlVariate
    ((memLp_two_sutvaHT hW Y₁ Y₀).integrable one_le_two)
    (fun r ↦ (memLp_two_sutvaBasisCV_ite hW a₁ a₀ r).integrable one_le_two) γ,
    integral_sutvaHT hW hpi Y₁ Y₀]

private lemma optControlVariateCoeff_sutva_eq (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    optControlVariateCoeff P (sutvaHT P W Y₁ Y₀)
        (fun r : Fin 2 ↦ if r = 0 then sutvaBasisCV₁ W a₁ else sutvaBasisCV₀ W a₀) =
      sutvaOptGamma P W Y₁ Y₀ a₁ a₀ := by
  have hc : (1 / (n : ℝ) ^ 2) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))
  rw [optControlVariateCoeff_def, covMatrixOfRV_sutvaBasisCV hW a₁ a₀,
    covariance_sutvaHT_sutvaBasisCV hW hpi Y₁ Y₀ a₁ a₀, psdPinv_smul_of_ne_zero hc,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    sutvaOptGamma_def]

/-- Exact quadratic variance regret decomposition for `sutvaCV` relative to `sutvaOptGamma`. -/
theorem variance_sutvaCV_sub_sutvaOptGamma (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) :
    variance (sutvaCV P W Y₁ Y₀ a₁ a₀ γ) P -
        variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) P =
      (1 / (n : ℝ) ^ 2) * dotProduct (γ - sutvaOptGamma P W Y₁ Y₀ a₁ a₀)
        (((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀).mulVec
          (γ - sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) := by
  rw [sutvaCV_eq_controlVariate hW, sutvaCV_eq_controlVariate hW,
    ← optControlVariateCoeff_sutva_eq hn hW hpi Y₁ Y₀ a₁ a₀,
    variance_controlVariate_sub_opt (memLp_two_sutvaHT hW Y₁ Y₀)
      (memLp_two_sutvaBasisCV_ite hW a₁ a₀) γ,
    covMatrixOfRV_sutvaBasisCV hW a₁ a₀, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Unconditional global variance optimality of `sutvaOptGamma`. -/
theorem variance_sutvaCV_sutvaOptGamma_le (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) :
    variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) P ≤
      variance (sutvaCV P W Y₁ Y₀ a₁ a₀ γ) P := by
  rw [sutvaCV_eq_controlVariate hW, sutvaCV_eq_controlVariate hW,
    ← optControlVariateCoeff_sutva_eq hn hW hpi Y₁ Y₀ a₁ a₀]
  exact variance_controlVariate_opt_le (memLp_two_sutvaHT hW Y₁ Y₀)
    (memLp_two_sutvaBasisCV_ite hW a₁ a₀) γ

/-- Closed-form variance of the optimal SUTVA control variate estimator:
$\mathrm{Var}(\widehat{\tau}^{\mathrm{CV}}(\gamma^*)) =
\frac{1}{n^2}(G^T \Sigma G - G^T \Sigma A (A^T \Sigma A)^+ A^T \Sigma G)$. -/
theorem variance_sutvaCV_sutvaOptGamma_eq (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    variance (sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀)) P =
      (1 / (n : ℝ) ^ 2) * (dotProduct (sutvaBaselineG P W Y₁ Y₀)
        ((sutvaCovMatrix P W).mulVec (sutvaBaselineG P W Y₁ Y₀)) -
        dotProduct (sutvaBaselineG P W Y₁ Y₀) ((sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀ *
          psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀) *
          (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec (sutvaBaselineG P W Y₁ Y₀))) := by
  rw [sutvaCV_eq_controlVariate hW, ← optControlVariateCoeff_sutva_eq hn hW hpi Y₁ Y₀ a₁ a₀,
    variance_controlVariate_opt_eq (memLp_two_sutvaHT hW Y₁ Y₀)
      (memLp_two_sutvaBasisCV_ite hW a₁ a₀),
    optControlVariateCoeff_sutva_eq hn hW hpi Y₁ Y₀ a₁ a₀, variance_sutvaHT_eq hW hpi Y₁ Y₀,
    covariance_sutvaHT_sutvaBasisCV hW hpi Y₁ Y₀ a₁ a₀, smul_dotProduct, smul_eq_mul, ← mul_sub,
    sutvaOptGamma_def, quad_sutvaCov_transpose_eq]
end ProbEstimators
end MeasurableEstimators
end ControlVariateEstimators

/-! ### 3. Plug-in Estimation & Asymptotics (Sec. EC.1.3, Asp. EC.2, Lem. EC.7, Thm. EC.1) -/

section PlugInSingleStep
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

section PlugInDefs
variable (P : Measure Ω) (W : Fin n → Ω → Bool) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ)

private noncomputable def sutvaProjQ : Matrix (Fin 2) (Fin n) ℝ :=
  psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀) *
    ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W)

/-- Horvitz–Thompson plug-in baseline outcome $\widehat{G}_i$. -/
noncomputable def sutvaGHat (i : Fin n) (ω : Ω) : ℝ := sutvaObs W Y₁ Y₀ i ω *
  (boolIndicator W i ω / (sutvaPi P W i) ^ 2 + boolNegIndicator W i ω / (1 - sutvaPi P W i) ^ 2)
theorem sutvaGHat_def (i : Fin n) : sutvaGHat P W Y₁ Y₀ i = fun ω ↦ sutvaObs W Y₁ Y₀ i ω *
  (boolIndicator W i ω / (sutvaPi P W i) ^ 2 +
    boolNegIndicator W i ω / (1 - sutvaPi P W i) ^ 2) := by rfl
@[simp, grind =] theorem sutvaGHat_apply (i : Fin n) (ω : Ω) : sutvaGHat P W Y₁ Y₀ i ω =
  sutvaObs W Y₁ Y₀ i ω * (boolIndicator W i ω / (sutvaPi P W i) ^ 2 +
    boolNegIndicator W i ω / (1 - sutvaPi P W i) ^ 2) := by rfl

/-- Potential-outcome expansion of `sutvaGHat`. -/
theorem sutvaGHat_eq (i : Fin n) (ω : Ω) : sutvaGHat P W Y₁ Y₀ i ω =
    Y₁ i * boolIndicator W i ω / (sutvaPi P W i) ^ 2 +
      Y₀ i * boolNegIndicator W i ω / (1 - sutvaPi P W i) ^ 2 := by
  rw [sutvaGHat_apply, mul_add, ← mul_div_assoc, ← mul_div_assoc, sutvaObs_mul_boolIndicator,
    sutvaObs_mul_boolNegIndicator]

/-- Horvitz–Thompson plug-in coefficient estimator $\widehat{\gamma}^{\mathrm{HT}}$. -/
noncomputable def sutvaGammaHat (ω : Ω) : Fin 2 → ℝ :=
  (psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀)).mulVec
    (((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec (fun i ↦ sutvaGHat P W Y₁ Y₀ i ω))
theorem sutvaGammaHat_def : sutvaGammaHat P W Y₁ Y₀ a₁ a₀ = fun ω ↦
  (psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀)).mulVec
    (((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec
      (fun i ↦ sutvaGHat P W Y₁ Y₀ i ω)) := by rfl
@[simp, grind =] theorem sutvaGammaHat_apply (ω : Ω) : sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω =
  (psdPinv ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀)).mulVec
    (((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec
      (fun i ↦ sutvaGHat P W Y₁ Y₀ i ω)) := by rfl

private lemma sutvaGammaHat_eq_sum (r : Fin 2) (ω : Ω) : sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω r =
    ∑ i : Fin n, sutvaProjQ P W a₁ a₀ r i * sutvaGHat P W Y₁ Y₀ i ω := by
  rw [sutvaGammaHat_apply, Matrix.mulVec_mulVec]; rfl

/-- Plug-in SUTVA control variate estimator `sutvaPlugInCV`. -/
noncomputable def sutvaPlugInCV (ω : Ω) : ℝ :=
  sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω) ω
theorem sutvaPlugInCV_def : sutvaPlugInCV P W Y₁ Y₀ a₁ a₀ =
  fun ω ↦ sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω) ω := by rfl
@[simp, grind =] theorem sutvaPlugInCV_apply (ω : Ω) : sutvaPlugInCV P W Y₁ Y₀ a₁ a₀ ω =
  sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω) ω := by rfl

private lemma sutvaPlugInCV_eq_sub_sum (ω : Ω) : sutvaPlugInCV P W Y₁ Y₀ a₁ a₀ ω =
    sutvaCV P W Y₁ Y₀ a₁ a₀ (sutvaOptGamma P W Y₁ Y₀ a₁ a₀) ω -
      ∑ r : Fin 2, (sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω r - sutvaOptGamma P W Y₁ Y₀ a₁ a₀ r) *
        sutvaXCentered P W a₁ a₀ r ω := by
  rw [sutvaPlugInCV_apply, sutvaCV_apply, sutvaCV_apply, Fin.sum_univ_two]
  simp only [sutvaXCentered, ↓reduceIte, fin2_one_ne_zero]; ring
private noncomputable def sutvaPlugInWeightZ (r : Fin 2) (i : Fin n) : ℝ :=
  sutvaProjQ P W a₁ a₀ r i * (Y₁ i / (sutvaPi P W i) ^ 2 - Y₀ i / (1 - sutvaPi P W i) ^ 2)
end PlugInDefs

/-- Centered deviation identity for `sutvaGHat`. -/
theorem sutvaGHat_sub_sutvaBaselineG {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hpi : ∀ j, 0 < sutvaPi P W j ∧ sutvaPi P W j < 1) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n) (ω : Ω) :
    sutvaGHat P W Y₁ Y₀ i ω - sutvaBaselineG P W Y₁ Y₀ i =
      (Y₁ i / (sutvaPi P W i) ^ 2 - Y₀ i / (1 - sutvaPi P W i) ^ 2) *
        (boolIndicator W i ω - sutvaPi P W i) := by
  rw [sutvaGHat_eq, sutvaBaselineG_apply hpi Y₁ Y₀ i, boolNegIndicator_eq_one_sub]
  field_simp [(hpi i).1.ne', (sub_pos.mpr (hpi i).2).ne']; ring

private lemma sutvaGammaHat_sub_sutvaOptGamma_eq {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hpi : ∀ j, 0 < sutvaPi P W j ∧ sutvaPi P W j < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) (r : Fin 2)
    (ω : Ω) : sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω r - sutvaOptGamma P W Y₁ Y₀ a₁ a₀ r =
      ∑ i : Fin n, sutvaPlugInWeightZ P W Y₁ Y₀ a₁ a₀ r i *
        (boolIndicator W i ω - sutvaPi P W i) := by
  have hdiff : sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω r - sutvaOptGamma P W Y₁ Y₀ a₁ a₀ r =
      ((sutvaProjQ P W a₁ a₀).mulVec
        (fun i ↦ sutvaGHat P W Y₁ Y₀ i ω - sutvaBaselineG P W Y₁ Y₀ i)) r := by
    rw [sutvaGammaHat_apply, sutvaOptGamma_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
  rw [hdiff, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sutvaGHat_sub_sutvaBaselineG hpi Y₁ Y₀ i ω, sutvaPlugInWeightZ, mul_assoc]

/-- Measurability of `sutvaPlugInCV` when coordinate assignments are measurable. -/
theorem measurable_sutvaPlugInCV (P : Measure Ω) {W : Fin n → Ω → Bool}
    (hW : ∀ i, Measurable (W i)) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    Measurable (sutvaPlugInCV P W Y₁ Y₀ a₁ a₀) := by
  have hmG (i : Fin n) : Measurable (sutvaGHat P W Y₁ Y₀ i) := by
    rw [funext (sutvaGHat_eq P W Y₁ Y₀ i)]
    exact (((measurable_boolIndicator hW i).const_mul _).div_const _).add
      (((measurable_boolNegIndicator hW i).const_mul _).div_const _)
  have hmγ (r : Fin 2) : Measurable (fun ω ↦ sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω r) := by
    simp_rw [sutvaGammaHat_eq_sum]; exact Finset.measurable_sum _ fun i _ ↦ (hmG i).const_mul _
  simp_rw [sutvaPlugInCV_def, sutvaCV_apply]
  exact ((measurable_sutvaHT P hW Y₁ Y₀).sub ((hmγ 0).mul
    (((Finset.measurable_sum _ fun i _ ↦ (measurable_boolIndicator hW i).const_mul _).const_mul
      _).sub measurable_const))).sub ((hmγ 1).mul (((Finset.measurable_sum _ fun i _ ↦
        (measurable_boolNegIndicator hW i).const_mul _).const_mul _).sub measurable_const))

/-- Regularity conditions on $A = [a(1), -a(0)]$: boundedness $|a_i(1)|, |a_i(0)| \le \overline{a}$
and minimum-eigenvalue bound $\lambda_2(A^T \Sigma A) \ge \underline{\lambda}_\Sigma n > 0$. -/
structure IsSUTVARegularBases (P : Measure Ω) (W : Fin n → Ω → Bool) (a₁ a₀ : Fin n → ℝ)
    (a_bar lam_Sigma : ℝ) : Prop where
  /-- Minimum-eigenvalue constant `lam_Sigma` is strictly positive. -/
  lam_Sigma_pos : 0 < lam_Sigma
  /-- Treatment basis coordinates satisfy `|a₁ i| ≤ a_bar`. -/
  bdd₁ : ∀ i : Fin n, |a₁ i| ≤ a_bar
  /-- Control basis coordinates satisfy `|a₀ i| ≤ a_bar`. -/
  bdd₀ : ∀ i : Fin n, |a₀ i| ≤ a_bar
  /-- Smallest eigenvalue of `Aᵀ Σ A` is bounded below by `lam_Sigma * n`. -/
  eigenvalue_ge : lam_Sigma * (n : ℝ) ≤
    sortedEigenvalue ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀) 1

private lemma isSymm_gram_sutvaBasisMatrix (P : Measure Ω) (W : Fin n → Ω → Bool)
    (a₁ a₀ : Fin n → ℝ) :
    ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_sutvaCovMatrix P W).eq, Matrix.mul_assoc]
private lemma abs_sutvaBasisMatrix_le {P : Measure Ω} {W : Fin n → Ω → Bool} {a₁ a₀ : Fin n → ℝ}
    {a_bar lam_Sigma : ℝ} (hreg : IsSUTVARegularBases P W a₁ a₀ a_bar lam_Sigma) (i : Fin n)
    (r : Fin 2) : |sutvaBasisMatrix a₁ a₀ i r| ≤ a_bar := by
  by_cases hr : r = 0 <;> simp only [sutvaBasisMatrix_apply, hr, ↓reduceIte, abs_neg]
  · exact hreg.bdd₁ i
  · exact hreg.bdd₀ i
private lemma abs_sutvaBaselineG_le {P : Measure Ω} {W : Fin n → Ω → Bool}
    {N : Fin n → Finset (Fin n)} {π_lo d_bar α β y_bar : ℝ}
    (hdes : IsSUTVADesign P W N π_lo d_bar α β) {Y₁ Y₀ : Fin n → ℝ}
    (hY₁ : ∀ i, |Y₁ i| ≤ y_bar) (hY₀ : ∀ i, |Y₀ i| ≤ y_bar) (i : Fin n) :
    |sutvaBaselineG P W Y₁ Y₀ i| ≤ (2 * y_bar / π_lo) * (n : ℝ) ^ β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hy_nn : 0 ≤ y_bar := (abs_nonneg _).trans (hY₁ i)
  have hlo : 0 < π_lo * (n : ℝ) ^ (-β) := mul_pos hdes.π_lo_pos (Real.rpow_pos_of_pos hn_pos (-β))
  have hdiv {y p : ℝ} (hy : |y| ≤ y_bar) (hp : π_lo * (n : ℝ) ^ (-β) ≤ p) :
      |y / p| ≤ (y_bar / π_lo) * (n : ℝ) ^ β := by
    rw [abs_div, abs_of_pos (hlo.trans_le hp)]
    exact (div_le_div₀ hy_nn hy hlo hp).trans_eq
      (by rw [Real.rpow_neg hn_pos.le, div_mul_eq_div_div, div_inv_eq_mul])
  rw [sutvaBaselineG_apply hdes.sutvaPi_pos_and_lt_one Y₁ Y₀ i]
  exact (abs_add_le _ _).trans ((add_le_add (hdiv (hY₁ i) (hdes.positivity_treat i))
    (hdiv (hY₀ i) (hdes.positivity_ctrl i))).trans_eq (by ring))

section ProbPlugIn
variable {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}

private lemma integrable_sutvaGHat (hW : ∀ j, Measurable (W j)) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n) :
    Integrable (sutvaGHat P W Y₁ Y₀ i) P := by
  rw [funext (sutvaGHat_eq P W Y₁ Y₀ i)]; exact
    ((((memLp_two_boolIndicator hW i).integrable one_le_two).const_mul _).div_const _).add
      ((((memLp_two_boolNegIndicator hW i).integrable one_le_two).const_mul _).div_const _)

/-- Unbiasedness of `sutvaGHat`: `∫ ω, sutvaGHat P W Y₁ Y₀ i ω ∂P = sutvaBaselineG P W Y₁ Y₀ i`. -/
theorem integral_sutvaGHat (hW : ∀ j, Measurable (W j))
    (hpi : ∀ j, 0 < sutvaPi P W j ∧ sutvaPi P W j < 1) (Y₁ Y₀ : Fin n → ℝ) (i : Fin n) :
    ∫ ω, sutvaGHat P W Y₁ Y₀ i ω ∂P = sutvaBaselineG P W Y₁ Y₀ i := by
  have h0 : ∫ ω, (sutvaGHat P W Y₁ Y₀ i ω - sutvaBaselineG P W Y₁ Y₀ i) ∂P = 0 := by
    simp_rw [sutvaGHat_sub_sutvaBaselineG hpi Y₁ Y₀ i]
    rw [integral_const_mul, integral_boolIndicator_sub_sutvaPi hW i, mul_zero]
  rw [integral_sub (integrable_sutvaGHat hW Y₁ Y₀ i) (integrable_const _), integral_const,
    probReal_univ, one_smul] at h0; exact sub_eq_zero.mp h0

/-- Unbiasedness of `sutvaGammaHat`: each coordinate has expectation equal to `sutvaOptGamma`. -/
theorem integral_sutvaGammaHat (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    (fun r : Fin 2 ↦ ∫ ω, sutvaGammaHat P W Y₁ Y₀ a₁ a₀ ω r ∂P) =
      sutvaOptGamma P W Y₁ Y₀ a₁ a₀ := by
  ext r; simp_rw [sutvaGammaHat_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_sutvaGHat hW Y₁ Y₀ i).const_mul _]
  simp_rw [integral_const_mul, integral_sutvaGHat hW hpi Y₁ Y₀]
  rw [sutvaOptGamma_def, Matrix.mulVec_mulVec]; rfl

/-- Growth bound on optimal SUTVA control-variate coefficients:
$|\gamma^*_r| \le (2 \overline{y} \sqrt{\overline{d}} /
(\underline{\pi} \sqrt{\underline{\lambda}_\Sigma})) n^{\alpha / 2 + \beta}$. -/
theorem abs_sutvaOptGamma_le (hn : 0 < n) {N : Fin n → Finset (Fin n)}
    {π_lo d_bar α β a_bar lam_Sigma y_bar : ℝ} {Y₁ Y₀ a₁ a₀ : Fin n → ℝ}
    (hdes : IsSUTVADesign P W N π_lo d_bar α β)
    (hreg : IsSUTVARegularBases P W a₁ a₀ a_bar lam_Sigma) (hY₁ : ∀ i, |Y₁ i| ≤ y_bar)
    (hY₀ : ∀ i, |Y₀ i| ≤ y_bar) (r : Fin 2) : |sutvaOptGamma P W Y₁ Y₀ a₁ a₀ r| ≤
      (2 * y_bar * Real.sqrt d_bar / (π_lo * Real.sqrt lam_Sigma)) * (n : ℝ) ^ (α / 2 + β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy_nn : 0 ≤ y_bar := (abs_nonneg _).trans (hY₁ ⟨0, hn⟩)
  let A := sutvaBasisMatrix a₁ a₀; let S := sutvaCovMatrix P W; let M := Aᵀ * S * A
  let G := sutvaBaselineG P W Y₁ Y₀; let γOpt := sutvaOptGamma P W Y₁ Y₀ a₁ a₀
  have hM_symm : M.IsSymm := isSymm_gram_sutvaBasisMatrix P W a₁ a₀
  have hU_nn : 0 ≤ (2 * y_bar / π_lo) * (n : ℝ) ^ β := mul_nonneg
    (div_nonneg (mul_nonneg zero_le_two hy_nn) hdes.π_lo_pos.le) (Real.rpow_nonneg hn_pos.le β)
  have hGSG : dotProduct G (S.mulVec G) ≤
      (n : ℝ) * (d_bar * (n : ℝ) ^ α) * ((2 * y_bar / π_lo) * (n : ℝ) ^ β) ^ 2 := by
    dsimp only [G, S]; rw [sutvaCovMatrix_def]
    simpa only [Fintype.card_fin] using dotProduct_covMatrixOfRV_mulVec_le hdes.dep_boolIndicator
      (boolIndicator_mem_Icc W) hdes.card_le hU_nn (abs_sutvaBaselineG_le hdes hY₁ hY₀)
  have hquad_le : dotProduct γOpt (M.mulVec γOpt) ≤ dotProduct G (S.mulVec G) := by
    have heq : dotProduct γOpt (M.mulVec γOpt) =
        dotProduct G ((S * A * psdPinv M * Aᵀ * S).mulVec G) := by
      dsimp only [γOpt]; rw [sutvaOptGamma_def, Matrix.mulVec_mulVec (M := M), dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec,
        (isSymm_psdPinv hM_symm).eq, ← Matrix.mul_assoc, psdPinv_def, Matrix.pinv_mul_self_mul_pinv,
        ← psdPinv_def, quad_sutvaCov_transpose_eq]
    exact heq.trans_le
      (dotProduct_mulVec_psdPinv_quadratic_le (posSemidef_sutvaCovMatrix hdes.measurable) A G)
  have h1 : (γOpt r) ^ 2 ≤ dotProduct γOpt γOpt := by
    rw [dotProduct, Fin.sum_univ_two]
    fin_cases r <;> dsimp <;> nlinarith [sq_nonneg (γOpt 0), sq_nonneg (γOpt 1)]
  have hquad_ge : (lam_Sigma * (n : ℝ)) * (γOpt r) ^ 2 ≤ dotProduct γOpt (M.mulVec γOpt) :=
    (mul_le_mul_of_nonneg_left h1 (mul_pos hreg.lam_Sigma_pos hn_pos).le).trans
      (le_dotProduct_mulVec_of_le_sortedEigenvalue_one hM_symm hreg.eigenvalue_ge γOpt)
  let B := (2 * y_bar * Real.sqrt d_bar / (π_lo * Real.sqrt lam_Sigma)) * (n : ℝ) ^ (α / 2 + β)
  have hB_nn : 0 ≤ B := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hy_nn)
    (Real.sqrt_nonneg _)) (mul_nonneg hdes.π_lo_pos.le (Real.sqrt_nonneg _)))
    (Real.rpow_nonneg hn_pos.le _)
  refine abs_le.mpr (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ((hquad_ge.trans
    (hquad_le.trans hGSG)).trans_eq ?_) (mul_pos hreg.lam_Sigma_pos hn_pos)) hB_nn)
  have hrpow : ((n : ℝ) ^ (α / 2 + β)) ^ 2 = (n : ℝ) ^ α * ((n : ℝ) ^ β) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
  change (n : ℝ) * (d_bar * (n : ℝ) ^ α) * (2 * y_bar / π_lo * (n : ℝ) ^ β) ^ 2 =
    lam_Sigma * (n : ℝ) *
      (2 * y_bar * Real.sqrt d_bar / (π_lo * Real.sqrt lam_Sigma) * (n : ℝ) ^ (α / 2 + β)) ^ 2
  simp_rw [mul_pow, div_pow, mul_pow, hrpow, Real.sq_sqrt hdes.d_bar_pos.le,
    Real.sq_sqrt hreg.lam_Sigma_pos.le]; field_simp [hdes.π_lo_pos.ne', hreg.lam_Sigma_pos.ne']

private lemma abs_sutvaPlugInWeightZ_le (hn : 0 < n) {N : Fin n → Finset (Fin n)}
    {π_lo d_bar α β a_bar lam_Sigma y_bar : ℝ} {Y₁ Y₀ a₁ a₀ : Fin n → ℝ}
    (hdes : IsSUTVADesign P W N π_lo d_bar α β)
    (hreg : IsSUTVARegularBases P W a₁ a₀ a_bar lam_Sigma) (hY₁ : ∀ j, |Y₁ j| ≤ y_bar)
    (hY₀ : ∀ j, |Y₀ j| ≤ y_bar) (r : Fin 2) (i : Fin n) :
    |sutvaPlugInWeightZ P W Y₁ Y₀ a₁ a₀ r i| ≤
      (4 * y_bar * a_bar * d_bar / (π_lo ^ 2 * lam_Sigma)) * (n : ℝ) ^ (α + 2 * β - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy_nn : 0 ≤ y_bar := (abs_nonneg _).trans (hY₁ i)
  have ha_nn : 0 ≤ a_bar := (abs_nonneg _).trans (hreg.bdd₁ i)
  let A := sutvaBasisMatrix a₁ a₀; let S := sutvaCovMatrix P W; let M := Aᵀ * S * A
  have hM_symm : M.IsSymm := isSymm_gram_sutvaBasisMatrix P W a₁ a₀
  have hc_pos : 0 < lam_Sigma * (n : ℝ) := mul_pos hreg.lam_Sigma_pos hn_pos
  have hpinv_le (s : Fin 2) : |psdPinv M r s| ≤ (lam_Sigma * (n : ℝ))⁻¹ := by
    rw [psdPinv_eq_inv_of_posDef (posDef_of_le_sortedEigenvalue_one hM_symm hc_pos
      hreg.eigenvalue_ge)]
    exact abs_inv_apply_le_of_le_sortedEigenvalue_one hM_symm hc_pos hreg.eigenvalue_ge r s
  have hAtS_le (s : Fin 2) : |(Aᵀ * S) s i| ≤ (d_bar * (n : ℝ) ^ α) * a_bar := by
    have heq : (Aᵀ * S) s i = (S.mulVec (fun j ↦ A j s)) i := by
      rw [← Matrix.transpose_apply (Aᵀ * S), Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_sutvaCovMatrix P W).eq]; rfl
    exact heq ▸ abs_mulVec_covMatrixOfRV_le hdes.dep_boolIndicator (boolIndicator_mem_Icc W)
      hdes.card_le ha_nn (fun j ↦ abs_sutvaBasisMatrix_le hreg j s) i
  have hQ_nn : 0 ≤ 2 * (lam_Sigma * (n : ℝ))⁻¹ * ((d_bar * (n : ℝ) ^ α) * a_bar) :=
    mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hc_pos.le))
      (mul_nonneg (mul_nonneg hdes.d_bar_pos.le (Real.rpow_nonneg hn_pos.le α)) ha_nn)
  have hterm (s : Fin 2) : |psdPinv M r s * (Aᵀ * S) s i| ≤
      (lam_Sigma * (n : ℝ))⁻¹ * ((d_bar * (n : ℝ) ^ α) * a_bar) :=
    (abs_mul _ _).trans_le
      (mul_le_mul (hpinv_le s) (hAtS_le s) (abs_nonneg _) (inv_nonneg.mpr hc_pos.le))
  have hQ_le : |sutvaProjQ P W a₁ a₀ r i| ≤
      2 * (lam_Sigma * (n : ℝ))⁻¹ * ((d_bar * (n : ℝ) ^ α) * a_bar) := by
    dsimp only [sutvaProjQ]; rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact (abs_add_le _ _).trans (by linarith [hterm 0, hterm 1])
  have hlo : 0 < π_lo * (n : ℝ) ^ (-β) := mul_pos hdes.π_lo_pos (Real.rpow_pos_of_pos hn_pos (-β))
  have hdiv2 {y p : ℝ} (hy : |y| ≤ y_bar) (hp : π_lo * (n : ℝ) ^ (-β) ≤ p) :
      |y / p ^ 2| ≤ (y_bar / π_lo ^ 2) * (n : ℝ) ^ (2 * β) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos (hlo.trans_le hp))]
    refine ((div_le_div_of_nonneg_right hy (sq_nonneg _)).trans (div_le_div_of_nonneg_left hy_nn
      (sq_pos_of_pos hlo) (pow_le_pow_left₀ hlo.le hp 2))).trans_eq ?_
    rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]; congr 2; ring
  have hY_le : |Y₁ i / (sutvaPi P W i) ^ 2 - Y₀ i / (1 - sutvaPi P W i) ^ 2| ≤
      (2 * y_bar / π_lo ^ 2) * (n : ℝ) ^ (2 * β) :=
    (abs_sub _ _).trans ((add_le_add (hdiv2 (hY₁ i) (hdes.positivity_treat i))
      (hdiv2 (hY₀ i) (hdes.positivity_ctrl i))).trans_eq (by ring))
  rw [sutvaPlugInWeightZ, abs_mul]; refine (mul_le_mul hQ_le hY_le (abs_nonneg _) hQ_nn).trans_eq ?_
  have hrpow_tot : (n : ℝ) ^ α * (n : ℝ) ^ (2 * β) / (n : ℝ) = (n : ℝ) ^ (α + 2 * β - 1) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne']
  rw [← hrpow_tot]; field_simp [hdes.π_lo_pos.ne', hreg.lam_Sigma_pos.ne', hn_pos.ne']; ring
private lemma abs_boolIndicator_sub_sutvaPi_le (hW : ∀ i, Measurable (W i)) (i : Fin n) (ω : Ω) :
    |boolIndicator W i ω - sutvaPi P W i| ≤ 1 := by
  rw [sutvaPi_apply, ← integral_boolIndicator_eq_measureReal hW i]
  exact abs_sub_integral_le_one_of_mem_Icc (measurable_boolIndicator hW i)
    (boolIndicator_mem_Icc W i) ω
end ProbPlugIn
end PlugInSingleStep

section AsymptoticTheorems
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)}
  {W : (n : ℕ) → Fin n → Ω n → Bool} {N : (n : ℕ) → Fin n → Finset (Fin n)}
  {Y₁ Y₀ a₁ a₀ : (n : ℕ) → Fin n → ℝ} {π_lo d_bar α β a_bar lam_Sigma y_bar : ℝ}

private lemma ev_dep (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β) :
    ∀ᶠ n in atTop, HasDependencyNeighborhoods (P n)
      (fun i ω ↦ boolIndicator (W n) i ω - sutvaPi (P n) (W n) i) (N n) :=
  hdes.mono fun _ hd ↦ hd.dep_boolIndicator.comp fun _ ↦ measurable_id.sub_const _
private lemma ev_wθ (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β)
    (hY₁ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar)
    (hY₀ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₀ n i| ≤ y_bar) : ∀ᶠ n in atTop, ∀ i,
      |sutvaBaselineG (P n) (W n) (Y₁ n) (Y₀ n) i| ≤ (2 * y_bar / π_lo) * (n : ℝ) ^ β := by
  filter_upwards [hdes, hY₁, hY₀] with _ hd hy1 hy0 i; exact abs_sutvaBaselineG_le hd hy1 hy0 i
private lemma ev_wX
    (hreg : ∀ᶠ n in atTop, IsSUTVARegularBases (P n) (W n) (a₁ n) (a₀ n) a_bar lam_Sigma) :
    ∀ᶠ n in atTop, ∀ (r : Fin 2) i, |sutvaBasisMatrix (a₁ n) (a₀ n) i r| ≤ a_bar :=
  hreg.mono fun _ hr r i ↦ abs_sutvaBasisMatrix_le hr i r

variable [∀ n, IsProbabilityMeasure (P n)]

private lemma ev_mean (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β) :
    ∀ᶠ n in atTop, ∀ i, ∫ ω, (boolIndicator (W n) i ω - sutvaPi (P n) (W n) i) ∂(P n) = 0 :=
  hdes.mono fun _ hd i ↦ integral_boolIndicator_sub_sutvaPi hd.measurable i
private lemma ev_bdd (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β) :
    ∀ᶠ n in atTop, ∀ i ω, |boolIndicator (W n) i ω - sutvaPi (P n) (W n) i| ≤ 1 :=
  hdes.mono fun _ hd i ω ↦ abs_boolIndicator_sub_sutvaPi_le hd.measurable i ω
private lemma ev_γOpt (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n in atTop, IsSUTVARegularBases (P n) (W n) (a₁ n) (a₀ n) a_bar lam_Sigma)
    (hY₁ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar)
    (hY₀ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₀ n i| ≤ y_bar) :
    ∀ᶠ n in atTop, ∀ r, |sutvaOptGamma (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n) r| ≤
      (2 * y_bar * Real.sqrt d_bar / (π_lo * Real.sqrt lam_Sigma)) * (n : ℝ) ^ (α / 2 + β) := by
  filter_upwards [eventually_gt_atTop 0, hdes, hreg, hY₁, hY₀] with _ hn hd hr hy1 hy0 r
  exact abs_sutvaOptGamma_le hn hd hr hy1 hy0 r
private lemma ev_wZ (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n in atTop, IsSUTVARegularBases (P n) (W n) (a₁ n) (a₀ n) a_bar lam_Sigma)
    (hY₁ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar)
    (hY₀ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₀ n i| ≤ y_bar) :
    ∀ᶠ n in atTop, ∀ r i, |sutvaPlugInWeightZ (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n) r i| ≤
      (4 * y_bar * a_bar * d_bar / (π_lo ^ 2 * lam_Sigma)) * (n : ℝ) ^ (α + 2 * β - 1) := by
  filter_upwards [eventually_gt_atTop 0, hdes, hreg, hY₁, hY₀] with _ hn hd hr hy1 hy0 r i
  exact abs_sutvaPlugInWeightZ_le hn hd hr hy1 hy0 r i

/-- Consistency of the plug-in SUTVA control variate estimator: under `3 * α + 4 * β < 1`,
$\widehat{\tau}^{\mathrm{CV}}(\widehat{\gamma}^{\mathrm{HT}}) - \tau \xrightarrow{p} 0$. -/
theorem tendsto_sutvaPlugInCV_consistency
    (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n in atTop, IsSUTVARegularBases (P n) (W n) (a₁ n) (a₀ n) a_bar lam_Sigma)
    (h34 : 3 * α + 4 * β < 1) (hY₁ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar)
    (hY₀ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₀ n i| ≤ y_bar) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |sutvaPlugInCV (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n) ω - sutvaATE (Y₁ n) (Y₀ n)|})
      atTop (𝓝 0) := by
  obtain ⟨_, hd0⟩ := hdes.exists
  exact tendsto_plugInControlVariate_consistency (K := 1)
    (γHat := fun n r ω ↦ sutvaGammaHat (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n) ω r)
    hd0.α_nonneg hd0.β_nonneg h34 (Eventually.of_forall fun _ ↦ by simp) (ev_dep hdes)
    (ev_mean hdes) (ev_bdd hdes) (hdes.mono fun _ hd ↦ hd.card_le) (ev_wθ hdes hY₁ hY₀)
    (ev_wX (a₁ := a₁) (a₀ := a₀) hreg) (ev_γOpt hdes hreg hY₁ hY₀) (ev_wZ hdes hreg hY₁ hY₀)
    (hdes.mono fun _ hd ω ↦ sutvaCV_sub_sutvaATE hd.sutvaPi_pos_and_lt_one _ _ _ _ _ ω)
    (Eventually.of_forall fun n r ω ↦ sutvaXCentered_eq (P n) (W n) (a₁ n) (a₀ n) r ω)
    (hdes.mono fun _ hd r ω ↦ sutvaGammaHat_sub_sutvaOptGamma_eq hd.sutvaPi_pos_and_lt_one _ _ _ _
      r ω) (Eventually.of_forall fun n ω ↦ sutvaPlugInCV_eq_sub_sum (P n) (W n) (Y₁ n) (Y₀ n)
        (a₁ n) (a₀ n) ω) hε

/-- First-order asymptotic variance equivalence for the plug-in SUTVA control variate estimator:
under `4 * α + 4 * β < 1`,
$n (\mathrm{Var}(\widehat{\tau}^{\mathrm{CV}}(\widehat{\gamma}^{\mathrm{HT}})) -
\mathrm{Var}(\widehat{\tau}^{\mathrm{CV}}(\gamma^*))) \to 0$. -/
theorem tendsto_sutvaPlugInCV_variance_sub
    (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n in atTop, IsSUTVARegularBases (P n) (W n) (a₁ n) (a₀ n) a_bar lam_Sigma)
    (h44 : 4 * α + 4 * β < 1) (hY₁ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar)
    (hY₀ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₀ n i| ≤ y_bar) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (variance (sutvaPlugInCV (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n)) (P n) -
        variance (sutvaCV (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n)
          (sutvaOptGamma (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n))) (P n))) atTop (𝓝 0) := by
  obtain ⟨_, hd0⟩ := hdes.exists
  exact tendsto_plugInControlVariate_variance_sub (K := 1)
    (γHat := fun n r ω ↦ sutvaGammaHat (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n) ω r)
    hd0.α_nonneg hd0.β_nonneg h44 (Eventually.of_forall fun _ ↦ by simp) (ev_dep hdes)
    (ev_mean hdes) (ev_bdd hdes) (hdes.mono fun _ hd ↦ hd.card_le) (ev_wθ hdes hY₁ hY₀)
    (ev_wX (a₁ := a₁) (a₀ := a₀) hreg) (ev_γOpt hdes hreg hY₁ hY₀) (ev_wZ hdes hreg hY₁ hY₀)
    (hdes.mono fun _ hd ω ↦ sutvaCV_sub_sutvaATE hd.sutvaPi_pos_and_lt_one _ _ _ _ _ ω)
    (Eventually.of_forall fun n r ω ↦ sutvaXCentered_eq (P n) (W n) (a₁ n) (a₀ n) r ω)
    (hdes.mono fun _ hd r ω ↦ sutvaGammaHat_sub_sutvaOptGamma_eq hd.sutvaPi_pos_and_lt_one _ _ _ _
      r ω) (Eventually.of_forall fun n ω ↦ sutvaPlugInCV_eq_sub_sum (P n) (W n) (Y₁ n) (Y₀ n)
        (a₁ n) (a₀ n) ω)

/-- Studentized asymptotic normality of the plug-in SUTVA control variate estimator: under
`7 * α + 6 * β < 1` and $n \mathrm{Var}(\widehat{\tau}^{\mathrm{CV}}(\gamma^*)) \ge \underline{c}$
eventually ($\underline{c} > 0$), $(\widehat{\tau}^{\mathrm{CV}}(\widehat{\gamma}^{\mathrm{HT}}) -
\tau) / \sqrt{\mathrm{Var}(\widehat{\tau}^{\mathrm{CV}}(\widehat{\gamma}^{\mathrm{HT}}))}
\xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_sutvaPlugInCV_studentized {c_lo : ℝ}
    (hW : ∀ n i, Measurable (W n i))
    (hdes : ∀ᶠ n in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n in atTop, IsSUTVARegularBases (P n) (W n) (a₁ n) (a₀ n) a_bar lam_Sigma)
    (h76 : 7 * α + 6 * β < 1) (hY₁ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar)
    (hY₀ : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₀ n i| ≤ y_bar) (hc_lo : 0 < c_lo)
    (hvar_lo : ∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) * variance
      (sutvaCV (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n)
        (sutvaOptGamma (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n))) (P n)) :
    TendstoInDistribution (fun n ω ↦
      (sutvaPlugInCV (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n) ω - sutvaATE (Y₁ n) (Y₀ n)) /
        Real.sqrt (variance (sutvaPlugInCV (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n)) (P n)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  obtain ⟨_, hd0⟩ := hdes.exists
  exact tendstoInDistribution_plugInControlVariate_studentized (K := 1)
    (γHat := fun n r ω ↦ sutvaGammaHat (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n) ω r)
    hd0.α_nonneg hd0.β_nonneg h76
    (fun n ↦ measurable_sutvaPlugInCV (P n) (hW n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n))
    (Eventually.of_forall fun _ ↦ by simp) (ev_dep hdes) (ev_mean hdes) (ev_bdd hdes)
    (hdes.mono fun _ hd ↦ hd.card_le) (ev_wθ hdes hY₁ hY₀) (ev_wX (a₁ := a₁) (a₀ := a₀) hreg)
    (ev_γOpt hdes hreg hY₁ hY₀) (ev_wZ hdes hreg hY₁ hY₀)
    (hdes.mono fun _ hd ω ↦ sutvaCV_sub_sutvaATE hd.sutvaPi_pos_and_lt_one _ _ _ _ _ ω)
    (Eventually.of_forall fun n r ω ↦ sutvaXCentered_eq (P n) (W n) (a₁ n) (a₀ n) r ω)
    (hdes.mono fun _ hd r ω ↦ sutvaGammaHat_sub_sutvaOptGamma_eq hd.sutvaPi_pos_and_lt_one _ _ _ _
      r ω) (Eventually.of_forall fun n ω ↦ sutvaPlugInCV_eq_sub_sum (P n) (W n) (Y₁ n) (Y₀ n)
        (a₁ n) (a₀ n) ω) hc_lo hvar_lo
private lemma diag_gram_and_bounds (n : ℕ) (hn : 2 ≤ n) :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure (Fin n → Bool) := bernoulliDesignMeasure (fun _ : Fin n ↦ pHalf)
    let a₁ : Fin n → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 else 0
    let a₀ : Fin n → ℝ := fun i ↦ if i.1 % 2 = 0 then 0 else 1
    let c₀ : ℝ := (1 / 4 : ℝ) * ∑ i : Fin n, (a₁ i) ^ 2
    let c₁ : ℝ := (1 / 4 : ℝ) * ∑ i : Fin n, (a₀ i) ^ 2
    ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀ =
      Matrix.diagonal ![c₀, c₁]) ∧ (n : ℝ) / 12 ≤ c₀ ∧ (n : ℝ) / 12 ≤ c₁ := by
  intro pHalf P a₁ a₀ c₀ c₁
  have hcov : sutvaCovMatrix P bernoulliCoord = Matrix.diagonal (fun _ : Fin n ↦ (1 / 4 : ℝ)) := by
    rw [sutvaCovMatrix_bernoulliDesignMeasure]; ext i j; by_cases hij : i =
      j <;> simp [hij, pHalf]; norm_num
  have hM : (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord * sutvaBasisMatrix a₁ a₀ =
      Matrix.diagonal ![c₀, c₁] := by
    have hmul0 : ∀ i : Fin n,
        ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord) (0 : Fin 2) i =
          a₁ i * (1 / 4 : ℝ) := fun i ↦ by
      rw [Matrix.mul_apply, hcov]
      have hs : ∑ x : Fin n, (sutvaBasisMatrix a₁ a₀)ᵀ (0 : Fin 2) x *
          (Matrix.diagonal fun _ : Fin n ↦ (1 / 4 : ℝ)) x i =
          (sutvaBasisMatrix a₁ a₀)ᵀ (0 : Fin 2) i * (1 / 4 : ℝ) := by
        simp [Matrix.diagonal_apply, Finset.sum_ite_eq', Finset.mem_univ]
      rw [hs, Matrix.transpose_apply, sutvaBasisMatrix_apply]; rfl
    have hmul1 : ∀ i : Fin n,
        ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P bernoulliCoord) (1 : Fin 2) i =
          -a₀ i * (1 / 4 : ℝ) := fun i ↦ by
      rw [Matrix.mul_apply, hcov]
      have hs : ∑ x : Fin n, (sutvaBasisMatrix a₁ a₀)ᵀ (1 : Fin 2) x *
          (Matrix.diagonal fun _ : Fin n ↦ (1 / 4 : ℝ)) x i =
          (sutvaBasisMatrix a₁ a₀)ᵀ (1 : Fin 2) i * (1 / 4 : ℝ) := by
        simp [Matrix.diagonal_apply, Finset.sum_ite_eq', Finset.mem_univ]
      rw [hs, Matrix.transpose_apply, sutvaBasisMatrix_apply]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    ext r s; fin_cases r <;> fin_cases s
    · rw [Matrix.mul_apply]; simp only [Fin.zero_eta]
      simp_rw [hmul0, sutvaBasisMatrix_apply]
      simp only [↓reduceIte, Matrix.diagonal_apply, Matrix.cons_val_zero, c₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · rw [Matrix.mul_apply]; simp only [Fin.zero_eta, Fin.mk_one]
      simp_rw [hmul0, sutvaBasisMatrix_apply]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.diagonal_apply, zero_ne_one]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; dsimp only [a₁, a₀]; split_ifs <;> simp
    · rw [Matrix.mul_apply]; simp only [Fin.zero_eta, Fin.mk_one]
      simp_rw [hmul1, sutvaBasisMatrix_apply]
      simp only [↓reduceIte, Matrix.diagonal_apply, Fin.isValue, one_ne_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; dsimp only [a₁, a₀]; split_ifs <;> simp
    · rw [Matrix.mul_apply]; simp only [Fin.mk_one]
      simp_rw [hmul1, sutvaBasisMatrix_apply]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.diagonal_apply,
        Matrix.cons_val_one, c₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  let E := Finset.univ.filter (fun i : Fin n ↦ i.1 % 2 = 0)
  let O := Finset.univ.filter (fun i : Fin n ↦ ¬(i.1 % 2 = 0))
  have hpart : E.card + O.card = n := by
    have h := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
      (fun i : Fin n ↦ i.1 % 2 = 0)
    simpa [E, O, Finset.card_univ, Fintype.card_fin] using h
  have hEO : O.card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ ⟨i.1 - 1, by omega⟩) (fun x hx ↦ ?_)
      (fun x hx y hy hxy ↦ ?_)
    · simp only [E, O, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
    · simp only [O, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      have hx1 : 1 ≤ x.1 := by omega
      have hy1 : 1 ≤ y.1 := by omega
      have hxv := congrArg Fin.val hxy
      dsimp only at hxv
      ext; omega
  have hOE : E.card ≤ O.card + 1 := by
    let shift : Fin n → Fin n := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    by_cases hn_even : n % 2 = 0
    · have hle : E.card ≤ O.card := by
        refine Finset.card_le_card_of_injOn shift (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
        · simp only [E, O, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hxlt : x.1 + 1 < n := by omega
          dsimp only [shift]; rw [Nat.mod_eq_of_lt hxlt]; omega
        · simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
          have hxlt : x.1 + 1 < n := by omega
          have hylt : y.1 + 1 < n := by omega
          have hxv := congrArg Fin.val hxy
          dsimp only [shift] at hxv
          rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hxv
          ext; omega
      omega
    · let last : Fin n := ⟨n - 1, by omega⟩
      have hlast : last ∈ E := by simp [E, last]; omega
      have hle : (E.erase last).card ≤ O.card := by
        refine Finset.card_le_card_of_injOn shift (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
        · simp only [E, O, last, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx ⊢
          have hne : x.1 ≠ n - 1 := fun h ↦ hx.1 (Fin.ext h)
          have hxlt : x.1 + 1 < n := by omega
          dsimp only [shift]; rw [Nat.mod_eq_of_lt hxlt]; omega
        · have hx' : x ∈ E.erase last := hx
          have hy' : y ∈ E.erase last := hy
          simp only [E, last, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx' hy'
          have hnex : x.1 ≠ n - 1 := fun h ↦ hx'.1 (Fin.ext h)
          have hney : y.1 ≠ n - 1 := fun h ↦ hy'.1 (Fin.ext h)
          have hxlt : x.1 + 1 < n := by omega
          have hylt : y.1 + 1 < n := by omega
          have hxv := congrArg Fin.val hxy
          dsimp only [shift] at hxv
          rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hxv
          ext; omega
      have hce := Finset.card_erase_add_one hlast; omega
  have hO_pos : 1 ≤ O.card := Finset.card_pos.mpr ⟨⟨1, by omega⟩, by simp [O]⟩
  have hE_3 : n ≤ 3 * E.card := by omega
  have hO_3 : n ≤ 3 * O.card := by omega
  have ha1_sum : ∑ i : Fin n, (a₁ i) ^ 2 = (E.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [a₁]; split_ifs <;> norm_num
  have ha0_sum : ∑ i : Fin n, (a₀ i) ^ 2 = (O.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [a₀]; split_ifs <;> norm_num
  have hc0 : (n : ℝ) / 12 ≤ c₀ := by
    have hnE : (n : ℝ) ≤ 3 * (E.card : ℝ) := by exact_mod_cast hE_3
    dsimp only [c₀]; rw [ha1_sum]; linarith
  have hc1 : (n : ℝ) / 12 ≤ c₁ := by
    have hnO : (n : ℝ) ≤ 3 * (O.card : ℝ) := by exact_mod_cast hO_3
    dsimp only [c₁]; rw [ha0_sum]; linarith
  exact ⟨hM, hc0, hc1⟩

private lemma abs_sum_even_odd_alt_le_one (m : ℕ) :
    |∑ i : Fin m, (if i.1 % 2 = 0 then (1 : ℝ) else 0) * (if i.1 % 4 < 2 then 1 else -1)| ≤ 1 ∧
      |∑ i : Fin m, (if i.1 % 2 =
        0 then (0 : ℝ) else 1) * (if i.1 % 4 < 2 then 1 else -1)| ≤ 1 := by
  let f₁ : ℕ → ℝ := fun k ↦ (if k % 2 = 0 then 1 else 0) * (if k % 4 < 2 then 1 else -1)
  let f₀ : ℕ → ℝ := fun k ↦ (if k % 2 = 0 then 0 else 1) * (if k % 4 < 2 then 1 else -1)
  have hp1 : ∀ q : ℕ, f₁ (2 * q) + f₁ (2 * q + 1) = if q % 2 = 0 then 1 else -1 := fun q ↦ by
    have h0 : (2 * q) % 2 = 0 := by omega
    have h1 : ¬((2 * q + 1) % 2 = 0) := by omega
    have hlt : ((2 * q) % 4 < 2) ↔ q % 2 = 0 := by omega
    dsimp only [f₁]; simp only [h0, ↓reduceIte, h1, hlt]; split_ifs <;> norm_num
  have hp0 : ∀ q : ℕ, f₀ (2 * q) + f₀ (2 * q + 1) = if q % 2 = 0 then 1 else -1 := fun q ↦ by
    have h0 : (2 * q) % 2 = 0 := by omega
    have h1 : ¬((2 * q + 1) % 2 = 0) := by omega
    have hlt : ((2 * q + 1) % 4 < 2) ↔ q % 2 = 0 := by omega
    dsimp only [f₀]; simp only [h0, ↓reduceIte, h1, hlt]; split_ifs <;> norm_num
  have h2q : ∀ (f : ℕ → ℝ),
      (∀ q : ℕ, f (2 * q) + f (2 * q + 1) = if q % 2 = 0 then 1 else -1) →
      ∀ q : ℕ, ∑ i : Fin (2 * q), f i.1 = if q % 2 = 0 then 0 else 1 := by
    intro f hf q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, add_assoc]
      rw [ih, hf q]; rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;> simp [hq, Nat.add_mod]
  have hgen : ∀ (f : ℕ → ℝ),
      (∀ q : ℕ, f (2 * q) + f (2 * q + 1) = if q % 2 = 0 then 1 else -1) →
      (∀ q : ℕ, if q % 2 = 0 then (0 ≤ f (2 * q) ∧ f (2 * q) ≤ 1)
        else (-1 ≤ f (2 * q) ∧ f (2 * q) ≤ 0)) →
      ∀ k : ℕ, |∑ i : Fin k, f i.1| ≤ 1 := by
    intro f hf hlast k
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rw [h2q f hf q]; split_ifs <;> norm_num
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, h2q f hf q]
      have hq_spec := hlast q
      by_cases hq : q % 2 = 0
      · simp only [hq, ↓reduceIte] at hq_spec ⊢; rw [abs_le]; constructor <;> linarith
      · simp only [hq, ↓reduceIte] at hq_spec ⊢; rw [abs_le]; constructor <;> linarith
  refine ⟨hgen f₁ hp1 (fun q ↦ ?_) m, hgen f₀ hp0 (fun q ↦ ?_) m⟩
  · have h0 : (2 * q) % 2 = 0 := by omega
    have hlt : ((2 * q) % 4 < 2) ↔ q % 2 = 0 := by omega
    dsimp only [f₁]; simp only [h0, ↓reduceIte, hlt]; split_ifs <;> norm_num
  · have h0 : (2 * q) % 2 = 0 := by omega
    dsimp only [f₀]; simp only [h0, ↓reduceIte]; split_ifs <;> norm_num

/-- Joint non-vacuity witness for Theorem EC.1: simultaneously inhabits all hypotheses of
`tendsto_sutvaPlugInCV_consistency`, `tendsto_sutvaPlugInCV_variance_sub`, and
`tendstoInDistribution_sutvaPlugInCV_studentized` (`IsSUTVADesign`, `IsSUTVARegularBases`,
bounded potential outcomes `|Y₁ n i| ≤ y_bar` and `|Y₀ n i| ≤ y_bar`, `7 * α + 6 * β < 1`,
`∀ n i, Measurable (W n i)`, and `∀ᶠ n in atTop, c_lo ≤ n * Var(sutvaCV γ*)` with `0 < c_lo`).
-/
theorem exists_sutvaPlugInCV_asymptotics_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (W : (n : ℕ) → Fin n → Ω n → Bool) (N : (n : ℕ) → Fin n → Finset (Fin n))
      (Y₁ Y₀ a₁ a₀ : (n : ℕ) → Fin n → ℝ)
      (π_lo d_bar α β a_bar lam_Sigma y_bar c_lo : ℝ),
      3 * α + 4 * β < 1 ∧ 4 * α + 4 * β < 1 ∧ 7 * α + 6 * β < 1 ∧
      (∀ n i, Measurable (W n i)) ∧
      (∀ᶠ n : ℕ in atTop, IsSUTVADesign (P n) (W n) (N n) π_lo d_bar α β) ∧
      (∀ᶠ n : ℕ in atTop, IsSUTVARegularBases (P n) (W n) (a₁ n) (a₀ n) a_bar lam_Sigma) ∧
      (∀ᶠ n : ℕ in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar) ∧
      (∀ᶠ n : ℕ in atTop, ∀ i : Fin n, |Y₀ n i| ≤ y_bar) ∧
      0 < c_lo ∧
      (∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) * variance
        (sutvaCV (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n)
          (sutvaOptGamma (P n) (W n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n))) (P n)) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : (n : ℕ) → Measure (Fin n → Bool) :=
    fun n ↦ bernoulliDesignMeasure (fun _ : Fin n ↦ pHalf)
  let W : (n : ℕ) → Fin n → (Fin n → Bool) → Bool := fun _ ↦ bernoulliCoord
  let N : (n : ℕ) → Fin n → Finset (Fin n) := fun _ i ↦ {i}
  let a₁ : (n : ℕ) → Fin n → ℝ := fun _ i ↦ if i.1 % 2 = 0 then 1 else 0
  let a₀ : (n : ℕ) → Fin n → ℝ := fun _ i ↦ if i.1 % 2 = 0 then 0 else 1
  let Y₁ : (n : ℕ) → Fin n → ℝ := fun _ i ↦ if i.1 % 4 < 2 then 1 else -1
  let Y₀ : (n : ℕ) → Fin n → ℝ := fun _ _ ↦ 0
  have hcov_n (n : ℕ) :
      sutvaCovMatrix (P n) (W n) = Matrix.diagonal (fun _ : Fin n ↦ (1 / 4 : ℝ)) := by
    dsimp only [P, W]; rw [sutvaCovMatrix_bernoulliDesignMeasure]
    ext i j; by_cases hij : i = j <;> simp [hij, pHalf]; norm_num
  have hpi_n (n : ℕ) (i : Fin n) : sutvaPi (P n) (W n) i = 1 / 2 := by
    dsimp only [P, W]; rw [sutvaPi_bernoulliDesignMeasure]
  have hreg_ev : ∀ᶠ n : ℕ in atTop,
      IsSUTVARegularBases (P n) (W n) (a₁ n) (a₀ n) 1 (1 / 12) := by
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    refine ⟨by norm_num, fun i ↦ by dsimp [a₁]; split_ifs <;> norm_num,
      fun i ↦ by dsimp [a₀]; split_ifs <;> norm_num, ?_⟩
    rcases diag_gram_and_bounds n hn with ⟨hM_diag, hc0_ge, hc1_ge⟩
    let M := (sutvaBasisMatrix (a₁ n) (a₀ n))ᵀ * sutvaCovMatrix (P n) (W n) *
      sutvaBasisMatrix (a₁ n) (a₀ n)
    have hM_symm : M.IsSymm := isSymm_gram_sutvaBasisMatrix (P n) (W n) (a₁ n) (a₀ n)
    have hM_ge : ∀ v : Fin 2 → ℝ,
        ((1 / 12 : ℝ) * (n : ℝ)) * dotProduct v v ≤ dotProduct v (M.mulVec v) := fun v ↦ by
      rw [show M = Matrix.diagonal ![_, _] from hM_diag, dotProduct, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv := hM_ge (sortedEigenvector M 1)
    rw [mulVec_sortedEigenvector hM_symm 1, dotProduct_smul, smul_eq_mul,
      dotProduct_sortedEigenvector_self hM_symm 1, mul_one, mul_one] at hv
    exact hv
  refine ⟨fun n ↦ Fin n → Bool, fun _ ↦ inferInstance, P, fun _ ↦ inferInstance,
    W, N, Y₁, Y₀, a₁, a₀, 1 / 2, 1, 0, 0, 1, 1 / 12, 1, 1 / 4,
    by norm_num, by norm_num, by norm_num, fun _ i ↦ measurable_bernoulliCoord i,
    Eventually.of_forall fun n ↦ isSUTVADesign_bernoulliDesignMeasure (fun _ : Fin n ↦ pHalf)
      (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num [pHalf]) le_rfl zero_lt_one le_rfl
      zero_lt_one,
    hreg_ev,
    Eventually.of_forall fun _ i ↦ by dsimp only [Y₁]; split_ifs <;> norm_num,
    Eventually.of_forall fun _ _ ↦ by dsimp only [Y₀]; norm_num,
    by norm_num, (eventually_ge_atTop 4).mono fun n hn4 ↦ ?_⟩
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW : ∀ i : Fin n, Measurable (W n i) := fun i ↦ measurable_bernoulliCoord i
  have hpi : ∀ i : Fin n, 0 < sutvaPi (P n) (W n) i ∧ sutvaPi (P n) (W n) i < 1 :=
    fun i ↦ by rw [hpi_n n i]; norm_num
  rw [variance_sutvaCV_sutvaOptGamma_eq hn hW hpi (Y₁ n) (Y₀ n) (a₁ n) (a₀ n)]
  let A := sutvaBasisMatrix (a₁ n) (a₀ n)
  let S := sutvaCovMatrix (P n) (W n)
  let G := sutvaBaselineG (P n) (W n) (Y₁ n) (Y₀ n)
  have hG_eq : ∀ i : Fin n, G i = 2 * Y₁ n i := fun i ↦ by
    dsimp only [G]; rw [sutvaBaselineG_apply hpi, hpi_n n i]; simp [Y₀]; ring
  have hGSG : dotProduct G (S.mulVec G) = (n : ℝ) := by
    dsimp only [S]; rw [hcov_n n, dotProduct]
    have hterm : ∀ i : Fin n, G i * ((Matrix.diagonal fun _ : Fin n ↦ (1 / 4 : ℝ)).mulVec G) i =
        1 := fun i ↦ by
      rw [Matrix.mulVec_diagonal, hG_eq i]; dsimp only [Y₁]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rcases diag_gram_and_bounds n (by omega) with ⟨hM_diag, hc0_ge, hc1_ge⟩
  let c₀ : ℝ := (1 / 4 : ℝ) * ∑ i : Fin n, (a₁ n i) ^ 2
  let c₁ : ℝ := (1 / 4 : ℝ) * ∑ i : Fin n, (a₀ n i) ^ 2
  have hc0_pos : 0 < c₀ := lt_of_lt_of_le (by positivity) hc0_ge
  have hc1_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc1_ge
  have hpinv : psdPinv (Aᵀ * S * A) = Matrix.diagonal ![c₀⁻¹, c₁⁻¹] := by
    rw [show Aᵀ * S * A = Matrix.diagonal ![c₀, c₁] from hM_diag, psdPinv_def,
      Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have h1 : Matrix.diagonal ![c₀, c₁] * Matrix.diagonal ![c₀⁻¹, c₁⁻¹] = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext r s
      fin_cases r <;> fin_cases s <;> simp [hc0_pos.ne', hc1_pos.ne']
    have h2 : Matrix.diagonal ![c₀⁻¹, c₁⁻¹] * Matrix.diagonal ![c₀, c₁] = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext r s
      fin_cases r <;> fin_cases s <;> simp [hc0_pos.ne', hc1_pos.ne']
    exact ⟨by rw [h1, Matrix.one_mul], by rw [h2, Matrix.one_mul],
      h1 ▸ Matrix.isHermitian_one, h2 ▸ Matrix.isHermitian_one⟩
  let u := (Aᵀ * S).mulVec G
  have hu_eq : dotProduct G ((S * A * psdPinv (Aᵀ * S * A) * Aᵀ * S).mulVec G) =
      u 0 ^ 2 / c₀ + u 1 ^ 2 / c₁ := by
    have hquad : dotProduct G ((S * A * psdPinv (Aᵀ * S * A) * Aᵀ * S).mulVec G) =
        dotProduct u ((psdPinv (Aᵀ * S * A)).mulVec u) := by
      dsimp only [u]
      have hS_symm : Sᵀ = S := (isSymm_sutvaCovMatrix (P n) (W n)).eq
      have hSA : S * A = (Aᵀ * S)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm]
      calc dotProduct G ((S * A * psdPinv (Aᵀ * S * A) * Aᵀ * S).mulVec G)
          = dotProduct G ((S * A).mulVec ((psdPinv (Aᵀ * S * A)).mulVec ((Aᵀ * S).mulVec G))) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct G ((Aᵀ * S)ᵀ.mulVec ((psdPinv (Aᵀ * S * A)).mulVec ((Aᵀ * S).mulVec G)))
          := by
              rw [hSA]
        _ = dotProduct ((Aᵀ * S).mulVec G)
              ((psdPinv (Aᵀ * S * A)).mulVec ((Aᵀ * S).mulVec G)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad, hpinv, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hu0_abs : |u 0| ≤ 1 / 2 := by
    have hu0_sum : u 0 = (1 / 2 : ℝ) * ∑ i : Fin n, a₁ n i * Y₁ n i := by
      dsimp only [u, S]; rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hcov_n, Matrix.diagonal_apply,
        ↓reduceIte, A, sutvaBasisMatrix_apply]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : ∑ j : Fin n, a₁ n j * (if j = i then (1 / 4 : ℝ) else 0) = a₁ n i * (1 / 4) := by
        simp [Finset.sum_ite_eq', Finset.mem_univ]
      rw [hs, hG_eq i]; ring
    rw [hu0_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [(abs_sum_even_odd_alt_le_one n).1]
  have hu1_abs : |u 1| ≤ 1 / 2 := by
    have hu1_sum : u 1 = -(1 / 2 : ℝ) * ∑ i : Fin n, a₀ n i * Y₁ n i := by
      dsimp only [u, S]; rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hcov_n, Matrix.diagonal_apply,
        ↓reduceIte, A, sutvaBasisMatrix_apply, fin2_one_ne_zero]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : ∑ j : Fin n, -a₀ n j * (if j = i then (1 / 4 : ℝ) else 0) =
          -a₀ n i * (1 / 4) := by
        simp [Finset.sum_ite_eq', Finset.mem_univ]
      rw [hs, hG_eq i]; ring
    rw [hu1_sum, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [(abs_sum_even_odd_alt_le_one n).2]
  have hu0_sq : u 0 ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.mp hu0_abs]
  have hu1_sq : u 1 ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.mp hu1_abs]
  have hterm0 : u 0 ^ 2 / c₀ ≤ 3 / (n : ℝ) := by
    refine (div_le_div_of_nonneg_right hu0_sq hc0_pos.le).trans ?_
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hc0_ge).trans_eq ?_
    field_simp [hn_pos.ne']; ring
  have hterm1 : u 1 ^ 2 / c₁ ≤ 3 / (n : ℝ) := by
    refine (div_le_div_of_nonneg_right hu1_sq hc1_pos.le).trans ?_
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hc1_ge).trans_eq ?_
    field_simp [hn_pos.ne']; ring
  rw [hGSG, hu_eq]
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hsub_ge : 1 - 6 / (n : ℝ) ^ 2 ≤ (n : ℝ) * ((1 / (n : ℝ) ^ 2) *
      ((n : ℝ) - (u 0 ^ 2 / c₀ + u 1 ^ 2 / c₁))) := by
    have h1 : (n : ℝ) * ((1 / (n : ℝ) ^ 2) * ((n : ℝ) - (u 0 ^ 2 / c₀ + u 1 ^ 2 / c₁))) =
        1 - (u 0 ^ 2 / c₀ + u 1 ^ 2 / c₁) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    have h2 : (u 0 ^ 2 / c₀ + u 1 ^ 2 / c₁) / (n : ℝ) ≤ 6 / (n : ℝ) ^ 2 := by
      calc (u 0 ^ 2 / c₀ + u 1 ^ 2 / c₁) / (n : ℝ)
          ≤ (3 / (n : ℝ) + 3 / (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (add_le_add hterm0 hterm1) hn_pos.le
        _ = 6 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
    linarith
  have hdiv4 : 6 / (n : ℝ) ^ 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  linarith

end AsymptoticTheorems

end Papers.arxiv_2608_15333
