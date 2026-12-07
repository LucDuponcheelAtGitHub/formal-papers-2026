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

public import Papers.arxiv_2608_15333.CausalSUTVADesign
public import Papers.arxiv_2608_15333.NetworkInterferenceOptimality

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.IdentDistrib

/-!
# Optimal Control Variates and Orthonormal Bases for Causal Inference under SUTVA

Formalizes infeasible known-outcome zero-variance bases, superpopulation optimal control variates
under i.i.d. potential-outcome pairs (Theorem EC.2), exact nesting of SUTVA optimal control
variates inside the network-interference framework (Example EC.2), and column-space regularity of
scaled orthonormal eigenvector bases (Lemma EC.9 and Proposition EC.1) from Sections EC.1.4 of
Jinglong Zhao, *"Optimal Control Variates for Survey Sampling and Causal Inference"*
(`arXiv:2608.15333v2`), under standard Lean axioms.

## Formalization notes

- Proposition EC.1 (`main.tex:2010`) requires $\lambda_2(M) > 0$ (invoked via
  Lemma EC.9 at `main.tex:4828–4843`) or $\Sigma \succ 0$: under paired randomization
  on `Fin 2`, $\lambda_2(M) = 0$ and $a(0)^\top \Sigma a(0) = 0 \ne 2$
  (`exists_sutvaOrthonormalBasis_quad_ne_natCast_of_eigenvalue_zero`); see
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

private lemma isSymm_inv_of_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    (A⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.inv_def, Matrix.transpose_smul, Matrix.adjugate_transpose, hA.eq,
    ← Matrix.inv_def]

/-! ### 1. Infeasible Known-Outcome Zero-Variance Remark (Section EC.1.4, lines 1903–1910) -/

section KnownOutcomes
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

/-- Infeasible known-outcome treatment basis $a(1) = \Pi(1)^{-1} Y(1)$. -/
noncomputable def sutvaKnownBasis₁ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ : Fin n → ℝ) : Fin n → ℝ := (sutvaPi₁ P W)⁻¹.mulVec Y₁
theorem sutvaKnownBasis₁_def (P : Measure Ω) (W : Fin n → Ω → Bool) (Y₁ : Fin n → ℝ) :
    sutvaKnownBasis₁ P W Y₁ = (sutvaPi₁ P W)⁻¹.mulVec Y₁ := by rfl
@[simp, grind =] theorem sutvaKnownBasis₁_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ : Fin n → ℝ) (i : Fin n) :
    sutvaKnownBasis₁ P W Y₁ i = ((sutvaPi₁ P W)⁻¹.mulVec Y₁) i := by rfl

/-- Infeasible known-outcome control basis $a(0) = -\Pi(0)^{-1} Y(0)$. -/
noncomputable def sutvaKnownBasis₀ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₀ : Fin n → ℝ) : Fin n → ℝ := -(sutvaPi₀ P W)⁻¹.mulVec Y₀
theorem sutvaKnownBasis₀_def (P : Measure Ω) (W : Fin n → Ω → Bool) (Y₀ : Fin n → ℝ) :
    sutvaKnownBasis₀ P W Y₀ = -(sutvaPi₀ P W)⁻¹.mulVec Y₀ := by rfl
@[simp, grind =] theorem sutvaKnownBasis₀_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₀ : Fin n → ℝ) (i : Fin n) :
    sutvaKnownBasis₀ P W Y₀ i = -((sutvaPi₀ P W)⁻¹.mulVec Y₀) i := by rfl

/-- When `(Y₁, Y₀)` are known, `sutvaBaselineG P W Y₁ Y₀` equals `A *ᵥ ![1, 1]`. -/
theorem sutvaBasisMatrix_knownOutcome_mulVec_ones (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Y₁ Y₀ : Fin n → ℝ) :
    (sutvaBasisMatrix (sutvaKnownBasis₁ P W Y₁) (sutvaKnownBasis₀ P W Y₀)).mulVec ![1, 1] =
      sutvaBaselineG P W Y₁ Y₀ := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sutvaBaselineG_def, Pi.add_apply]; simp

/-- Zero design variance of `(sutvaKnownBasis₁, sutvaKnownBasis₀)` at `![1, 1]` and `sutvaOptGamma`.
-/
theorem variance_sutvaCV_knownOutcome_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ : Fin n → ℝ) :
    variance (sutvaCV P W Y₁ Y₀ (sutvaKnownBasis₁ P W Y₁) (sutvaKnownBasis₀ P W Y₀) ![1, 1]) P =
        0 ∧
      variance (sutvaCV P W Y₁ Y₀ (sutvaKnownBasis₁ P W Y₁) (sutvaKnownBasis₀ P W Y₀)
        (sutvaOptGamma P W Y₁ Y₀ (sutvaKnownBasis₁ P W Y₁) (sutvaKnownBasis₀ P W Y₀))) P = 0 := by
  let a₁ := sutvaKnownBasis₁ P W Y₁; let a₀ := sutvaKnownBasis₀ P W Y₀
  have hconst : sutvaCV P W Y₁ Y₀ a₁ a₀ ![1, 1] = fun _ ↦ sutvaATE Y₁ Y₀ := by
    ext ω; have hsub := sutvaCV_sub_sutvaATE hpi Y₁ Y₀ a₁ a₀ ![1, 1] ω
    have hz : ∀ i : Fin n,
        sutvaBaselineG P W Y₁ Y₀ i - ∑ r : Fin 2, (![1, 1] r) * sutvaBasisMatrix a₁ a₀ i r = 0 :=
      fun i ↦ by
        have hi := congrFun (sutvaBasisMatrix_knownOutcome_mulVec_ones P W Y₁ Y₀) i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi; rw [Fin.sum_univ_two]
        dsimp only [a₁, a₀] at hi ⊢; linarith
    simp only [hz, zero_mul, Finset.sum_const_zero, mul_zero] at hsub; linarith
  have hv1 : variance (sutvaCV P W Y₁ Y₀ a₁ a₀ ![1, 1]) P = 0 := by
    rw [hconst, variance_const_zero]
  exact ⟨hv1, le_antisymm
    ((variance_sutvaCV_sutvaOptGamma_le hn hW hpi Y₁ Y₀ a₁ a₀ ![1, 1]).trans_eq hv1)
    (variance_nonneg _ P)⟩

/-- Global variance optimality of `(sutvaKnownBasis₁, sutvaKnownBasis₀)` over all `(b₁, b₀)`. -/
theorem variance_sutvaCV_knownOutcome_le {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ b₁ b₀ : Fin n → ℝ) :
    variance (sutvaCV P W Y₁ Y₀ (sutvaKnownBasis₁ P W Y₁) (sutvaKnownBasis₀ P W Y₀)
      (sutvaOptGamma P W Y₁ Y₀ (sutvaKnownBasis₁ P W Y₁) (sutvaKnownBasis₀ P W Y₀))) P ≤
      variance (sutvaCV P W Y₁ Y₀ b₁ b₀ (sutvaOptGamma P W Y₁ Y₀ b₁ b₀)) P := by
  rw [(variance_sutvaCV_knownOutcome_eq_zero hn hW hpi Y₁ Y₀).2]; exact variance_nonneg _ P

end KnownOutcomes

/-! ### 2. Superpopulation Optimal Control Variates (Assumption EC.3, Theorem EC.2) -/

section OptimalControlVariates

/-- Superpopulation second-moment block $\mu_1 \mu_0 \mathbf{1}_n \mathbf{1}_n^\top + c_{10} I_n$.
-/
def sutvaCrossMoment {n : ℕ} (μ₁ μ₀ c₁₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i = j then c₁₀ else 0) + μ₁ * μ₀
theorem sutvaCrossMoment_def {n : ℕ} (μ₁ μ₀ c₁₀ : ℝ) :
    sutvaCrossMoment (n := n) μ₁ μ₀ c₁₀ =
      Matrix.of fun i j ↦ (if i = j then c₁₀ else 0) + μ₁ * μ₀ := by rfl
@[simp, grind =] theorem sutvaCrossMoment_apply {n : ℕ} (μ₁ μ₀ c₁₀ : ℝ) (i j : Fin n) :
    sutvaCrossMoment μ₁ μ₀ c₁₀ i j = (if i = j then c₁₀ else 0) + μ₁ * μ₀ := by rfl
theorem isSymm_sutvaCrossMoment {n : ℕ} (μ₁ μ₀ c₁₀ : ℝ) :
    (sutvaCrossMoment (n := n) μ₁ μ₀ c₁₀).IsSymm := by ext i j; simp [eq_comm]

section SuperpopulationDefs
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

/-- Superpopulation second-moment matrix $\mathbb{E}[G G^\top]$ under i.i.d. outcome pairs. -/
noncomputable def sutvaBaselineSecondMoment (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (sutvaPi₁ P W)⁻¹ * sutvaCrossMoment μ₁ μ₁ σ₁_sq * (sutvaPi₁ P W)⁻¹ +
    (sutvaPi₁ P W)⁻¹ * sutvaCrossMoment μ₁ μ₀ σ₁₀ * (sutvaPi₀ P W)⁻¹ +
    (sutvaPi₀ P W)⁻¹ * sutvaCrossMoment μ₁ μ₀ σ₁₀ * (sutvaPi₁ P W)⁻¹ +
    (sutvaPi₀ P W)⁻¹ * sutvaCrossMoment μ₀ μ₀ σ₀_sq * (sutvaPi₀ P W)⁻¹
theorem sutvaBaselineSecondMoment_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ =
      (sutvaPi₁ P W)⁻¹ * sutvaCrossMoment μ₁ μ₁ σ₁_sq * (sutvaPi₁ P W)⁻¹ +
        (sutvaPi₁ P W)⁻¹ * sutvaCrossMoment μ₁ μ₀ σ₁₀ * (sutvaPi₀ P W)⁻¹ +
        (sutvaPi₀ P W)⁻¹ * sutvaCrossMoment μ₁ μ₀ σ₁₀ * (sutvaPi₁ P W)⁻¹ +
        (sutvaPi₀ P W)⁻¹ * sutvaCrossMoment μ₀ μ₀ σ₀_sq * (sutvaPi₀ P W)⁻¹ := by rfl

private noncomputable def sutvaPiInvStack (P : Measure Ω) (W : Fin n → Ω → Bool) :
    Matrix (Fin (2 * n)) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    if hk : k.1 < n then (sutvaPi₁ P W)⁻¹ ⟨k.1, hk⟩ j
    else -((sutvaPi₀ P W)⁻¹ ⟨k.1 - n, by omega⟩ j)

private lemma sutvaPiInvStack_first (P : Measure Ω) (W : Fin n → Ω → Bool) (i j : Fin n) :
    sutvaPiInvStack P W (netFirstIdx i) j = (sutvaPi₁ P W)⁻¹ i j := by simp [sutvaPiInvStack]

private lemma sutvaPiInvStack_second (P : Measure Ω) (W : Fin n → Ω → Bool) (i j : Fin n) :
    sutvaPiInvStack P W (netSecondIdx i) j = -((sutvaPi₀ P W)⁻¹ i j) := by
  rw [sutvaPiInvStack, Matrix.of_apply, dite_eq_right (not_netSecondIdx_lt i)]
  exact congrArg (fun m ↦ -((sutvaPi₀ P W)⁻¹ m j)) (Fin.ext (by simp))

private lemma sutvaBaselineSecondMoment_eq_stack (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ =
      (sutvaPiInvStack P W)ᵀ * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ *
        sutvaPiInvStack P W := by
  have hs1 : ((sutvaPi₁ P W)⁻¹).IsSymm :=
    isSymm_inv_of_isSymm (by rw [sutvaPi₁_def]; exact Matrix.isSymm_diagonal _)
  have hs0 : ((sutvaPi₀ P W)⁻¹).IsSymm :=
    isSymm_inv_of_isSymm (by rw [sutvaPi₀_def]; exact Matrix.isSymm_diagonal _)
  have hs1_ij : ∀ x y : Fin n, (sutvaPi₁ P W)⁻¹ x y = (sutvaPi₁ P W)⁻¹ y x :=
    fun x y ↦ (congrArg (fun M ↦ M x y) hs1.eq).symm
  have hs0_ij : ∀ x y : Fin n, (sutvaPi₀ P W)⁻¹ x y = (sutvaPi₀ P W)⁻¹ y x :=
    fun x y ↦ (congrArg (fun M ↦ M x y) hs0.eq).symm
  ext i j; rw [sutvaBaselineSecondMoment_def]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_fin_two_mul,
    sutvaPiInvStack_first, sutvaPiInvStack_second, netOutcomeSecondMoment_first_first,
    netOutcomeSecondMoment_first_second, netOutcomeSecondMoment_second_first,
    netOutcomeSecondMoment_second_second, sutvaCrossMoment_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hs1_ij i b, hs0_ij i b]
  by_cases hab : b = a <;> simp only [hab, ↓reduceIte] <;> ring

theorem isSymm_sutvaBaselineSecondMoment (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    (sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).IsSymm := by
  rw [sutvaBaselineSecondMoment_eq_stack, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).eq, Matrix.mul_assoc]

theorem posSemidef_sutvaBaselineSecondMoment (P : Measure Ω) (W : Fin n → Ω → Bool)
    {μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ} (h₁ : 0 ≤ σ₁_sq) (h₀ : 0 ≤ σ₀_sq)
    (h₁₀ : σ₁₀ ^ 2 ≤ σ₁_sq * σ₀_sq) :
    (sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).PosSemidef := by
  rw [sutvaBaselineSecondMoment_eq_stack]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_netOutcomeSecondMoment (n := n) (μ₁ := μ₁) (μ₀ := μ₀) h₁ h₀
      h₁₀).conjTranspose_mul_mul_same (sutvaPiInvStack P W)

/-- Whitened `n × n` target matrix $M$ governing superpopulation expected variance reduction. -/
noncomputable def sutvaM (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  psdSqrt (sutvaCovMatrix P W) * (sutvaPi₁ P W)⁻¹ *
      sutvaCrossMoment μ₁ μ₁ σ₁_sq * (sutvaPi₁ P W)⁻¹ * psdSqrt (sutvaCovMatrix P W) +
    psdSqrt (sutvaCovMatrix P W) * (sutvaPi₁ P W)⁻¹ *
      sutvaCrossMoment μ₁ μ₀ σ₁₀ * (sutvaPi₀ P W)⁻¹ * psdSqrt (sutvaCovMatrix P W) +
    psdSqrt (sutvaCovMatrix P W) * (sutvaPi₀ P W)⁻¹ *
      sutvaCrossMoment μ₁ μ₀ σ₁₀ * (sutvaPi₁ P W)⁻¹ * psdSqrt (sutvaCovMatrix P W) +
    psdSqrt (sutvaCovMatrix P W) * (sutvaPi₀ P W)⁻¹ *
      sutvaCrossMoment μ₀ μ₀ σ₀_sq * (sutvaPi₀ P W)⁻¹ * psdSqrt (sutvaCovMatrix P W)
theorem sutvaM_def (P : Measure Ω) (W : Fin n → Ω → Bool) (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ =
      psdSqrt (sutvaCovMatrix P W) * (sutvaPi₁ P W)⁻¹ *
          sutvaCrossMoment μ₁ μ₁ σ₁_sq * (sutvaPi₁ P W)⁻¹ * psdSqrt (sutvaCovMatrix P W) +
        psdSqrt (sutvaCovMatrix P W) * (sutvaPi₁ P W)⁻¹ *
          sutvaCrossMoment μ₁ μ₀ σ₁₀ * (sutvaPi₀ P W)⁻¹ * psdSqrt (sutvaCovMatrix P W) +
        psdSqrt (sutvaCovMatrix P W) * (sutvaPi₀ P W)⁻¹ *
          sutvaCrossMoment μ₁ μ₀ σ₁₀ * (sutvaPi₁ P W)⁻¹ * psdSqrt (sutvaCovMatrix P W) +
        psdSqrt (sutvaCovMatrix P W) * (sutvaPi₀ P W)⁻¹ *
          sutvaCrossMoment μ₀ μ₀ σ₀_sq * (sutvaPi₀ P W)⁻¹ * psdSqrt (sutvaCovMatrix P W) := by rfl

/-- Compact sandwich representation $M = \Sigma^{1/2} \mathbb{E}[G G^\top] \Sigma^{1/2}$. -/
theorem sutvaM_eq_sandwich (P : Measure Ω) (W : Fin n → Ω → Bool) (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ =
      psdSqrt (sutvaCovMatrix P W) * sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ *
        psdSqrt (sutvaCovMatrix P W) := by
  rw [sutvaM_def, sutvaBaselineSecondMoment_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem isSymm_sutvaM (P : Measure Ω) (W : Fin n → Ω → Bool) (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).IsSymm := by
  rw [sutvaM_eq_sandwich]; exact isSymm_psdSqrt_mul_mul_psdSqrt (sutvaCovMatrix P W)
    (isSymm_sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀)

theorem posSemidef_sutvaM (P : Measure Ω) (W : Fin n → Ω → Bool) {μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ}
    (h₁ : 0 ≤ σ₁_sq) (h₀ : 0 ≤ σ₀_sq) (h₁₀ : σ₁₀ ^ 2 ≤ σ₁_sq * σ₀_sq) :
    (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).PosSemidef := by
  rw [sutvaM_eq_sandwich]; exact posSemidef_psdSqrt_mul_mul_psdSqrt (sutvaCovMatrix P W)
    (posSemidef_sutvaBaselineSecondMoment P W h₁ h₀ h₁₀)

/-- Zero-covariance surrogate target matrix obtained by setting $\sigma(1, 0) = 0$ in `sutvaM`. -/
noncomputable def sutvaSurrogateM (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq : ℝ) : Matrix (Fin n) (Fin n) ℝ := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq 0
theorem sutvaSurrogateM_def (P : Measure Ω) (W : Fin n → Ω → Bool) (μ₁ μ₀ σ₁_sq σ₀_sq : ℝ) :
    sutvaSurrogateM P W μ₁ μ₀ σ₁_sq σ₀_sq = sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq 0 := by rfl
theorem isSymm_sutvaSurrogateM (P : Measure Ω) (W : Fin n → Ω → Bool) (μ₁ μ₀ σ₁_sq σ₀_sq : ℝ) :
    (sutvaSurrogateM P W μ₁ μ₀ σ₁_sq σ₀_sq).IsSymm := by
  exact isSymm_sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq 0
theorem posSemidef_sutvaSurrogateM (P : Measure Ω) (W : Fin n → Ω → Bool)
    {μ₁ μ₀ σ₁_sq σ₀_sq : ℝ} (h₁ : 0 ≤ σ₁_sq) (h₀ : 0 ≤ σ₀_sq) :
    (sutvaSurrogateM P W μ₁ μ₀ σ₁_sq σ₀_sq).PosSemidef := by
  exact posSemidef_sutvaM P W h₁ h₀ (by nlinarith)

/-- Optimal two-column basis matrix $A^* = \Sigma^{-1/2} [u_1(M), u_2(M)] C$ (`2 ≤ n`). -/
noncomputable def sutvaOptBasisMatrix (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n) (Fin 2) ℝ :=
  psdInvSqrt (sutvaCovMatrix P W) *
    (Matrix.of fun i r ↦ sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨r.1, by omega⟩ i) * C
theorem sutvaOptBasisMatrix_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C =
      psdInvSqrt (sutvaCovMatrix P W) * (Matrix.of fun i r ↦
        sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨r.1, by omega⟩ i) * C := by rfl

/-- Treatment-arm optimal basis vector $a^*(1) = A^*_{\cdot, 0}$. -/
noncomputable def sutvaOptBasis₁ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) : Fin n → ℝ :=
  fun i ↦ sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C i 0
theorem sutvaOptBasis₁_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    sutvaOptBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C =
      fun i ↦ sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C i 0 := by rfl
@[simp, grind =] theorem sutvaOptBasis₁_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin n) :
    sutvaOptBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C i =
      sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C i 0 := by rfl

/-- Control-arm optimal basis vector $a^*(0) = -A^*_{\cdot, 1}$. -/
noncomputable def sutvaOptBasis₀ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) : Fin n → ℝ :=
  fun i ↦ -sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C i 1
theorem sutvaOptBasis₀_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    sutvaOptBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C =
      fun i ↦ -sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C i 1 := by rfl
@[simp, grind =] theorem sutvaOptBasis₀_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin n) :
    sutvaOptBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C i =
      -sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C i 1 := by rfl

theorem sutvaBasisMatrix_sutvaOptBasis_eq (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    sutvaBasisMatrix (sutvaOptBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C)
        (sutvaOptBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C) =
      sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn C := by
  ext i r; fin_cases r <;> simp

end SuperpopulationDefs

section SuperpopulationTheorems
variable {Ω ΩY : Type*} {n : ℕ} [MeasurableSpace Ω] [MeasurableSpace ΩY]

private lemma sutvaBaselineG_eq_stack_mulVec {P : Measure Ω} {W : Fin n → Ω → Bool}
    (Y₁ Y₀ : Fin n → ℝ) :
    sutvaBaselineG P W Y₁ Y₀ = (sutvaPiInvStack P W)ᵀ.mulVec (netYVec Y₁ Y₀) := by
  have hs1 : ((sutvaPi₁ P W)⁻¹).IsSymm :=
    isSymm_inv_of_isSymm (by rw [sutvaPi₁_def]; exact Matrix.isSymm_diagonal _)
  have hs0 : ((sutvaPi₀ P W)⁻¹).IsSymm :=
    isSymm_inv_of_isSymm (by rw [sutvaPi₀_def]; exact Matrix.isSymm_diagonal _)
  ext i; rw [sutvaBaselineG_def, Pi.add_apply]
  conv_rhs => rw [Matrix.mulVec, dotProduct, sum_fin_two_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sutvaPiInvStack_first,
    sutvaPiInvStack_second, netYVec_netFirstIdx, netYVec_netSecondIdx]
  have h1 : ∀ j : Fin n, (sutvaPi₁ P W)⁻¹ j i = (sutvaPi₁ P W)⁻¹ i j := fun j ↦
    congrArg (fun M ↦ M i j) hs1.eq
  have h0 : ∀ j : Fin n, (sutvaPi₀ P W)⁻¹ j i = (sutvaPi₀ P W)⁻¹ i j := fun j ↦
    congrArg (fun M ↦ M i j) hs0.eq
  simp_rw [h1, h0, neg_mul_neg]

private lemma memLp_sutvaBaselineG_of_iid {P : Measure Ω} {W : Fin n → Ω → Bool}
    {PY : Measure ΩY} {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY) (i : Fin n) :
    MemLp (fun ωY ↦ sutvaBaselineG P W (fun j ↦ (Y j ωY).1) (fun j ↦ (Y j ωY).2) i) 2 PY := by
  have hm1 : ∀ j, MemLp (fun ωY ↦ (Y j ωY).1) 2 PY :=
    fun j ↦ ((hident j).comp measurable_fst).memLp_iff.mpr hmem1
  have hm0 : ∀ j, MemLp (fun ωY ↦ (Y j ωY).2) 2 PY :=
    fun j ↦ ((hident j).comp measurable_snd).memLp_iff.mpr hmem2
  have heq : (fun ωY ↦ sutvaBaselineG P W (fun j ↦ (Y j ωY).1) (fun j ↦ (Y j ωY).2) i) =
      fun ωY ↦ (∑ j : Fin n, (sutvaPi₁ P W)⁻¹ i j * (Y j ωY).1) +
        ∑ j : Fin n, (sutvaPi₀ P W)⁻¹ i j * (Y j ωY).2 := by
    ext ωY; simp [sutvaBaselineG_def, Matrix.mulVec, dotProduct]
  rw [heq]; exact (memLp_finsetSum Finset.univ fun j _ ↦ (hm1 j).const_mul _).add
    (memLp_finsetSum Finset.univ fun j _ ↦ (hm0 j).const_mul _)

private lemma integrable_quadForm_sutvaBaselineG_of_iid {P : Measure Ω} {W : Fin n → Ω → Bool}
    {PY : Measure ΩY} {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ωY ↦
      let g := sutvaBaselineG P W (fun j ↦ (Y j ωY).1) (fun j ↦ (Y j ωY).2)
      dotProduct g (Q.mulVec g)) PY := by
  let gv : Fin n → ΩY → ℝ :=
    fun i ωY ↦ sutvaBaselineG P W (fun j ↦ (Y j ωY).1) (fun j ↦ (Y j ωY).2) i
  have heq : (fun ωY ↦
        let g := sutvaBaselineG P W (fun j ↦ (Y j ωY).1) (fun j ↦ (Y j ωY).2)
        dotProduct g (Q.mulVec g)) =
      fun ωY ↦ ∑ i : Fin n, ∑ j : Fin n, Q i j * (gv i ωY * gv j ωY) := by
    ext ωY; simp only [gv, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    ((memLp_sutvaBaselineG_of_iid hn hident hmem1 hmem2 i).integrable_mul
      (memLp_sutvaBaselineG_of_iid hn hident hmem1 hmem2 j)).const_mul (Q i j)

private lemma integral_quadForm_sutvaBaselineG_of_iid {P : Measure Ω} {W : Fin n → Ω → Bool}
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y PY)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ωY,
      let g := sutvaBaselineG P W (fun j ↦ (Y j ωY).1) (fun j ↦ (Y j ωY).2)
      dotProduct g (Q.mulVec g) ∂PY) =
      (Q * sutvaBaselineSecondMoment P W (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY)
        (∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY) (variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY)
        (variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY)
        (covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY)).trace := by
  let μ₁ := ∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY; let μ₀ := ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY
  let σ₁_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY
  let σ₀_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
  let σ₁₀ := covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
  let yv : Fin (2 * n) → ΩY → ℝ := fun k ωY ↦ netYVec (fun j ↦ (Y j ωY).1) (fun j ↦ (Y j ωY).2) k
  have hmemY : ∀ k, MemLp (yv k) 2 PY := fun k ↦ by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hm : MemLp (fun ωY ↦ (Y i ωY).1) 2 PY :=
        ((hident i).comp measurable_fst).memLp_iff.mpr hmem1
      simpa [yv] using hm
    · have hm : MemLp (fun ωY ↦ -(Y i ωY).2) 2 PY :=
        (((hident i).comp measurable_snd).memLp_iff.mpr hmem2).neg
      simpa [yv] using hm
  have hentry : ∀ k l, ∫ ωY, yv k ωY * yv l ωY ∂PY =
      netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ k l := fun k l ↦ by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_two_mul_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [yv, netYVec_netFirstIdx, netOutcomeSecondMoment_first_first]
      rw [(integral_mul_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 i j).1]; ring
    · simp only [yv, netYVec_netFirstIdx, netYVec_netSecondIdx, mul_neg, integral_neg,
        netOutcomeSecondMoment_first_second]
      rw [(integral_mul_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 i j).2.2]; ring
    · simp only [yv, netYVec_netSecondIdx, netYVec_netFirstIdx, neg_mul, integral_neg,
        netOutcomeSecondMoment_second_first]
      rw [show (fun ωY ↦ (Y i ωY).2 * (Y j ωY).1) = fun ωY ↦ (Y j ωY).1 * (Y i ωY).2 from
        funext fun _ ↦ mul_comm _ _,
        (integral_mul_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 j i).2.2]
      by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
    · simp only [yv, netYVec_netSecondIdx, neg_mul_neg, netOutcomeSecondMoment_second_second]
      rw [(integral_mul_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 i j).2.1]; ring
  let J := sutvaPiInvStack P W; let R := J * Q * Jᵀ
  have hquad : (fun ωY ↦
        let g := sutvaBaselineG P W (fun j ↦ (Y j ωY).1) (fun j ↦ (Y j ωY).2)
        dotProduct g (Q.mulVec g)) =
      fun ωY ↦ ∑ k, ∑ l, R k l * (yv k ωY * yv l ωY) := by
    ext ωY; dsimp only
    rw [sutvaBaselineG_eq_stack_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [yv, R, J, Matrix.mul_assoc, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ k l, Integrable (fun ωY ↦ R k l * (yv k ωY * yv l ωY)) PY :=
    fun k l ↦ ((hmemY k).integrable_mul (hmemY l)).const_mul _
  rw [hquad, integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint k l]
  have htr : ∑ k, (∫ ωY, ∑ l, R k l * (yv k ωY * yv l ωY) ∂PY) =
      (R * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).trace := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint k l, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, hentry k l]
    exact congrArg (R k l * ·)
      (congrArg (fun A ↦ A l k) (isSymm_netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).eq)
  rw [htr, sutvaBaselineSecondMoment_eq_stack]
  change (J * Q * Jᵀ * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).trace =
    (Q * (Jᵀ * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ * J)).trace
  rw [Matrix.mul_assoc J Q Jᵀ, Matrix.mul_assoc J (Q * Jᵀ), Matrix.trace_mul_comm J]
  simp only [Matrix.mul_assoc]

/-- Mean, variance, and covariance summary of unit 0's potential-outcome pair `(Y 0).1, (Y 0).2`
for `expected_variance_reduction_sutva*`. -/
noncomputable def sutvaOutcomeMoments (PY : Measure ΩY) (hn : 0 < n)
    (Y : Fin n → ΩY → ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY, ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY,
    variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY, variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY,
    covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY)

/-- Semantic defining equation for `sutvaOutcomeMoments`. -/
theorem sutvaOutcomeMoments_def (PY : Measure ΩY) (hn : 0 < n)
    (Y : Fin n → ΩY → ℝ × ℝ) :
    sutvaOutcomeMoments PY hn Y =
      (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY, ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY,
        variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY, variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY,
        covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY) := by
  rfl

private noncomputable def sutvaOutcomeM (P : Measure Ω) (W : Fin n → Ω → Bool)
    (PY : Measure ΩY) (hn : 0 < n) (Y : Fin n → ΩY → ℝ × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let mom := sutvaOutcomeMoments PY hn Y
  sutvaM P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2

private lemma posSemidef_sutvaOutcomeM (P : Measure Ω) (W : Fin n → Ω → Bool)
    {PY : Measure ΩY} [IsProbabilityMeasure PY] (hn : 0 < n) {Y : Fin n → ΩY → ℝ × ℝ}
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY) :
    (sutvaOutcomeM P W PY hn Y).PosSemidef := by
  exact posSemidef_sutvaM P W (variance_nonneg _ PY) (variance_nonneg _ PY)
    (sq_covariance_le_variance_mul_variance hmem1 hmem2)

/-- Exact trace representation of expected design variance reduction under i.i.d. outcomes. -/
theorem expected_variance_reduction_sutvaCV_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {W : Fin n → Ω → Bool} (hn : 0 < n)
    (hW : ∀ i, Measurable (W i)) (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY) (a₁ a₀ : Fin n → ℝ) :
    let μ₁ := ∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY; let μ₀ := ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY
    let σ₁_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY
    let σ₀_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
    let σ₁₀ := covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
    let M := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    ∫ ωY, (variance (sutvaHT P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)) P -
        variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀
          (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) ∂PY =
      (1 / (n : ℝ) ^ 2) * netTraceObj (sutvaCovMatrix P W) M (sutvaBasisMatrix a₁ a₀) := by
  intro μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ M
  let Smat := sutvaCovMatrix P W; let A := sutvaBasisMatrix a₁ a₀
  let Q := Smat * A * psdPinv (Aᵀ * Smat * A) * Aᵀ * Smat
  have hdiff : (fun ωY ↦ variance (sutvaHT P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)) P -
        variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀
          (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) =
      fun ωY ↦ (1 / (n : ℝ) ^ 2) *
        let g := sutvaBaselineG P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
        dotProduct g (Q.mulVec g) := by
    ext ωY; rw [variance_sutvaHT_eq hW hpi, variance_sutvaCV_sutvaOptGamma_eq hn hW hpi]
    dsimp only [Smat, A, Q]; ring
  rw [hdiff, integral_const_mul,
    integral_quadForm_sutvaBaselineG_of_iid hn hmeasY hindepY hidentY hmem1 hmem2 Q]
  congr 1; let E := sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  change (Q * E).trace = netTraceObj Smat M A
  rw [show Q * E = (Smat * A) * (psdPinv (Aᵀ * Smat * A) * (Aᵀ * Smat * E)) by
      simp only [Q, Matrix.mul_assoc], Matrix.trace_mul_comm (Smat * A),
    Matrix.mul_assoc (psdPinv (Aᵀ * Smat * A)), netTraceObj_def]
  congr 2; dsimp only [Smat, M, E]
  have hS_sq := psdSqrt_mul_self (posSemidef_sutvaCovMatrix (P := P) hW)
  rw [sutvaM_eq_sandwich]; conv_lhs => rw [← hS_sq]
  simp only [Matrix.mul_assoc]

/-- Ky Fan spectral upper bound $(\lambda_1(M) + \lambda_2(M)) / n^2$ on expected variance
reduction (`2 ≤ n`). -/
theorem expected_variance_reduction_sutvaCV_le {P : Measure Ω} [IsProbabilityMeasure P]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {W : Fin n → Ω → Bool} (hn : 2 ≤ n)
    (hW : ∀ i, Measurable (W i)) (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, by omega⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).2) 2 PY) (a₁ a₀ : Fin n → ℝ) :
    let mom := sutvaOutcomeMoments PY (by omega) Y
    let M := sutvaM P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2
    ∫ ωY, (variance (sutvaHT P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)) P -
        variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀
          (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) ∂PY ≤
      (sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) / (n : ℝ) ^ 2 := by
  intro mom M
  have htr := trace_psdPinv_quadratic_le_sum_sortedEigenvalue hn
    (posSemidef_sutvaCovMatrix (P := P) hW) (posSemidef_sutvaOutcomeM P W (by omega) hmem1 hmem2)
    (sutvaBasisMatrix a₁ a₀)
  rw [Fin.sum_univ_two, ← netTraceObj_def] at htr
  simp only [Fin.val_zero, Fin.val_one] at htr
  dsimp only [sutvaOutcomeM, sutvaOutcomeMoments] at htr
  calc ∫ ωY, (variance (sutvaHT P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)) P -
        variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀
          (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) ∂PY
    _ = (1 / (n : ℝ) ^ 2) * netTraceObj (sutvaCovMatrix P W) M (sutvaBasisMatrix a₁ a₀) :=
      expected_variance_reduction_sutvaCV_eq (by omega) hW hpi hmeasY hindepY hidentY hmem1 hmem2
        a₁ a₀
    _ ≤ (1 / (n : ℝ) ^ 2) *
        (sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) :=
      mul_le_mul_of_nonneg_left htr (one_div_nonneg.mpr (sq_nonneg _))
    _ = (sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) / (n : ℝ) ^ 2 :=
      one_div_mul_eq_div _ _

private lemma netTraceObj_single_col_le {n : ℕ} (hn : 0 < n)
    {Smat M : Matrix (Fin n) (Fin n) ℝ} (hS : Smat.PosSemidef) (hM : M.PosSemidef)
    (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin 2) ℝ)
    (hA : (∀ i, A i 0 = v i ∧ A i 1 = 0) ∨ (∀ i, A i 0 = 0 ∧ A i 1 = v i)) :
    netTraceObj Smat M A ≤ sortedEigenvalue M ⟨0, hn⟩ := by
  let B₁ : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
  have hbound : netTraceObj Smat M B₁ ≤ sortedEigenvalue M ⟨0, hn⟩ := by
    simpa [Fin.sum_univ_one, netTraceObj_def] using
      trace_psdPinv_quadratic_le_sum_sortedEigenvalue (by omega : 1 ≤ n) hS hM B₁
  let c : ℝ := (B₁ᵀ * Smat * B₁) 0 0; let d : ℝ := (B₁ᵀ * psdSqrt Smat * M * psdSqrt Smat * B₁) 0 0
  have hc_nn : 0 ≤ c := by
    simpa [c, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hS.conjTranspose_mul_mul_same B₁).diag_nonneg (i := (0 : Fin 1))
  have htr1 : netTraceObj Smat M B₁ = c⁻¹ * d := by
    have hpinv1 : psdPinv (B₁ᵀ * Smat * B₁) = Matrix.of fun _ _ ↦ c⁻¹ := by
      by_cases hc0 : c = 0
      · have hB0 : B₁ᵀ * Smat * B₁ = 0 := by ext r s; fin_cases r; fin_cases s; exact hc0
        rw [hB0, hc0, inv_zero, psdPinv_def, Matrix.pinv_zero]; ext r s; rfl
      · rw [psdPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
        have h1 : (B₁ᵀ * Smat * B₁) * (Matrix.of fun _ _ ↦ c⁻¹) = 1 := by
          ext r s; fin_cases r; fin_cases s; simpa [Matrix.mul_apply, c] using mul_inv_cancel₀ hc0
        have h2 : (Matrix.of fun _ _ ↦ c⁻¹) * (B₁ᵀ * Smat * B₁) = 1 := by
          ext r s; fin_cases r; fin_cases s; simpa [Matrix.mul_apply, c] using inv_mul_cancel₀ hc0
        exact ⟨by rw [h1, Matrix.one_mul], by rw [h2, Matrix.one_mul],
          h1 ▸ Matrix.isHermitian_one, h2 ▸ Matrix.isHermitian_one⟩
    rw [netTraceObj_def, hpinv1, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
  have hd0 : c = 0 → d = 0 := fun hc0 ↦ by
    have hsq : ((psdSqrt Smat * B₁)ᵀ * (psdSqrt Smat * B₁)) 0 0 = 0 := by
      rw [Matrix.transpose_mul, (isSymm_psdSqrt Smat).eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc B₁ᵀ, psdSqrt_mul_self hS]
      exact hc0
    have hX0 : psdSqrt Smat * B₁ = 0 := by
      ext i r; fin_cases r; simp only [Matrix.mul_apply, Matrix.transpose_apply] at hsq
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_self_nonneg _).mp hsq i (Finset.mem_univ i))
    have hq : B₁ᵀ * psdSqrt Smat * M * psdSqrt Smat * B₁ =
        (psdSqrt Smat * B₁)ᵀ * M * (psdSqrt Smat * B₁) := by
      simp only [Matrix.transpose_mul, (isSymm_psdSqrt Smat).eq, Matrix.mul_assoc]
    dsimp only [d]; rw [hq, hX0]; simp
  rcases hA with h0 | h1
  · have htr2 := trace_psdPinv_congr_diag_two (N₀ := Matrix.diagonal ![d, 0]) hc_nn le_rfl
      (fun hc0 j ↦ by fin_cases j <;> simp [hd0 hc0]) (fun _ j ↦ by fin_cases j <;> simp)
      (isUnit_one : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ))
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at htr2
    refine (Eq.trans ?_ htr1.symm).trans_le hbound
    rw [netTraceObj_def, show Aᵀ * Smat * A = Matrix.diagonal ![c, 0] by
      ext r s; fin_cases r <;> fin_cases s <;> simp [c, B₁, Matrix.mul_apply, (h0 _).1, (h0 _).2],
      show Aᵀ * psdSqrt Smat * M * psdSqrt Smat * A = Matrix.diagonal ![d, 0] by
      ext r s; fin_cases r <;> fin_cases s <;> simp [d, B₁, Matrix.mul_apply, (h0 _).1, (h0 _).2],
      htr2]; by_cases hc0 : c = 0 <;> simp [hc0, div_eq_inv_mul]
  · have htr2 := trace_psdPinv_congr_diag_two (N₀ := Matrix.diagonal ![0, d]) le_rfl hc_nn
      (fun _ j ↦ by fin_cases j <;> simp) (fun hc0 j ↦ by fin_cases j <;> simp [hd0 hc0])
      (isUnit_one : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ))
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at htr2
    refine (Eq.trans ?_ htr1.symm).trans_le hbound
    rw [netTraceObj_def, show Aᵀ * Smat * A = Matrix.diagonal ![0, c] by
      ext r s; fin_cases r <;> fin_cases s <;> simp [c, B₁, Matrix.mul_apply, (h1 _).1, (h1 _).2],
      show Aᵀ * psdSqrt Smat * M * psdSqrt Smat * A = Matrix.diagonal ![0, d] by
      ext r s; fin_cases r <;> fin_cases s <;> simp [d, B₁, Matrix.mul_apply, (h1 _).1, (h1 _).2],
      htr2]; by_cases hc0 : c = 0 <;> simp [hc0, div_eq_inv_mul]

/-- Single-basis Case 2 bound (`a₀ = 0` or `a₁ = 0`, `2 ≤ n`): trace objective is at most
$\lambda_1(M) \le \lambda_1(M) + \lambda_2(M)$. -/
theorem expected_variance_reduction_sutvaCV_singleBasis_le {P : Measure Ω}
    [IsProbabilityMeasure P] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {W : Fin n → Ω → Bool} (hn : 2 ≤ n) (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, by omega⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).2) 2 PY) (a₁ a₀ : Fin n → ℝ) :
    let mom := sutvaOutcomeMoments PY (by omega) Y
    let M := sutvaM P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2
    netTraceObj (sutvaCovMatrix P W) M (sutvaBasisMatrix a₁ 0) ≤
        sortedEigenvalue M ⟨0, by omega⟩ ∧
      netTraceObj (sutvaCovMatrix P W) M (sutvaBasisMatrix 0 a₀) ≤
        sortedEigenvalue M ⟨0, by omega⟩ ∧
      sortedEigenvalue M ⟨0, by omega⟩ ≤
        sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩ ∧
      ∫ ωY, (variance (sutvaHT P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)) P -
          variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ 0
            (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ 0)) P) ∂PY ≤
        sortedEigenvalue M ⟨0, by omega⟩ / (n : ℝ) ^ 2 := by
  have hS : (sutvaCovMatrix P W).PosSemidef := posSemidef_sutvaCovMatrix hW
  have hM : (sutvaOutcomeM P W PY (by omega) Y).PosSemidef :=
    posSemidef_sutvaOutcomeM P W (by omega) hmem1 hmem2
  have hb1 := netTraceObj_single_col_le (by omega) hS hM a₁ (sutvaBasisMatrix a₁ 0)
    (Or.inl fun i ↦ by simp)
  have hb0 := netTraceObj_single_col_le (by omega) hS hM (-a₀) (sutvaBasisMatrix 0 a₀)
    (Or.inr fun i ↦ by simp)
  refine ⟨hb1, hb0, le_add_of_nonneg_right (sortedEigenvalue_nonneg_of_posSemidef hM ⟨1, by omega⟩),
    ?_⟩
  simpa only [sutvaOutcomeM, sutvaOutcomeMoments, one_div_mul_eq_div] using
    (expected_variance_reduction_sutvaCV_eq (by omega) hW hpi hmeasY hindepY hidentY hmem1 hmem2
      a₁ 0).trans_le (mul_le_mul_of_nonneg_left hb1 (one_div_nonneg.mpr (sq_nonneg _)))

/-- Exact attainment of $(\lambda_1(M) + \lambda_2(M)) / n^2$ by `(sutvaOptBasis₁, sutvaOptBasis₀)`
for any invertible `2 × 2` scaling matrix `C` (`2 ≤ n`). -/
theorem expected_variance_reduction_sutvaOptBasis_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {W : Fin n → Ω → Bool} (hn : 2 ≤ n)
    (hW : ∀ i, Measurable (W i)) (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, by omega⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).2) 2 PY)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : IsUnit C) :
    let mom := sutvaOutcomeMoments PY (by omega) Y
    let M := sutvaM P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2
    let a₁_star := sutvaOptBasis₁ P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2 hn C
    let a₀_star := sutvaOptBasis₀ P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2 hn C
    ∫ ωY, (variance (sutvaHT P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)) P -
        variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁_star a₀_star
          (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁_star a₀_star)) P) ∂PY =
      (sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) / (n : ℝ) ^ 2 := by
  intro mom M a₁_star a₀_star
  have htr := netTraceObj_psdInvSqrt_sortedEigenvector_two_eq hn (posSemidef_sutvaCovMatrix hW)
    (isSymm_sutvaBaselineSecondMoment P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2)
    (sutvaM_eq_sandwich P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2)
    (posSemidef_sutvaOutcomeM P W (by omega) hmem1 hmem2) hC
  dsimp only [sutvaOutcomeM, sutvaOutcomeMoments] at htr
  rw [expected_variance_reduction_sutvaCV_eq (by omega) hW hpi hmeasY hindepY hidentY hmem1 hmem2
    a₁_star a₀_star]
  change (1 / (n : ℝ) ^ 2) * netTraceObj (sutvaCovMatrix P W) M
      (sutvaBasisMatrix a₁_star a₀_star) =
    (sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) / (n : ℝ) ^ 2
  rw [sutvaBasisMatrix_sutvaOptBasis_eq, sutvaOptBasisMatrix_def, htr, one_div_mul_eq_div]

/-- Global superpopulation variance optimality of `(sutvaOptBasis₁, sutvaOptBasis₀)` (`2 ≤ n`). -/
theorem expected_variance_sutvaCV_sutvaOptBasis_le {P : Measure Ω} [IsProbabilityMeasure P]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {W : Fin n → Ω → Bool} (hn : 2 ≤ n)
    (hW : ∀ i, Measurable (W i)) (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, by omega⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, by omega⟩ ωY).2) 2 PY)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : IsUnit C) (a₁ a₀ : Fin n → ℝ) :
    let mom := sutvaOutcomeMoments PY (by omega) Y
    let a₁_star := sutvaOptBasis₁ P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2 hn C
    let a₀_star := sutvaOptBasis₀ P W mom.1 mom.2.1 mom.2.2.1 mom.2.2.2.1 mom.2.2.2.2 hn C
    ∫ ωY, variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁_star a₀_star
        (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁_star a₀_star)) P ∂PY ≤
      ∫ ωY, variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀
        (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P ∂PY := by
  intro mom a₁_star a₀_star
  have hint_ht : Integrable
      (fun ωY ↦ variance (sutvaHT P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)) P) PY := by
    have heq : (fun ωY ↦ variance (sutvaHT P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)) P) =
        fun ωY ↦ (1 / (n : ℝ) ^ 2) *
          let g := sutvaBaselineG P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
          dotProduct g ((sutvaCovMatrix P W).mulVec g) :=
      funext fun ωY ↦ variance_sutvaHT_eq hW hpi _ _
    rw [heq]; exact (integrable_quadForm_sutvaBaselineG_of_iid (by omega) hidentY hmem1
      hmem2 _).const_mul _
  have hint_cv : ∀ b₁ b₀ : Fin n → ℝ, Integrable (fun ωY ↦
      variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) b₁ b₀
        (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) b₁ b₀)) P) PY := fun b₁ b₀ ↦ by
    let B := sutvaBasisMatrix b₁ b₀; let Smat := sutvaCovMatrix P W
    let Q := Smat - Smat * B * psdPinv (Bᵀ * Smat * B) * Bᵀ * Smat
    have heq : (fun ωY ↦ variance (sutvaCV P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) b₁ b₀
          (sutvaOptGamma P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) b₁ b₀)) P) =
        fun ωY ↦ (1 / (n : ℝ) ^ 2) *
          let g := sutvaBaselineG P W (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
          dotProduct g (Q.mulVec g) := by
      ext ωY; rw [variance_sutvaCV_sutvaOptGamma_eq (by omega) hW hpi]
      dsimp only [Q, B, Smat]; rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [heq]; exact (integrable_quadForm_sutvaBaselineG_of_iid (by omega) hidentY hmem1
      hmem2 Q).const_mul _
  have hle := expected_variance_reduction_sutvaCV_le hn hW hpi hmeasY hindepY hidentY hmem1 hmem2
    a₁ a₀
  have heq := expected_variance_reduction_sutvaOptBasis_eq hn hW hpi hmeasY hindepY hidentY hmem1
    hmem2 hC
  dsimp only at hle heq
  rw [integral_sub hint_ht (hint_cv a₁ a₀)] at hle
  rw [integral_sub hint_ht (hint_cv a₁_star a₀_star)] at heq
  linarith

end SuperpopulationTheorems
end OptimalControlVariates

/-! ### 3. Example EC.2: Nesting of SUTVA in Network Interference (lines 1974–2004, 4674–4758) -/

section NetworkNesting
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

private def sutvaLift : Matrix (Fin (2 * n)) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    if hk : k.1 < n then (if (⟨k.1, hk⟩ : Fin n) = j then 1 else 0)
    else (if (⟨k.1 - n, by omega⟩ : Fin n) = j then -1 else 0)

private lemma sutvaLift_first (i j : Fin n) :
    sutvaLift (netFirstIdx i) j = if i = j then 1 else 0 := by
  rw [sutvaLift, Matrix.of_apply, dite_eq_left (netFirstIdx_lt i)]
  simp [val_netFirstIdx]

private lemma sutvaLift_second (i j : Fin n) :
    sutvaLift (netSecondIdx i) j = if i = j then -1 else 0 := by
  rw [sutvaLift, Matrix.of_apply, dite_eq_right (not_netSecondIdx_lt i)]
  congr 1; exact propext ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
    fun h ↦ by subst h; ext; simp⟩

private lemma sutvaLift_transpose_mul_self :
    (sutvaLift (n := n))ᵀ * sutvaLift = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; rw [Matrix.mul_apply, sum_fin_two_mul]
  simp only [Matrix.transpose_apply, sutvaLift_first, sutvaLift_second, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; norm_num
  · simp [hij, Ne.symm hij]

private lemma sutvaLift_transpose_mul_netBlockBasis (a₁ a₀ : Fin n → ℝ) :
    (sutvaLift (n := n))ᵀ * netBlockBasis a₁ a₀ = sutvaBasisMatrix a₁ a₀ := by
  ext i r; rw [Matrix.mul_apply, sum_fin_two_mul]
  fin_cases r <;>
    simp [Matrix.transpose_apply, sutvaLift_first, sutvaLift_second, sutvaBasisMatrix_apply]

private lemma netProb₁_sutvaExposure (P : Measure Ω) (W : Fin n → Ω → Bool) (i : Fin n) :
    netProb₁ P W sutvaExposure (fun _ ↦ true) i = sutvaPi P W i := by
  rw [netProb₁_def, sutvaPi_apply]
  simp [sutvaExposure_apply]

section ProbNesting
variable {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}

private lemma netProb₀_sutvaExposure (hW : ∀ j, Measurable (W j)) (i : Fin n) :
    netProb₀ P W sutvaExposure (fun _ ↦ false) i = 1 - sutvaPi P W i := by
  have h1 := integral_boolNegIndicator_eq (P := P) hW i
  have hneg : boolNegIndicator W i = boolIndicator (fun j ω ↦ !W j ω) i := by
    ext ω; simp only [boolNegIndicator_apply, boolIndicator_apply]; cases W i ω <;> rfl
  have hm : ∀ j, Measurable (fun ω ↦ !W j ω) :=
    fun j ↦ (Measurable.of_discrete (f := Bool.not)).comp (hW j)
  rw [hneg, integral_boolIndicator_eq_measureReal hm i] at h1
  have hset : {ω : Ω | (!W i ω) = true} = {ω : Ω | W i ω = false} := by
    ext ω; cases W i ω <;> simp
  rw [hset] at h1
  rw [netProb₀_def, sutvaPi_apply]
  simpa [sutvaExposure_apply] using h1

private lemma netOmega_sutvaExposure_eq_sutvaLift (hW : ∀ i, Measurable (W i)) :
    netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) =
      sutvaLift * sutvaCovMatrix P W * (sutvaLift (n := n))ᵀ := by
  ext k l; rw [Matrix.mul_apply]
  rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases fin_two_mul_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [(netOmega_sutvaExposure_blocks (P := P) hW i j).1]
    simp [Matrix.mul_apply, sutvaLift_first, sutvaCovMatrix_def]
  · rw [(netOmega_sutvaExposure_blocks (P := P) hW i j).2.1]
    simp [Matrix.mul_apply, sutvaLift_first, sutvaLift_second, sutvaCovMatrix_def]
  · rw [(netOmega_sutvaExposure_blocks (P := P) hW i j).2.2.1]
    simp [Matrix.mul_apply, sutvaLift_first, sutvaLift_second, sutvaCovMatrix_def]
  · rw [(netOmega_sutvaExposure_blocks (P := P) hW i j).2.2.2]
    simp [Matrix.mul_apply, sutvaLift_second, sutvaCovMatrix_def]

/-- Gram-matrix identity $B^\top \Omega B = A^\top \Sigma A$ under `sutvaExposure`. -/
theorem netBlockBasis_transpose_netOmega_sutvaExposure_mul (hW : ∀ i, Measurable (W i))
    (a₁ a₀ : Fin n → ℝ) :
    (netBlockBasis a₁ a₀)ᵀ * netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) *
        netBlockBasis a₁ a₀ =
      (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀ := by
  calc (netBlockBasis a₁ a₀)ᵀ * netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) *
        netBlockBasis a₁ a₀
    _ = (((sutvaLift (n := n))ᵀ * netBlockBasis a₁ a₀)ᵀ) * sutvaCovMatrix P W *
          ((sutvaLift (n := n))ᵀ * netBlockBasis a₁ a₀) := by
      rw [netOmega_sutvaExposure_eq_sutvaLift hW]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀ := by
      rw [sutvaLift_transpose_mul_netBlockBasis]

private lemma isSymm_netPiMatrix_inv_sutvaExposure (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) :
    ((netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false))⁻¹).IsSymm := by
  have h1 : ∀ i, netProb₁ P W sutvaExposure (fun _ ↦ true) i ≠ 0 :=
    fun i ↦ by rw [netProb₁_sutvaExposure]; exact (hpi i).1.ne'
  have h0 : ∀ i, netProb₀ P W sutvaExposure (fun _ ↦ false) i ≠ 0 :=
    fun i ↦ by rw [netProb₀_sutvaExposure hW i]; exact (sub_pos.mpr (hpi i).2).ne'
  rw [inv_netPiMatrix h1 h0]
  exact Matrix.isSymm_diagonal _

private lemma netPiMatrix_inv_mul_sutvaLift (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) :
    (netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false))⁻¹ * sutvaLift =
      sutvaPiInvStack P W := by
  have h1 : ∀ i, netProb₁ P W sutvaExposure (fun _ ↦ true) i ≠ 0 :=
    fun i ↦ by rw [netProb₁_sutvaExposure]; exact (hpi i).1.ne'
  have h0 : ∀ i, netProb₀ P W sutvaExposure (fun _ ↦ false) i ≠ 0 :=
    fun i ↦ by rw [netProb₀_sutvaExposure hW i]; exact (sub_pos.mpr (hpi i).2).ne'
  rw [inv_netPiMatrix h1 h0]
  ext k j; rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [Matrix.diagonal_mul, netPiMatrix_netFirstIdx, netProb₁_sutvaExposure, sutvaLift_first,
      sutvaPiInvStack_first, inv_sutvaPi₁ (fun m ↦ (hpi m).1)]
    by_cases hij : i = j <;> simp [hij]
  · rw [Matrix.diagonal_mul, netPiMatrix_netSecondIdx, netProb₀_sutvaExposure hW i,
      sutvaLift_second, sutvaPiInvStack_second, inv_sutvaPi₀ (fun m ↦ (hpi m).2)]
    by_cases hij : i = j <;> simp [hij]

private lemma sutvaLift_transpose_mul_netPiMatrix_inv (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) :
    (sutvaLift (n := n))ᵀ * (netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false))⁻¹ =
      (sutvaPiInvStack P W)ᵀ := by
  rw [← netPiMatrix_inv_mul_sutvaLift hW hpi, Matrix.transpose_mul,
    (isSymm_netPiMatrix_inv_sutvaExposure hW hpi).eq]

/-- Cross-covariance identity $B^\top \Omega \Pi^{-1} Y = A^\top \Sigma G$ under `sutvaExposure`. -/
theorem netBlockBasis_transpose_netOmega_sutvaExposure_mulVec_netYVec
    (hW : ∀ i, Measurable (W i)) (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1)
    (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    ((netBlockBasis a₁ a₀)ᵀ * netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) *
        (netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false))⁻¹).mulVec
        (netYVec Y₁ Y₀) =
      ((sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W).mulVec (sutvaBaselineG P W Y₁ Y₀) := by
  have hleft : (netBlockBasis a₁ a₀)ᵀ * netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) *
      (netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false))⁻¹ =
      (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * (sutvaPiInvStack P W)ᵀ := by
    rw [netOmega_sutvaExposure_eq_sutvaLift hW,
      show (netBlockBasis a₁ a₀)ᵀ * (sutvaLift * sutvaCovMatrix P W * (sutvaLift (n := n))ᵀ) *
        (netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false))⁻¹ =
        (((sutvaLift (n := n))ᵀ * netBlockBasis a₁ a₀)ᵀ) * sutvaCovMatrix P W *
          ((sutvaLift (n := n))ᵀ *
            (netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false))⁻¹) by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      sutvaLift_transpose_mul_netBlockBasis, sutvaLift_transpose_mul_netPiMatrix_inv hW hpi]
  rw [hleft, sutvaBaselineG_eq_stack_mulVec, Matrix.mulVec_mulVec]

/-- Under `sutvaExposure` and `0 < sutvaPi P W i < 1`, `netOptGamma` equals `sutvaOptGamma`. -/
theorem netOptGamma_sutvaExposure_eq_sutvaOptGamma (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    netOptGamma P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) Y₁ Y₀ a₁ a₀ =
      sutvaOptGamma P W Y₁ Y₀ a₁ a₀ := by
  rw [netOptGamma_def, sutvaOptGamma_def,
    netBlockBasis_transpose_netOmega_sutvaExposure_mul hW a₁ a₀,
    netBlockBasis_transpose_netOmega_sutvaExposure_mulVec_netYVec hW hpi Y₁ Y₀ a₁ a₀]

/-- Under `HasExposureOutcomes sutvaExposure Yfull ...`, `netCV` coincides pointwise with `sutvaCV`.
-/
theorem netCV_sutvaExposure_eq_sutvaCV (hW : ∀ i, Measurable (W i))
    {Yfull : Fin n → (Fin n → Bool) → ℝ} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes sutvaExposure Yfull (fun _ ↦ true) (fun _ ↦ false) Y₁ Y₀)
    (a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) (ω : Ω) :
    netCV P W Yfull sutvaExposure (fun _ ↦ true) (fun _ ↦ false) a₁ a₀ γ ω =
      sutvaCV P W Y₁ Y₀ a₁ a₀ γ ω := by
  have hb1 : ∀ i, boolIndicator (netExpBool W sutvaExposure (fun _ ↦ true)) i ω =
      boolIndicator W i ω := fun i ↦ by
    rw [boolIndicator_apply, netExpBool_sutvaExposure_true, ← boolIndicator_apply]
  have hht : netHT P W Yfull sutvaExposure (fun _ ↦ true) (fun _ ↦ false) ω =
      sutvaHT P W Y₁ Y₀ ω := by
    rw [netHT_apply, sutvaHT_apply, sutvaHT₁_eq, sutvaHT₀_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hout' := (hasExposureOutcomes_iff sutvaExposure Yfull (fun _ ↦ true) (fun _ ↦ false)
      Y₁ Y₀).mp hout
    rw [netObs_mul_boolIndicator_netExpBool hout'.1, netObs_mul_boolIndicator_netExpBool hout'.2,
      hb1 i, boolIndicator_netExpBool_sutvaExposure_false,
      netProb₁_sutvaExposure, netProb₀_sutvaExposure hW i]
  rw [netCV_apply, sutvaCV_apply, hht, netBasisCV₁_apply, netBasisCV₀_apply, sutvaBasisCV₁_apply,
    sutvaBasisCV₀_apply]
  simp_rw [hb1, boolIndicator_netExpBool_sutvaExposure_false, netProb₁_sutvaExposure,
    netProb₀_sutvaExposure hW]

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]

private lemma psdSqrt_netOmega_sutvaExposure_eq (hW : ∀ i, Measurable (W i)) :
    psdSqrt (netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)) =
      (Real.sqrt 2)⁻¹ • (sutvaLift * psdSqrt (sutvaCovMatrix P W) * (sutvaLift (n := n))ᵀ) := by
  let S := (Real.sqrt 2)⁻¹ • (sutvaLift * psdSqrt (sutvaCovMatrix P W) * (sutvaLift (n := n))ᵀ)
  have hS : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((posSemidef_psdSqrt (sutvaCovMatrix P W)).mul_mul_conjTranspose_same sutvaLift).smul
        (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  rw [psdSqrt_def]
  refine (((posSemidef_netOmega (P := P) hW sutvaExposure _ _).eq_covSqrt_iff hS).mpr ?_).symm
  dsimp only [S]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  calc (1 / 2 : ℝ) •
        ((sutvaLift * psdSqrt (sutvaCovMatrix P W) * (sutvaLift (n := n))ᵀ) *
          (sutvaLift * psdSqrt (sutvaCovMatrix P W) * (sutvaLift (n := n))ᵀ))
    _ = (1 / 2 : ℝ) • (sutvaLift * (psdSqrt (sutvaCovMatrix P W) * ((sutvaLift (n := n))ᵀ *
          sutvaLift) * psdSqrt (sutvaCovMatrix P W)) * (sutvaLift (n := n))ᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = ((1 / 2 : ℝ) * 2) • (sutvaLift * sutvaCovMatrix P W * (sutvaLift (n := n))ᵀ) := by
      rw [sutvaLift_transpose_mul_self]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        psdSqrt_mul_self (posSemidef_sutvaCovMatrix (P := P) hW), smul_smul]
    _ = _ := by norm_num [netOmega_sutvaExposure_eq_sutvaLift hW]

private lemma netM_sutvaExposure_eq_sutvaLift (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    let Ωmat := netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    let PiMat := netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ =
      (1 / 2 : ℝ) • (sutvaLift * sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ * (sutvaLift (n := n))ᵀ) := by
  intro Ωmat PiMat; dsimp only [Ωmat, PiMat]
  rw [netM_def, psdSqrt_netOmega_sutvaExposure_eq hW]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]; congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sutvaLift (n := n))ᵀ, sutvaLift_transpose_mul_netPiMatrix_inv hW hpi,
    ← Matrix.mul_assoc (netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false))⁻¹,
    netPiMatrix_inv_mul_sutvaLift hW hpi,
    ← Matrix.mul_assoc (netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀),
    ← Matrix.mul_assoc (sutvaPiInvStack P W)ᵀ, ← Matrix.mul_assoc (sutvaPiInvStack P W)ᵀ,
    ← sutvaBaselineSecondMoment_eq_stack,
    ← Matrix.mul_assoc (psdSqrt (sutvaCovMatrix P W)),
    ← Matrix.mul_assoc (psdSqrt (sutvaCovMatrix P W) * _), ← sutvaM_eq_sandwich]

/-- Trace-objective equivalence between `2n × 2n` network interference under `sutvaExposure` and
`n × n` SUTVA. -/
theorem netTraceObj_netM_sutvaExposure_eq_sutvaM (hW : ∀ i, Measurable (W i))
    (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1) (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ)
    (a₁ a₀ : Fin n → ℝ) :
    let Ωmat := netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    let PiMat := netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    let M_net := netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    let M_sutva := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    netTraceObj Ωmat M_net (netBlockBasis a₁ a₀) =
      netTraceObj (sutvaCovMatrix P W) M_sutva (sutvaBasisMatrix a₁ a₀) := by
  intro Ωmat PiMat M_net M_sutva
  let L : Matrix (Fin (2 * n)) (Fin n) ℝ := sutvaLift
  have hSB : psdSqrt Ωmat * netBlockBasis a₁ a₀ =
      (Real.sqrt 2)⁻¹ • (L * (psdSqrt (sutvaCovMatrix P W) * sutvaBasisMatrix a₁ a₀)) := by
    dsimp only [Ωmat, L]
    rw [psdSqrt_netOmega_sutvaExposure_eq hW, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, sutvaLift_transpose_mul_netBlockBasis]
  have hnum : (netBlockBasis a₁ a₀)ᵀ * psdSqrt Ωmat * M_net * psdSqrt Ωmat * netBlockBasis a₁ a₀ =
      (sutvaBasisMatrix a₁ a₀)ᵀ * psdSqrt (sutvaCovMatrix P W) * M_sutva *
        psdSqrt (sutvaCovMatrix P W) * sutvaBasisMatrix a₁ a₀ := by
    have h1 : (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ * (2 * 2) = 1 := by
      rw [show (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ * (2 * 2) =
        ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * 2 by ring, inv_sqrt_two_mul_self]; norm_num
    rw [show (netBlockBasis a₁ a₀)ᵀ * psdSqrt Ωmat * M_net * psdSqrt Ωmat * netBlockBasis a₁ a₀ =
        (psdSqrt Ωmat * netBlockBasis a₁ a₀)ᵀ * (M_net * (psdSqrt Ωmat * netBlockBasis a₁ a₀)) by
        rw [Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq]; simp only [Matrix.mul_assoc],
      hSB, show M_net = (1 / 2 : ℝ) • (L * M_sutva * Lᵀ) from
        netM_sutvaExposure_eq_sutvaLift hW hpi μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul,
      (isSymm_psdSqrt (sutvaCovMatrix P W)).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᵀ L, sutvaLift_transpose_mul_self,
      ← Matrix.mul_assoc Lᵀ L, sutvaLift_transpose_mul_self]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [show (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ * (2 * 2) = 1 from h1,
      one_smul]
  rw [netTraceObj_def, netTraceObj_def]; dsimp only [Ωmat] at hnum ⊢
  rw [netBlockBasis_transpose_netOmega_sutvaExposure_mul hW a₁ a₀, hnum]

/-- Nonbinding block-diagonal constraint under `sutvaExposure`: restricted and unconstrained `sSup`
of `netTraceObj` coincide. -/
theorem sSup_netTraceObj_sutvaExposure_blockDiag_eq (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hM : M.PosSemidef) :
    let Ωmat := netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    let f := fun B : Matrix (Fin (2 * n)) (Fin 2) ℝ ↦ netTraceObj Ωmat M B
    f '' {B | IsNetBlockDiag B} = Set.range f ∧
      (f '' {B | IsNetBlockDiag B}).Nonempty ∧
      BddAbove (Set.range f) ∧
      sSup (f '' {B | IsNetBlockDiag B}) = sSup (Set.range f) := by
  intro Ωmat f
  have himg : f '' {B | IsNetBlockDiag B} = Set.range f := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨B, _, hB⟩ ↦ ⟨B, hB⟩, fun ⟨B, hB⟩ ↦
      ⟨sutvaBlockify B, isNetBlockDiag_sutvaBlockify B,
        (netTraceObj_sutvaExposure_sutvaBlockify hW M B).trans hB⟩⟩
  refine ⟨himg, ⟨f (netBlockBasis 0 0), netBlockBasis 0 0, isNetBlockDiag_netBlockBasis 0 0, rfl⟩,
    ⟨sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩, ?_⟩, congrArg sSup himg⟩
  rintro x ⟨B, rfl⟩
  exact netTraceObj_le_sum_sortedEigenvalue hn
    (posSemidef_netOmega (P := P) hW sutvaExposure (fun _ ↦ true) (fun _ ↦ false)) hM B

/-- Equality of top-two-eigenvalue sums $\lambda_1(M_{\mathrm{net}}) + \lambda_2(M_{\mathrm{net}}) =
\lambda_1(M_{\mathrm{SUTVA}}) + \lambda_2(M_{\mathrm{SUTVA}})$ under `sutvaExposure` (`2 ≤ n`). -/
theorem sum_sortedEigenvalue_netM_sutvaExposure_eq_sutvaM (hn : 2 ≤ n)
    (hW : ∀ i, Measurable (W i)) (hpi : ∀ i, 0 < sutvaPi P W i ∧ sutvaPi P W i < 1)
    {μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ} (h₁ : 0 ≤ σ₁_sq) (h₀ : 0 ≤ σ₀_sq)
    (h₁₀ : σ₁₀ ^ 2 ≤ σ₁_sq * σ₀_sq) :
    let Ωmat := netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    let PiMat := netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    let M_net := netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    let M_sutva := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    sortedEigenvalue M_net ⟨0, by omega⟩ + sortedEigenvalue M_net ⟨1, by omega⟩ =
      sortedEigenvalue M_sutva ⟨0, by omega⟩ + sortedEigenvalue M_sutva ⟨1, by omega⟩ := by
  intro Ωmat PiMat M_net M_sutva
  have hΩ := posSemidef_netOmega (P := P) hW sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
  have hS := posSemidef_sutvaCovMatrix (P := P) hW
  have hPiSymm := isSymm_netPiMatrix_inv_sutvaExposure hW hpi
  have hM_net : M_net.PosSemidef := posSemidef_netM Ωmat hPiSymm h₁ h₀ h₁₀
  have hM_sutva : M_sutva.PosSemidef := posSemidef_sutvaM P W h₁ h₀ h₁₀
  refine le_antisymm ?_ ?_
  · let E_net := PiMat⁻¹ * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ * PiMat⁻¹
    have hE_net : E_net.IsSymm := by
      dsimp only [E_net]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        (isSymm_netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).eq, hPiSymm.eq, Matrix.mul_assoc]
    have hMeq : M_net = psdSqrt Ωmat * E_net * psdSqrt Ωmat := by
      dsimp only [M_net, E_net]; rw [netM_def]; simp only [Matrix.mul_assoc]
    let B₀ := psdInvSqrt Ωmat * (Matrix.of fun k (r : Fin 2) ↦
      sortedEigenvector M_net ⟨r.1, by omega⟩ k) * (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hatt := netTraceObj_psdInvSqrt_sortedEigenvector_mul_eq (by omega : 0 < n) hΩ hE_net
      hMeq hM_net isUnit_one
    dsimp only at hatt
    rw [← hatt, ← netTraceObj_sutvaExposure_sutvaBlockify hW M_net B₀, sutvaBlockify_def,
      netTraceObj_netM_sutvaExposure_eq_sutvaM hW hpi]
    simpa [Fin.sum_univ_two, ← netTraceObj_def] using
      trace_psdPinv_quadratic_le_sum_sortedEigenvalue hn hS hM_sutva
        (sutvaBasisMatrix (fun i ↦ B₀ (netFirstIdx i) 0 - B₀ (netSecondIdx i) 0)
          (fun i ↦ B₀ (netSecondIdx i) 1 - B₀ (netFirstIdx i) 1))
  · let a₁_star := sutvaOptBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn 1
    let a₀_star := sutvaOptBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn 1
    have hatt := netTraceObj_psdInvSqrt_sortedEigenvector_two_eq hn hS
      (isSymm_sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀)
      (sutvaM_eq_sandwich P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) hM_sutva isUnit_one
    dsimp only at hatt
    rw [← hatt, ← sutvaOptBasisMatrix_def, ← sutvaBasisMatrix_sutvaOptBasis_eq,
      ← netTraceObj_netM_sutvaExposure_eq_sutvaM hW hpi]
    exact netTraceObj_le_sum_sortedEigenvalue (by omega) hΩ hM_net (netBlockBasis a₁_star a₀_star)

end ProbNesting
end NetworkNesting

/-! ### 4. Lemma EC.9, Proposition EC.1 & Singular-Design Counterexample (lines 2010–2026) -/

section OrthonormalOptimalBases
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

/-- Lemma EC.9: if $M = \Sigma^{1/2} E \Sigma^{1/2}$ with $E$ symmetric and $\lambda_l(M) > 0$,
then the $l$-th sorted eigenvector $u_l(M)$ lies in $\mathrm{range}(\Sigma)$. -/
theorem sortedEigenvector_mem_range_sutvaCovMatrix_of_pos {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    {E M : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    (hM : M = psdSqrt (sutvaCovMatrix P W) * E * psdSqrt (sutvaCovMatrix P W))
    (l : Fin n) (hl : 0 < sortedEigenvalue M l) :
    sortedEigenvector M l ∈ Set.range (sutvaCovMatrix P W).mulVec := by
  subst hM
  exact sortedEigenvector_mem_range_of_pos (posSemidef_sutvaCovMatrix (P := P) hW) hE hl

/-- Specialization of Lemma EC.9 to `sutvaM`. -/
theorem sortedEigenvector_sutvaM_mem_range_of_pos (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Fin n → Ω → Bool) (hW : ∀ i, Measurable (W i)) (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ)
    (l : Fin n) (hl : 0 < sortedEigenvalue (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) l) :
    sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) l ∈
      Set.range (sutvaCovMatrix P W).mulVec := by
  exact sortedEigenvector_mem_range_sutvaCovMatrix_of_pos hW
    (isSymm_sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀)
    (sutvaM_eq_sandwich P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) l hl

/-- Orthonormalized first optimal control-variate basis vector
$a_1^* = \sqrt{n} \Sigma^{-1/2} u_1$. -/
noncomputable def sutvaOrthonormalBasis₁ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (_hn : 2 ≤ n) : Fin n → ℝ :=
  Real.sqrt (n : ℝ) • (psdInvSqrt (sutvaCovMatrix P W)).mulVec
    (sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨0, by omega⟩)
theorem sutvaOrthonormalBasis₁_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) :
    sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn =
      Real.sqrt (n : ℝ) • (psdInvSqrt (sutvaCovMatrix P W)).mulVec
        (sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨0, by omega⟩) := by rfl

/-- Orthonormalized second optimal control-variate basis vector
$a_0^* = -\sqrt{n} \Sigma^{-1/2} u_2$. -/
noncomputable def sutvaOrthonormalBasis₀ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (_hn : 2 ≤ n) : Fin n → ℝ :=
  -Real.sqrt (n : ℝ) • (psdInvSqrt (sutvaCovMatrix P W)).mulVec
    (sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by omega⟩)
theorem sutvaOrthonormalBasis₀_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) :
    sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn =
      -Real.sqrt (n : ℝ) • (psdInvSqrt (sutvaCovMatrix P W)).mulVec
        (sortedEigenvector (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by omega⟩) := by rfl

/-- Matrix form $[a_1^*, -a_0^*] = \sqrt{n} \Sigma^{-1/2} [u_1, u_2]$. -/
theorem sutvaBasisMatrix_sutvaOrthonormalBasis_eq (P : Measure Ω) (W : Fin n → Ω → Bool)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (hn : 2 ≤ n) :
    sutvaBasisMatrix (sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn)
      (sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn) =
      sutvaOptBasisMatrix P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn (Real.sqrt (n : ℝ) • 1) := by
  ext i r; fin_cases r <;>
    simp [sutvaBasisMatrix_apply, sutvaOrthonormalBasis₁_def, sutvaOrthonormalBasis₀_def,
      sutvaOptBasisMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_comm]

private lemma orthonormal_regularity_of_quad_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 2 ≤ n) (hW : ∀ i, Measurable (W i))
    (a₁ a₀ : Fin n → ℝ) (h01 : dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₀) = 0)
    (h11 : dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁) = (n : ℝ))
    (h00 : dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) = (n : ℝ)) :
    dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₀) = 0 ∧
      dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁) = (n : ℝ) ∧
      dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) = (n : ℝ) ∧
      (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀ = (n : ℝ) • 1 ∧
      covariance (sutvaBasisCV₁ W a₁) (sutvaBasisCV₀ W a₀) P = 0 ∧
      variance (sutvaBasisCV₁ W a₁) P = (n : ℝ)⁻¹ ∧
      variance (sutvaBasisCV₀ W a₀) P = (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h10 : dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₁) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_sutvaCovMatrix P W).eq, dotProduct_comm, h01]
  have hG : (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀ =
      (n : ℝ) • 1 := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sutvaBasisMatrix_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue]
    · simp only [↓reduceIte, mul_one, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h11
    · simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h01
    · simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h10
    · simp only [↓reduceIte, mul_one, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h00
  exact ⟨h01, h11, h00, hG,
    by rw [covariance_sutvaBasisCV₁_sutvaBasisCV₀_eq (P := P) hW, h01, mul_zero],
    by rw [variance_sutvaBasisCV₁_eq (P := P) hW, h11]; field_simp [hn0],
    by rw [variance_sutvaBasisCV₀_eq (P := P) hW, h00]; field_simp [hn0]⟩

/-- Proposition EC.1 (positive second eigenvalue regime $\lambda_2(M) > 0$):
`sutvaOrthonormalBasis₁` and `sutvaOrthonormalBasis₀` satisfy exact $\Sigma$-orthogonality and
normalization $A^\top \Sigma A = n I_2$, $\mathrm{Var}(\widehat{X}(1)) = 1/n$,
$\mathrm{Var}(\widehat{X}(0)) = 1/n$, and $\mathrm{Cov}(\widehat{X}(1), \widehat{X}(0)) = 0$. -/
theorem sutvaOrthonormalBasis_regularity_of_eigenvalue_pos {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Fin n → Ω → Bool} (hn : 2 ≤ n) (hW : ∀ i, Measurable (W i))
    {μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ}
    (hl₂ : 0 < sortedEigenvalue (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by omega⟩) :
    let a₁ := sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
    let a₀ := sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
    dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₀) = 0 ∧
      dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁) = (n : ℝ) ∧
      dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) = (n : ℝ) ∧
      (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀ = (n : ℝ) • 1 ∧
      covariance (sutvaBasisCV₁ W a₁) (sutvaBasisCV₀ W a₀) P = 0 ∧
      variance (sutvaBasisCV₁ W a₁) P = (n : ℝ)⁻¹ ∧
      variance (sutvaBasisCV₀ W a₀) P = (n : ℝ)⁻¹ := by
  intro a₁ a₀
  have hS := posSemidef_sutvaCovMatrix (P := P) hW
  have hE := isSymm_sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hM := sutvaM_eq_sandwich P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hl₂' : 0 < sortedEigenvalue (psdSqrt (sutvaCovMatrix P W) *
      sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ * psdSqrt (sutvaCovMatrix P W))
      ⟨1, by omega⟩ := hM ▸ hl₂
  have hl₁' : 0 < sortedEigenvalue (psdSqrt (sutvaCovMatrix P W) *
      sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ * psdSqrt (sutvaCovMatrix P W))
      ⟨0, by omega⟩ := hl₂'.trans_le (sortedEigenvalue_antitone
    (isSymm_psdSqrt_mul_mul_psdSqrt _ hE) (Fin.mk_le_mk.mpr zero_le_one))
  have hd01 := dotProduct_psdInvSqrt_sortedEigenvector_of_ne_of_pos hS hE
    (l₁ := (⟨0, by omega⟩ : Fin n)) (l₂ := (⟨1, by omega⟩ : Fin n))
    (by simp [Fin.ext_iff]) hl₂'
  have hd11 := dotProduct_psdInvSqrt_sortedEigenvector_self_of_pos hS hE hl₁'
  have hd00 := dotProduct_psdInvSqrt_sortedEigenvector_self_of_pos hS hE hl₂'
  dsimp only at hd01 hd11 hd00; rw [← hM] at hd01 hd11 hd00
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  refine orthonormal_regularity_of_quad_eq hn hW a₁ a₀ ?_ ?_ ?_
  · dsimp only [a₁, a₀]; rw [sutvaOrthonormalBasis₁_def, sutvaOrthonormalBasis₀_def,
      smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, hd01]; ring
  · dsimp only [a₁]; rw [sutvaOrthonormalBasis₁_def, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, hd11]; simp only [smul_eq_mul]; nlinarith
  · dsimp only [a₀]; rw [sutvaOrthonormalBasis₀_def, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, hd00]; simp only [smul_eq_mul]; nlinarith

/-- Proposition EC.1 (positive-definite $\Sigma$ regime): when $\Sigma \succ 0$, regularity holds
unconditionally without requiring $\lambda_2(M) > 0$. -/
theorem sutvaOrthonormalBasis_regularity_of_posDef {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 2 ≤ n) (hW : ∀ i, Measurable (W i))
    (hpos : (sutvaCovMatrix P W).PosDef) (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    let a₁ := sutvaOrthonormalBasis₁ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
    let a₀ := sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ hn
    dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₀) = 0 ∧
      dotProduct a₁ ((sutvaCovMatrix P W).mulVec a₁) = (n : ℝ) ∧
      dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) = (n : ℝ) ∧
      (sutvaBasisMatrix a₁ a₀)ᵀ * sutvaCovMatrix P W * sutvaBasisMatrix a₁ a₀ = (n : ℝ) • 1 ∧
      covariance (sutvaBasisCV₁ W a₁) (sutvaBasisCV₀ W a₀) P = 0 ∧
      variance (sutvaBasisCV₁ W a₁) P = (n : ℝ)⁻¹ ∧
      variance (sutvaBasisCV₀ W a₀) P = (n : ℝ)⁻¹ := by
  intro a₁ a₀
  let M := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀; have hM := isSymm_sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hquad : ∀ l₁ l₂ : Fin n,
      dotProduct ((psdInvSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M l₁))
        ((sutvaCovMatrix P W).mulVec
          ((psdInvSqrt (sutvaCovMatrix P W)).mulVec (sortedEigenvector M l₂))) =
        if l₁ = l₂ then 1 else 0 := fun l₁ l₂ ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_psdInvSqrt _).eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← psdRangeProj_def, psdRangeProj_eq_one_of_posDef hpos, Matrix.one_mulVec, dotProduct_comm]
    by_cases h : l₁ = l₂
    · subst h; simp only [↓reduceIte]; exact dotProduct_sortedEigenvector_self hM _
    · simp only [h, ↓reduceIte]; exact dotProduct_sortedEigenvector_of_ne hM h
  refine orthonormal_regularity_of_quad_eq hn hW a₁ a₀ ?_ ?_ ?_
  · dsimp only [a₁, a₀]; rw [sutvaOrthonormalBasis₁_def, sutvaOrthonormalBasis₀_def,
      smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, hquad]; simp
  · dsimp only [a₁]; rw [sutvaOrthonormalBasis₁_def,
      smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, hquad]; simp
  · dsimp only [a₀]; rw [sutvaOrthonormalBasis₀_def,
      smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, hquad]; simp

/-- Compiling counterexample to unqualified Proposition EC.1 when $\Sigma$ is singular and
$\lambda_2(M) = 0$: on $n = 2$ paired randomization ($W_0 \sim \mathrm{Bernoulli}(1/2)$,
$W_1 = 1 - W_0$) with non-degenerate i.i.d. Bernoulli potential outcomes, $\lambda_2(M) = 0$ and
$a_0^{*\top} \Sigma a_0^* = 0 \ne 2$. -/
theorem exists_sutvaOrthonormalBasis_quad_ne_natCast_of_eigenvalue_zero :
    ∃ (P : Measure (Fin 1 → Bool)) (_ : IsProbabilityMeasure P)
      (W : Fin 2 → (Fin 1 → Bool) → Bool) (N : Fin 2 → Finset (Fin 2))
      (PY : Measure (Fin 4 → Bool)) (_ : IsProbabilityMeasure PY)
      (Y : Fin 2 → (Fin 4 → Bool) → ℝ × ℝ),
      IsSUTVADesign P W N (1 / 2) 2 0 0 ∧ iIndepFun Y PY ∧
      (∀ i : Fin 2, IdentDistrib (Y i) (Y 0) PY PY) ∧
      0 < variance (fun ωY ↦ (Y 0 ωY).1) PY ∧ 0 < variance (fun ωY ↦ (Y 0 ωY).2) PY ∧
      let μ₁ := ∫ ωY, (Y 0 ωY).1 ∂PY; let μ₀ := ∫ ωY, (Y 0 ωY).2 ∂PY
      let σ₁_sq := variance (fun ωY ↦ (Y 0 ωY).1) PY
      let σ₀_sq := variance (fun ωY ↦ (Y 0 ωY).2) PY
      let σ₁₀ := covariance (fun ωY ↦ (Y 0 ωY).1) (fun ωY ↦ (Y 0 ωY).2) PY
      let a₀ := sutvaOrthonormalBasis₀ P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ (by decide : 2 ≤ 2)
      sortedEigenvalue (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by decide⟩ = 0 ∧
      dotProduct a₀ ((sutvaCovMatrix P W).mulVec a₀) ≠ (2 : ℝ) := by
  let phalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : Measure (Fin 1 → Bool) := bernoulliDesignMeasure (fun _ : Fin 1 ↦ phalf)
  let W : Fin 2 → (Fin 1 → Bool) → Bool := fun i ω ↦ if i = 0 then ω 0 else !ω 0
  let N : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let PY : Measure (Fin 4 → Bool) := bernoulliDesignMeasure (fun _ : Fin 4 ↦ phalf)
  let Y : Fin 2 → (Fin 4 → Bool) → ℝ × ℝ := fun i ωY ↦
    (boolIndicator bernoulliCoord ⟨2 * i.1, by omega⟩ ωY,
      boolIndicator bernoulliCoord ⟨2 * i.1 + 1, by omega⟩ ωY)
  have hW : ∀ i : Fin 2, Measurable (W i) := fun i ↦ by fin_cases i <;> exact Measurable.of_discrete
  have hb0 : boolIndicator W 0 = boolIndicator bernoulliCoord 0 := by
    ext ω; simp [W]
  have hb1 : boolIndicator W 1 = boolNegIndicator bernoulliCoord 0 := by
    ext ω; simp only [W, boolIndicator_apply, boolNegIndicator_apply, bernoulliCoord_apply]
    cases ω 0 <;> simp
  have hpi : ∀ i : Fin 2, sutvaPi P W i = 1 / 2 := by
    intro i; fin_cases i
    · change sutvaPi P W 0 = 1 / 2
      rw [sutvaPi_apply, show {ω : Fin 1 → Bool | W 0 ω = true} = {ω | ω 0 = true} by
          ext ω; simp [W],
        bernoulliDesignMeasure_real_coord_true]
    · change sutvaPi P W 1 = 1 / 2
      rw [sutvaPi_apply, show {ω : Fin 1 → Bool | W 1 ω = true} = {ω | ω 0 = false} by
          ext ω; simp only [W, Set.mem_ofPred_eq]; change (!ω 0 = true) ↔ _; cases ω 0 <;> simp,
        bernoulliDesignMeasure_real_coord_false]; norm_num [phalf]
  have hdep : HasDependencyNeighborhoods P W N :=
    ⟨hW, fun i ↦ Finset.mem_univ i, fun _ _ ↦ by dsimp only [N]; simp,
      fun i ↦ by
        rw [show (fun ω (j : {j : Fin 2 // j ∉ N i}) ↦ W j.1 ω) = fun _ j ↦
          False.elim (j.2 (Finset.mem_univ j.1)) from funext fun _ ↦ funext fun j ↦
            False.elim (j.2 (Finset.mem_univ j.1))]
        exact ProbabilityTheory.indepFun_const_right (μ := P) (W i) _,
      fun i j ↦ by
        rw [show (fun ω (k : {k : Fin 2 // k ∉ N i ∪ N j}) ↦ W k.1 ω) = fun _ k ↦
          False.elim (k.2 (Finset.mem_union_left _ (Finset.mem_univ k.1))) from
            funext fun _ ↦ funext fun k ↦
              False.elim (k.2 (Finset.mem_union_left _ (Finset.mem_univ k.1)))]
        exact ProbabilityTheory.indepFun_const_right (μ := P) (fun ω ↦ (W i ω, W j ω)) _⟩
  have hdes : IsSUTVADesign P W N (1 / 2) 2 0 0 :=
    ⟨by norm_num, le_rfl, zero_lt_one, fun i ↦ by simp [hpi i], fun i ↦ by simp [hpi i]; norm_num,
      by norm_num, le_rfl, zero_lt_one, hdep, fun i ↦ by simp [N]⟩
  have hindY : iIndepFun Y PY := by
    have hind01 : IndepFun (Y 0) (Y 1) PY := by
      have h0 : Y 0 = (fun v : ∀ _ : ({0, 1} : Finset (Fin 4)), Bool ↦
          (if v ⟨0, by decide⟩ then (1 : ℝ) else 0, if v ⟨1, by decide⟩ then (1 : ℝ) else 0)) ∘
          fun a (i : ({0, 1} : Finset (Fin 4))) ↦ bernoulliCoord i.1 a := by
        ext ωY <;> simp [Y, boolIndicator_apply, bernoulliCoord_apply]
      have h1 : Y 1 = (fun v : ∀ _ : ({2, 3} : Finset (Fin 4)), Bool ↦
          (if v ⟨2, by decide⟩ then (1 : ℝ) else 0, if v ⟨3, by decide⟩ then (1 : ℝ) else 0)) ∘
          fun a (i : ({2, 3} : Finset (Fin 4))) ↦ bernoulliCoord i.1 a := by
        ext ωY <;> simp [Y, boolIndicator_apply, bernoulliCoord_apply]
      rw [h0, h1]
      exact ((iIndepFun_bernoulliCoord (fun _ : Fin 4 ↦ phalf)).indepFun_finset {0, 1} {2, 3}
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
          measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ bernoulliMeasure true false phalf) e
      change IdentDistrib (Y 1) (Y 0) PY PY
      rw [show Y 1 = Y 0 ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ Bool) e by
        ext ωY <;> (simp [Y, e]; rfl)]
      exact ⟨(Measurable.of_discrete (f := Y 0 ∘ _)).aemeasurable,
        (Measurable.of_discrete (f := Y 0)).aemeasurable,
        by rw [← Measure.map_map (Measurable.of_discrete) hmp.measurable, hmp.map_eq]⟩
  have hvar : ∀ k : Fin 4, variance (boolIndicator bernoulliCoord k) PY = 1 / 4 := fun k ↦ by
    rw [variance_boolIndicator_eq measurable_bernoulliCoord k]
    dsimp only [PY]; simp [phalf, bernoulliDesignMeasure_real_coord_true]; norm_num
  refine ⟨P, inferInstance, W, N, PY, inferInstance, Y, hdes, hindY, hidentY,
    by change 0 < variance (boolIndicator bernoulliCoord (0 : Fin 4)) PY; rw [hvar 0]; norm_num,
    by change 0 < variance (boolIndicator bernoulliCoord (1 : Fin 4)) PY; rw [hvar 1]; norm_num, ?_⟩
  intro μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ a₀
  let Smat := sutvaCovMatrix P W; let E := sutvaBaselineSecondMoment P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  let M := sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hS : Smat.PosSemidef := posSemidef_sutvaCovMatrix (P := P) hW
  have hv0 : variance (boolIndicator bernoulliCoord (0 : Fin 1)) P = 1 / 4 := by
    rw [variance_boolIndicator_eq measurable_bernoulliCoord 0]
    dsimp only [P]; simp [phalf, bernoulliDesignMeasure_real_coord_true]; norm_num
  have hS00 : Smat 0 0 = 1 / 4 := by
    dsimp only [Smat]; rw [sutvaCovMatrix_apply, hb0,
      covariance_self (measurable_boolIndicator measurable_bernoulliCoord 0).aemeasurable, hv0]
  have hS11 : Smat 1 1 = 1 / 4 := by
    dsimp only [Smat]; rw [sutvaCovMatrix_apply, hb1,
      covariance_boolNegIndicator_self_eq measurable_bernoulliCoord 0,
      covariance_self (measurable_boolIndicator measurable_bernoulliCoord 0).aemeasurable, hv0]
  have hS01 : Smat 0 1 = -1 / 4 := by
    dsimp only [Smat]; rw [sutvaCovMatrix_apply, hb0, hb1,
      covariance_boolIndicator_boolNegIndicator measurable_bernoulliCoord 0,
      covariance_self (measurable_boolIndicator measurable_bernoulliCoord 0).aemeasurable, hv0]
    norm_num
  have hS10 : Smat 1 0 = -1 / 4 := by
    dsimp only [Smat] at hS01 ⊢
    rw [sutvaCovMatrix_apply, covariance_comm, ← sutvaCovMatrix_apply]
    exact hS01
  let v₁ : Fin 2 → ℝ := ![1, 1]; let vm : Fin 2 → ℝ := ![1, -1]
  have hv1_ker : Smat.mulVec v₁ = 0 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hS00, hS01, hS10, hS11, v₁] <;> norm_num
  have hv1_sqrt : (psdSqrt Smat).mulVec v₁ = 0 := by
    have hn0 : dotProduct ((psdSqrt Smat).mulVec v₁) ((psdSqrt Smat).mulVec v₁) = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (isSymm_psdSqrt Smat).eq, Matrix.mulVec_mulVec, psdSqrt_mul_self hS, hv1_ker,
        dotProduct_comm, dotProduct_zero]
    ext i; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_self_nonneg _).mp hn0 i (Finset.mem_univ i))
  have hmemY : ∀ k : Fin 4, MemLp (boolIndicator bernoulliCoord k) 2 PY := fun k ↦
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1 (Filter.Eventually.of_forall
      fun ωY ↦ by simp only [boolIndicator_apply]; split_ifs <;> norm_num)
  have hM_psd : M.PosSemidef := posSemidef_sutvaM P W (variance_nonneg _ PY) (variance_nonneg _ PY)
    (sq_covariance_le_variance_mul_variance (hmemY 0) (hmemY 1))
  have hev1 : sortedEigenvalue M ⟨1, by decide⟩ = 0 := by
    refine le_antisymm ?_ (sortedEigenvalue_nonneg_of_posSemidef hM_psd _)
    by_contra hpos; push Not at hpos
    have hMpos : M.PosDef := posDef_of_forall_le_sortedEigenvalue
      (isSymm_sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) hpos
      fun l ↦ sortedEigenvalue_antitone (isSymm_sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) (Fin.le_last l)
    have hgt := (Matrix.posDef_iff_dotProduct_mulVec.mp hMpos).2 (x := v₁)
      (fun h ↦ by have := congrFun h 0; simp [v₁] at this)
    have hzero : M.mulVec v₁ = 0 := by
      change (sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).mulVec v₁ = 0
      rw [sutvaM_eq_sandwich, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv1_sqrt,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [hzero, dotProduct_zero] at hgt; exact lt_irrefl 0 hgt
  refine ⟨hev1, fun hquad2 ↦ ?_⟩
  have hμ : ∀ k : Fin 4, ∫ ωY, boolIndicator bernoulliCoord k ωY ∂PY = 1 / 2 := fun k ↦ by
    rw [integral_boolIndicator_eq_measureReal measurable_bernoulliCoord k]
    simp [PY, phalf, bernoulliDesignMeasure_real_coord_true]
  have hμ1 : μ₁ = 1 / 2 := by
    change ∫ ωY, boolIndicator bernoulliCoord (0 : Fin 4) ωY ∂PY = 1 / 2; exact hμ 0
  have hμ0 : μ₀ = 1 / 2 := by
    change ∫ ωY, boolIndicator bernoulliCoord (1 : Fin 4) ωY ∂PY = 1 / 2; exact hμ 1
  have hσ1 : σ₁_sq = 1 / 4 := by
    change variance (boolIndicator bernoulliCoord (0 : Fin 4)) PY = 1 / 4; exact hvar 0
  have hσ0 : σ₀_sq = 1 / 4 := by
    change variance (boolIndicator bernoulliCoord (1 : Fin 4)) PY = 1 / 4; exact hvar 1
  have hσ10 : σ₁₀ = 0 := by
    change covariance (boolIndicator bernoulliCoord (0 : Fin 4))
      (boolIndicator bernoulliCoord (1 : Fin 4)) PY = 0
    simpa [covMatrixOfRV_apply, PY] using congrArg (fun Q ↦ Q (0 : Fin 4) (1 : Fin 4))
      (covMatrixOfRV_bernoulliDesignMeasure (fun _ : Fin 4 ↦ phalf))
  let u₁ := sortedEigenvector M ⟨1, by decide⟩
  have hu₁_proj : dotProduct u₁ ((psdRangeProj Smat).mulVec u₁) = 1 := by
    have h2 : dotProduct a₀ (Smat.mulVec a₀) =
        (2 : ℝ) * dotProduct u₁ ((psdRangeProj Smat).mulVec u₁) := by
      dsimp only [a₀, Smat, u₁, M]
      rw [sutvaOrthonormalBasis₀_def, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
        dotProduct_comm ((psdInvSqrt _).mulVec _), Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, (isSymm_psdInvSqrt _).eq,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← psdRangeProj_def, dotProduct_comm]
      simp only [Nat.cast_ofNat, smul_eq_mul]
      rw [show -Real.sqrt 2 * (-Real.sqrt 2 * dotProduct u₁ ((psdRangeProj Smat).mulVec u₁)) =
        (Real.sqrt 2 * Real.sqrt 2) * dotProduct u₁ ((psdRangeProj Smat).mulVec u₁) by ring,
        Real.mul_self_sqrt zero_le_two]
    linarith [hquad2]
  have hv1_proj : (psdRangeProj Smat).mulVec v₁ = 0 := by
    rw [psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hS, ← Matrix.mulVec_mulVec, hv1_sqrt,
      Matrix.mulVec_zero]
  have hvm_eig : Smat.mulVec vm = (1 / 2 : ℝ) • vm := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hS00, hS01, hS10, hS11, vm] <;> norm_num
  have hvm_proj : (psdRangeProj Smat).mulVec vm = vm :=
    psdRangeProj_mulVec_of_mem_range hS
      ⟨(2 : ℝ) • vm, by rw [Matrix.mulVec_smul, hvm_eig, smul_smul]; norm_num⟩
  have hu₁_proj_vec : (psdRangeProj Smat).mulVec u₁ = ((u₁ 0 - u₁ 1) / 2) • vm := by
    conv_lhs => rw [show u₁ = ((u₁ 0 + u₁ 1) / 2) • v₁ + ((u₁ 0 - u₁ 1) / 2) • vm by
      ext i; fin_cases i <;> simp [v₁, vm] <;> ring]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv1_proj, hvm_proj,
      smul_zero, zero_add]
  have hu₁_diff : (u₁ 0 - u₁ 1) ^ 2 = 2 := by
    have h1 := hu₁_proj; rw [hu₁_proj_vec, dotProduct_smul, smul_eq_mul,
      show dotProduct u₁ vm = u₁ 0 - u₁ 1 by simp [dotProduct, Fin.sum_univ_two, vm]; ring] at h1
    linarith
  have hu₁_unit : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
    simpa [u₁, dotProduct, Fin.sum_univ_two, sq] using
      dotProduct_sortedEigenvector_self (isSymm_sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by decide⟩
  have hu₁_eq : u₁ = ((u₁ 0 - u₁ 1) / 2) • vm := by
    ext i; fin_cases i <;> simp [vm] <;> nlinarith
  let z := (psdSqrt Smat).mulVec u₁
  have hzz : z 0 ^ 2 + z 1 ^ 2 = 1 / 2 := by
    have h1 : dotProduct z z = 1 / 2 := by
      rw [show dotProduct z z = dotProduct u₁ (Smat.mulVec u₁) by
        dsimp only [z]; rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          (isSymm_psdSqrt Smat).eq, Matrix.mulVec_mulVec, psdSqrt_mul_self hS, dotProduct_comm]]
      conv_lhs => rw [hu₁_eq]
      rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, hvm_eig, dotProduct_smul,
        show dotProduct vm vm = 2 by simp [dotProduct, Fin.sum_univ_two, vm]; norm_num]
      simp only [smul_eq_mul]; nlinarith
    simpa [dotProduct, Fin.sum_univ_two, sq] using h1
  have hzEz : dotProduct z (E.mulVec z) = 0 := by
    rw [show dotProduct z (E.mulVec z) = dotProduct u₁ (M.mulVec u₁) by
      dsimp only [z, M, Smat, E]; rw [dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, (isSymm_psdSqrt _).eq, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← sutvaM_eq_sandwich, dotProduct_comm],
      mulVec_sortedEigenvector (isSymm_sutvaM P W μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) ⟨1, by decide⟩,
      hev1, zero_smul, dotProduct_zero]
  have hE : E 0 0 = 6 ∧ E 1 1 = 6 ∧ E 0 1 = 4 ∧ E 1 0 = 4 := by
    have hp1 := inv_sutvaPi₁ (P := P) (W := W) (fun i ↦ by rw [hpi i]; norm_num)
    have hp0 := inv_sutvaPi₀ (P := P) (W := W) (fun i ↦ by rw [hpi i]; norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      simp only [E, sutvaBaselineSecondMoment_def, hp1, hp0, Matrix.add_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, sutvaCrossMoment_apply, Fin.sum_univ_two, hpi, hμ1, hμ0, hσ1, hσ0,
        hσ10]
      norm_num)
  have hquadE : dotProduct z (E.mulVec z) = 6 * z 0 ^ 2 + 8 * z 0 * z 1 + 6 * z 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2]; ring
  nlinarith [sq_nonneg (z 0 + z 1)]

end OrthonormalOptimalBases

end Papers.arxiv_2608_15333
