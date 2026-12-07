module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani and Enrique Zuazua,
   "HYCO: A Formalism for Hybrid-Cooperative PDE Modelling", arXiv:2602.23859 (2026-05-12),
   https://arxiv.org/abs/2602.23859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, PDE models, and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23859.Formulation
public import Papers.arxiv_2602_23859.GrayScott
public import Papers.arxiv_2602_23859.Helmholtz
public import Papers.arxiv_2602_23859.HelmholtzFEM

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Moments.Variance

/-!
# Ghost-Point Stochastic Interaction Estimators and End-to-End HYCO PDE Couplings

This module formalizes the stochastic ghost-point approximation of the Hybrid-Cooperative Learning
(HYCO) interaction loss and establishes end-to-end cooperative game couplings for both PDE
benchmarks from Liverani and Zuazua (`arXiv:2602.23859`, `2026-05-12`):

1. **Ghost-point stochastic interaction estimator**: the Monte Carlo estimator
   `ghostIntEstimator` approximating `intLoss` from `H` auxiliary evaluation points in `Ω`,
   its exact unbiasedness (`integral_ghostIntEstimator_eq`) under uniform sampling
   `ProbabilityTheory.cond μ Ω`, its exact `O(1 / H)` variance identity
   (`variance_ghostIntEstimator_eq`) under pairwise independence via
   `TauCeti.Probability.variance_weighted_coordinate_sum`, its Chebyshev `O(1 / H)` tail
   concentration bound (`measureReal_abs_ghostIntEstimator_sub_ge_le`), the canonical product
   sampling measure `ghostSampleMeasure`, and a concrete non-degenerate i.i.d. witness on
   `[0, 1]` with strictly positive variance (`exists_iid_ghostIntEstimator_witness`).
2. **Gray-Scott reaction-diffusion HYCO coupling**: the `[3, 128, 128, 128, 128, 2]` ReLU
   synthetic space-time predictor `grayScottSynPred`, continuity and `IntegrableOn` on the
   space-time cylinder `grayScottDomain ×ˢ Set.Icc 0 grayScottHorizon`, piecewise-constant
   space-time lift `grayScottFDField` of the `64 × 64` periodic finite-difference rollout
   `grayScottFDPhysical` alongside continuous solution pairs `grayScottPairField`, and exact
   potential-game, Fubini time-slice, and `H = 1000` ghost-point unbiasedness and variance
   identities (`integral_ghostIntEstimator_grayScottFD`,
   `variance_ghostIntEstimator_grayScottFD`).
3. **Heterogeneous Helmholtz HYCO coupling**: building on the `m × m` bilinear `Q₁` FEM solver
   `helmholtzQ1FEMPhy` and pure `ReluResNet` expressivity theorems in
   `Papers.arxiv_2602_23859.HelmholtzFEM` (`helmholtz_general_consensus_nash_and_minOn`,
   `exists_paperHelmholtzResNet_q2_sensor_fit`, `exists_reluResNet_eps_consensus_helmholtzQ1FEM`),
   we also provide the 1-mode Dirichlet Galerkin specialization `helmholtzGalerkinPhy` on
   `span {helmholtzRefU}`, exact zero-loss consensus theorems
   (`helmholtz_consensus_nash_and_minOn`), strict positivity at `zeroPaperHelmholtzResNet`,
   peer-to-peer `β = 0` and `α = 0` regimes, and `H = 200` ghost-point unbiasedness, variance, and
   Chebyshev concentration for both `helmholtzGalerkinPhy` and the `m × m` `Q₁` FEM solver
   `helmholtzQ1FEMPhy m` on `helmholtzDomain = [-π, π]²`.

## Main declarations

- **Ghost-point estimator and concentration**:
  `Papers.arxiv_2602_23859.ghostIntEstimator`, `Papers.arxiv_2602_23859.ghostIntEstimator_nonneg`,
  `Papers.arxiv_2602_23859.ghostIntEstimator_eq_zero_of_isEmpty`,
  `Papers.arxiv_2602_23859.integral_ghostIntEstimator_eq`,
  `Papers.arxiv_2602_23859.variance_ghostIntEstimator_eq`,
  `Papers.arxiv_2602_23859.measureReal_abs_ghostIntEstimator_sub_ge_le`,
  `Papers.arxiv_2602_23859.ghostSampleMeasure`,
  `Papers.arxiv_2602_23859.iid_ghostIntEstimator_unbiased_variance_chebyshev`,
  `Papers.arxiv_2602_23859.exists_iid_ghostIntEstimator_witness`.
- **Gray-Scott HYCO coupling**:
  `Papers.arxiv_2602_23859.grayScottGhostCount`, `Papers.arxiv_2602_23859.GrayScottSynNet`,
  `Papers.arxiv_2602_23859.grayScottSynPred`, `Papers.arxiv_2602_23859.continuous_grayScottSynPred`,
  `Papers.arxiv_2602_23859.integrableOn_norm_sq_grayScottSynPred`,
  `Papers.arxiv_2602_23859.grayScottPairField`, `Papers.arxiv_2602_23859.grayScottFDField`,
  `Papers.arxiv_2602_23859.grayScottFDField_gridPoint`,
  `Papers.arxiv_2602_23859.grayScottTimeIntLoss`, `Papers.arxiv_2602_23859.grayScottPlayerCost`,
  `Papers.arxiv_2602_23859.isExactPotential_neg_grayScottPlayerCost`,
  `Papers.arxiv_2602_23859.integral_ghostIntEstimator_grayScottFD`,
  `Papers.arxiv_2602_23859.variance_ghostIntEstimator_grayScottFD`,
  `Papers.arxiv_2602_23859.integral_ghostIntEstimator_grayScottPair`.
- **Helmholtz HYCO coupling**:
  `Papers.arxiv_2602_23859.helmholtzGhostCount`, `Papers.arxiv_2602_23859.helmholtzGalerkinDenom`,
  `Papers.arxiv_2602_23859.pi_sq_le_helmholtzGalerkinDenom`,
  `Papers.arxiv_2602_23859.helmholtzGalerkinCoeff`, `Papers.arxiv_2602_23859.helmholtzGalerkinPhy`,
  `Papers.arxiv_2602_23859.helmholtzGalerkinCoeff_paperHelmholtzParams`,
  `Papers.arxiv_2602_23859.helmholtzGalerkinPhy_paperHelmholtzParams`,
  `Papers.arxiv_2602_23859.helmholtzPhyLossMSE`, `Papers.arxiv_2602_23859.helmholtzSynLossMSE`,
  `Papers.arxiv_2602_23859.helmholtzIntLoss`, `Papers.arxiv_2602_23859.helmholtzTotalLoss`,
  `helmholtzPlayerOneLoss`, `helmholtzPlayerTwoLoss`,
  `Papers.arxiv_2602_23859.helmholtzPlayerCost`,
  `Papers.arxiv_2602_23859.isExactPotential_neg_helmholtzPlayerCost`,
  `Papers.arxiv_2602_23859.helmholtz_consensus_nash_and_minOn`,
  `Papers.arxiv_2602_23859.helmholtzTotalLoss_pos_zeroPaperHelmholtzResNet`,
  `Papers.arxiv_2602_23859.integral_ghostIntEstimator_helmholtz`,
  `Papers.arxiv_2602_23859.variance_ghostIntEstimator_helmholtz`,
  `Papers.arxiv_2602_23859.measureReal_abs_ghostIntEstimator_helmholtz_le`,
  `Papers.arxiv_2602_23859.integral_ghostIntEstimator_helmholtzQ1`,
  `Papers.arxiv_2602_23859.variance_ghostIntEstimator_helmholtzQ1`,
  `Papers.arxiv_2602_23859.measureReal_abs_ghostIntEstimator_helmholtzQ1_le`.

## Source correspondence

From `MAIN.tex` (`arXiv:2602.23859`):

- Section 2.3 (lines 225–236): `ghostIntEstimator`,
  `ghostIntEstimator_nonneg`, `ghostIntEstimator_eq_zero_of_isEmpty`,
  `integral_ghostIntEstimator_eq`, `variance_ghostIntEstimator_eq`,
  `measureReal_abs_ghostIntEstimator_sub_ge_le`, `ghostSampleMeasure`,
  `iid_ghostIntEstimator_unbiased_variance_chebyshev`, `exists_iid_ghostIntEstimator_witness`.
- Section 4.1, Eq. (4.1) (lines 269–308): `grayScottGhostCount`, `GrayScottSynNet`,
  `grayScottSynPred`, `continuous_grayScottSynPred`, `integrableOn_norm_sq_grayScottSynPred`,
  `grayScottPairField`, `grayScottFDField`, `grayScottFDField_gridPoint`, `grayScottTimeIntLoss`,
  `grayScottPlayerCost`, `isExactPotential_neg_grayScottPlayerCost`,
  `integral_ghostIntEstimator_grayScottFD`, `variance_ghostIntEstimator_grayScottFD`,
  `integral_ghostIntEstimator_grayScottPair`.
- Section 4.2, Eq. (4.2) (lines 364–420): `helmholtzGhostCount`,
  `helmholtzGalerkinDenom`, `pi_sq_le_helmholtzGalerkinDenom`, `helmholtzGalerkinCoeff`,
  `helmholtzGalerkinPhy`, `helmholtzGalerkinCoeff_paperHelmholtzParams`,
  `helmholtzGalerkinPhy_paperHelmholtzParams`, `helmholtzPhyLossMSE`, `helmholtzSynLossMSE`,
  `helmholtzIntLoss`, `helmholtzTotalLoss`, `helmholtzPlayerOneLoss`, `helmholtzPlayerTwoLoss`,
  `helmholtzPlayerCost`, `isExactPotential_neg_helmholtzPlayerCost`,
  `helmholtz_consensus_nash_and_minOn`, `helmholtzTotalLoss_pos_zeroPaperHelmholtzResNet`,
  `helmholtzPlayerOneLoss_zero_beta`, `helmholtzPlayerTwoLoss_zero_alpha`,
  `integral_ghostIntEstimator_helmholtz`, `variance_ghostIntEstimator_helmholtz`,
  `measureReal_abs_ghostIntEstimator_helmholtz_le`,
  `integral_ghostIntEstimator_helmholtzQ1`, `variance_ghostIntEstimator_helmholtzQ1`,
  `measureReal_abs_ghostIntEstimator_helmholtzQ1_le`.
-/

public section

namespace Papers.arxiv_2602_23859

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### 1. Ghost-Point Stochastic Interaction Estimator -/

section GhostPointEstimator

section EstimatorAPI

variable {X Y P S : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]

/-- Monte Carlo ghost-point interaction estimator approximating `intLoss` via `H` auxiliary points
sampled from `Ω`: `(μ.real Ω / H) * ∑ h : Fin H, ‖uSyn Θ (pts h) - uPhy Λ (pts h)‖ ^ 2`.
When `H = 0` (`IsEmpty (Fin H)`), both real division by `(0 : ℝ)` and the empty sum evaluate to
`0`; when `μ Ω = ⊤`, `μ.real Ω` totalizes to `0`. -/
noncomputable def ghostIntEstimator (μ : Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (H : ℕ) (Θ : S) (Λ : P) (pts : Fin H → X) : ℝ :=
  (μ.real Ω / (H : ℝ)) * ∑ h : Fin H, ‖uSyn Θ (pts h) - uPhy Λ (pts h)‖ ^ 2

lemma ghostIntEstimator_def (μ : Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (H : ℕ) (Θ : S) (Λ : P) (pts : Fin H → X) :
    ghostIntEstimator μ Ω uPhy uSyn H Θ Λ pts =
      (μ.real Ω / (H : ℝ)) * ∑ h : Fin H, ‖uSyn Θ (pts h) - uPhy Λ (pts h)‖ ^ 2 := by rfl

@[simp, grind =] lemma ghostIntEstimator_apply (μ : Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (H : ℕ) (Θ : S) (Λ : P) (pts : Fin H → X) :
    ghostIntEstimator μ Ω uPhy uSyn H Θ Λ pts =
      (μ.real Ω / (H : ℝ)) * ∑ h : Fin H, ‖uSyn Θ (pts h) - uPhy Λ (pts h)‖ ^ 2 := by rfl

/-- `ghostIntEstimator` is nonnegative for every configuration of ghost points. -/
theorem ghostIntEstimator_nonneg (μ : Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (H : ℕ) (Θ : S) (Λ : P) (pts : Fin H → X) :
    0 ≤ ghostIntEstimator μ Ω uPhy uSyn H Θ Λ pts :=
  mul_nonneg (div_nonneg measureReal_nonneg (Nat.cast_nonneg H))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Totalization of `ghostIntEstimator` when `Fin H` is empty (`H = 0`): the estimator vanishes. -/
theorem ghostIntEstimator_eq_zero_of_isEmpty (μ : Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (H : ℕ) [IsEmpty (Fin H)] (Θ : S) (Λ : P)
    (pts : Fin H → X) : ghostIntEstimator μ Ω uPhy uSyn H Θ Λ pts = 0 := by
  simp [ghostIntEstimator_apply]

/-- At `H = 0`, `ghostIntEstimator` evaluates to `0`. -/
theorem ghostIntEstimator_zero (μ : Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (Θ : S) (Λ : P) (pts : Fin 0 → X) :
    ghostIntEstimator μ Ω uPhy uSyn 0 Θ Λ pts = 0 :=
  ghostIntEstimator_eq_zero_of_isEmpty μ Ω uPhy uSyn 0 Θ Λ pts

end EstimatorAPI

section UnbiasedVarianceChebyshev

variable {X Y P S Ω_prob : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  [MeasurableSpace Ω_prob]

private lemma integrable_cond_of_integrableOn {μ : Measure X} {Ω : Set X} (hΩ₀ : 0 < μ Ω)
    {g : X → ℝ} (hg : IntegrableOn g Ω μ) : Integrable g (ProbabilityTheory.cond μ Ω) := by
  rw [ProbabilityTheory.cond]
  exact hg.smul_measure (ENNReal.inv_ne_top.mpr hΩ₀.ne')

private lemma integrableOn_of_memLp_cond {μ : Measure X} {Ω : Set X}
    (hΩ₀ : 0 < μ Ω) (hΩ_top : μ Ω ≠ ⊤) {g : X → ℝ}
    (hLp : MemLp g 2 (ProbabilityTheory.cond μ Ω)) : IntegrableOn g Ω μ := by
  have hsmul : (μ Ω) • ProbabilityTheory.cond μ Ω = μ.restrict Ω := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hΩ₀.ne' hΩ_top, one_smul]
  rw [IntegrableOn, ← hsmul]
  exact (hLp.integrable one_le_two).smul_measure hΩ_top

/-- **Exact Unbiasedness of the Ghost-Point Estimator**: when `H ≥ 1` (`[NeZero H]`),
`0 < μ Ω < ⊤`, the squared discrepancy is integrable on `Ω`, and each ghost point `X_rv h` has
uniform law `ProbabilityTheory.cond μ Ω` under `ν`, the expectation of `ghostIntEstimator` equals
`intLoss μ Ω uPhy uSyn Θ Λ` identically. -/
theorem integral_ghostIntEstimator_eq {μ : Measure X} {Ω : Set X}
    {uPhy : P → X → Y} {uSyn : S → X → Y} {H : ℕ} [NeZero H] {Θ : S} {Λ : P}
    {ν : Measure Ω_prob} {X_rv : Fin H → Ω_prob → X} (hΩ₀ : 0 < μ Ω) (hΩ_top : μ Ω ≠ ⊤)
    (hint : IntegrableOn (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) Ω μ)
    (hlaw : ∀ h : Fin H, HasLaw (X_rv h) (ProbabilityTheory.cond μ Ω) ν) :
    ∫ ω, ghostIntEstimator μ Ω uPhy uSyn H Θ Λ (fun h ↦ X_rv h ω) ∂ν =
      intLoss μ Ω uPhy uSyn Θ Λ := by
  let g : X → ℝ := fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2
  have hg_cond : Integrable g (ProbabilityTheory.cond μ Ω) :=
    integrable_cond_of_integrableOn hΩ₀ hint
  have hg_rv : ∀ h : Fin H, Integrable (fun ω ↦ g (X_rv h ω)) ν :=
    fun h ↦ (hlaw h).integrable_fun_comp hg_cond
  have hmean : ∀ h : Fin H,
      ∫ ω, g (X_rv h ω) ∂ν = (μ.real Ω)⁻¹ * intLoss μ Ω uPhy uSyn Θ Λ := fun h ↦ by
    have hcomp := (hlaw h).integral_comp hg_cond.aestronglyMeasurable
    change ∫ ω, g (X_rv h ω) ∂ν = _ at hcomp
    rw [hcomp, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, intLoss_apply]
  have hreal_ne : μ.real Ω ≠ 0 := (ENNReal.toReal_pos hΩ₀.ne' hΩ_top).ne'
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  simp only [ghostIntEstimator_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun h _ ↦ hg_rv h]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hreal_ne, hH_ne]

/-- **Exact `O(1 / H)` Variance of the Ghost-Point Estimator**: for `H ≥ 1` (`[NeZero H]`) and
`0 < μ Ω < ⊤`, when the ghost points `X_rv` are pairwise independent under `ν` with common law
`ProbabilityTheory.cond μ Ω` and the squared discrepancy is in `L²(ProbabilityTheory.cond μ Ω)`,
the variance of `ghostIntEstimator` equals
`(μ.real Ω ^ 2 / H) * Var(‖uSyn Θ - uPhy Λ‖²; μ[|Ω])`. -/
theorem variance_ghostIntEstimator_eq {μ : Measure X} {Ω : Set X}
    {uPhy : P → X → Y} {uSyn : S → X → Y} {H : ℕ} [NeZero H] {Θ : S} {Λ : P}
    {ν : Measure Ω_prob} {X_rv : Fin H → Ω_prob → X}
    (_hΩ₀ : 0 < μ Ω) (_hΩ_top : μ Ω ≠ ⊤)
    (hlaw : ∀ h : Fin H, HasLaw (X_rv h) (ProbabilityTheory.cond μ Ω) ν)
    (hindep : Pairwise fun h₁ h₂ : Fin H ↦ IndepFun (X_rv h₁) (X_rv h₂) ν)
    (hLp : MemLp (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) 2 (ProbabilityTheory.cond μ Ω)) :
    variance (fun ω ↦ ghostIntEstimator μ Ω uPhy uSyn H Θ Λ (fun h ↦ X_rv h ω)) ν =
      (μ.real Ω ^ 2 / (H : ℝ)) *
        variance (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) (ProbabilityTheory.cond μ Ω) := by
  let g : X → ℝ := fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2
  let a : Fin H → ℝ := fun _ ↦ μ.real Ω / (H : ℝ)
  have hfun : (fun ω ↦ ghostIntEstimator μ Ω uPhy uSyn H Θ Λ (fun h ↦ X_rv h ω)) =
      fun ω ↦ ∑ h : Fin H, a h * g (X_rv h ω) := by
    ext ω; simp only [ghostIntEstimator_apply, a, g, Finset.mul_sum]
  have hY_Lp : ∀ h : Fin H, MemLp (fun ω ↦ g (X_rv h ω)) 2 ν :=
    fun h ↦ (hlaw h).memLp_fun_comp hLp
  have hY_indep : Pairwise fun h₁ h₂ : Fin H ↦
      IndepFun (fun ω ↦ g (X_rv h₁ ω)) (fun ω ↦ g (X_rv h₂ ω)) ν := fun h₁ h₂ hne ↦
    show (g ∘ X_rv h₁) ⟂ᵢ[ν] (g ∘ X_rv h₂) from
      (hindep hne).comp₀ (hlaw h₁).aemeasurable (hlaw h₂).aemeasurable
        ((hlaw h₁).map_eq.symm ▸ hLp.aemeasurable) ((hlaw h₂).map_eq.symm ▸ hLp.aemeasurable)
  have hvar_each : ∀ h : Fin H,
      variance (fun ω ↦ g (X_rv h ω)) ν = variance g (ProbabilityTheory.cond μ Ω) := fun h ↦ by
    have hm := variance_map (X := g) ((hlaw h).map_eq.symm ▸ hLp.aemeasurable)
      (hlaw h).aemeasurable
    rw [(hlaw h).map_eq] at hm; exact hm.symm
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  rw [hfun, TauCeti.Probability.variance_weighted_coordinate_sum a hY_Lp hY_indep]
  simp_rw [hvar_each, a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hH_ne]; rfl

/-- **Chebyshev `O(1 / H)` Concentration for the Ghost-Point Estimator**: for `H ≥ 1`
(`[NeZero H]`), `0 < μ Ω < ⊤`, pairwise independent uniform ghost points `X_rv`, square-integrable
discrepancy in `L²(ProbabilityTheory.cond μ Ω)`, and every tolerance `δ > 0`, the tail probability
of a deviation at least `δ` from `intLoss` is bounded by `(μ.real Ω ^ 2 * Var) / (H * δ ^ 2)`. -/
theorem measureReal_abs_ghostIntEstimator_sub_ge_le {μ : Measure X} {Ω : Set X}
    {uPhy : P → X → Y} {uSyn : S → X → Y} {H : ℕ} [NeZero H] {Θ : S} {Λ : P}
    {ν : Measure Ω_prob} {X_rv : Fin H → Ω_prob → X} (hΩ₀ : 0 < μ Ω) (hΩ_top : μ Ω ≠ ⊤)
    (hlaw : ∀ h : Fin H, HasLaw (X_rv h) (ProbabilityTheory.cond μ Ω) ν)
    (hindep : Pairwise fun h₁ h₂ : Fin H ↦ IndepFun (X_rv h₁) (X_rv h₂) ν)
    (hLp : MemLp (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) 2 (ProbabilityTheory.cond μ Ω))
    {δ : ℝ} (hδ : 0 < δ) :
    ν.real {ω | δ ≤ |ghostIntEstimator μ Ω uPhy uSyn H Θ Λ (fun h ↦ X_rv h ω) -
        intLoss μ Ω uPhy uSyn Θ Λ|} ≤
      (μ.real Ω ^ 2 *
          variance (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) (ProbabilityTheory.cond μ Ω)) /
        ((H : ℝ) * δ ^ 2) := by
  have hprob_cond : IsProbabilityMeasure (ProbabilityTheory.cond μ Ω) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hΩ₀.ne' hΩ_top
  have hprob_ν : IsProbabilityMeasure ν := (hlaw 0).isProbabilityMeasure_iff.mpr hprob_cond
  have hfin_ν : IsFiniteMeasure ν := ⟨by rw [hprob_ν.measure_univ]; exact ENNReal.one_lt_top⟩
  let Z : Ω_prob → ℝ := fun ω ↦ ghostIntEstimator μ Ω uPhy uSyn H Θ Λ (fun h ↦ X_rv h ω)
  have hZ_Lp : MemLp Z 2 ν := by
    have hsum : MemLp (fun ω ↦ ∑ h : Fin H, ‖uSyn Θ (X_rv h ω) - uPhy Λ (X_rv h ω)‖ ^ 2) 2 ν := by
      convert memLp_finsetSum' (Finset.univ : Finset (Fin H))
        (fun h _ ↦ (hlaw h).memLp_fun_comp hLp) using 1
      ext ω; simp only [Finset.sum_apply]
    exact hsum.const_mul (μ.real Ω / (H : ℝ))
  have hmean : ∫ ω, Z ω ∂ν = intLoss μ Ω uPhy uSyn Θ Λ :=
    integral_ghostIntEstimator_eq hΩ₀ hΩ_top (integrableOn_of_memLp_cond hΩ₀ hΩ_top hLp) hlaw
  have hcheb : ν {ω | δ ≤ |Z ω - ∫ ω', Z ω' ∂ν|} ≤ ENNReal.ofReal (variance Z ν / δ ^ 2) :=
    @meas_ge_le_variance_div_sq _ _ ν hfin_ν Z hZ_Lp δ hδ
  have hreal_le : ν.real {ω | δ ≤ |Z ω - ∫ ω', Z ω' ∂ν|} ≤ variance Z ν / δ ^ 2 := by
    rw [measureReal_def]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Z ν) (sq_nonneg δ))] at h1
  rw [← hmean]
  exact hreal_le.trans_eq (by rw [variance_ghostIntEstimator_eq hΩ₀ hΩ_top hlaw hindep hLp]; ring)

end UnbiasedVarianceChebyshev

section ProductSampleSpace

/-- Canonical i.i.d. ghost-point product probability measure `(μ[|Ω])^⊗H` on `Fin H → X`. -/
noncomputable def ghostSampleMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Ω : Set X) (H : ℕ) : Measure (Fin H → X) :=
  Measure.pi fun _ : Fin H ↦ ProbabilityTheory.cond μ Ω

lemma ghostSampleMeasure_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Ω : Set X) (H : ℕ) :
    ghostSampleMeasure μ Ω H = Measure.pi fun _ : Fin H ↦ ProbabilityTheory.cond μ Ω := by rfl

/-- When `0 < μ Ω < ⊤`, `ghostSampleMeasure μ Ω H` is a probability measure on `Fin H → X`. -/
theorem isProbabilityMeasure_ghostSampleMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Ω : Set X} (hΩ₀ : 0 < μ Ω) (hΩ_top : μ Ω ≠ ⊤) (H : ℕ) :
    IsProbabilityMeasure (ghostSampleMeasure μ Ω H) := by
  have hprob : ∀ _ : Fin H, IsProbabilityMeasure (ProbabilityTheory.cond μ Ω) :=
    fun _ ↦ ProbabilityTheory.cond_isProbabilityMeasure_of_finite hΩ₀.ne' hΩ_top
  rw [ghostSampleMeasure_def]
  exact @Measure.pi.instIsProbabilityMeasure (Fin H) _ _ _ _ hprob

/-- Each coordinate projection `ω ↦ ω h` on `ghostSampleMeasure μ Ω H` has law
`ProbabilityTheory.cond μ Ω` whenever `0 < μ Ω < ⊤`. -/
theorem hasLaw_eval_ghostSampleMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Ω : Set X} (hΩ₀ : 0 < μ Ω) (hΩ_top : μ Ω ≠ ⊤) (H : ℕ) (h : Fin H) :
    HasLaw (fun ω : Fin H → X ↦ ω h) (ProbabilityTheory.cond μ Ω) (ghostSampleMeasure μ Ω H) := by
  have hprob := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hΩ₀.ne' hΩ_top
  rw [ghostSampleMeasure_def]
  refine MeasurePreserving.hasLaw ⟨measurable_pi_apply h, ?_⟩
  rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ hprob.measure_univ), one_smul]

/-- Coordinate projections `ω ↦ ω h` are pairwise independent under `ghostSampleMeasure μ Ω H`
whenever `0 < μ Ω < ⊤`. -/
theorem pairwise_indepFun_eval_ghostSampleMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Ω : Set X} (hΩ₀ : 0 < μ Ω) (hΩ_top : μ Ω ≠ ⊤) (H : ℕ) :
    Pairwise fun h₁ h₂ : Fin H ↦
      IndepFun (fun ω : Fin H → X ↦ ω h₁) (fun ω : Fin H → X ↦ ω h₂)
        (ghostSampleMeasure μ Ω H) := by
  have hprob : ∀ _ : Fin H, IsProbabilityMeasure (ProbabilityTheory.cond μ Ω) :=
    fun _ ↦ ProbabilityTheory.cond_isProbabilityMeasure_of_finite hΩ₀.ne' hΩ_top
  intro h₁ h₂ hne
  rw [ghostSampleMeasure_def]
  have hi := @iIndepFun_pi (Fin H) _ (fun _ ↦ X) _ (fun _ ↦ ProbabilityTheory.cond μ Ω) hprob
    (fun _ ↦ X) _ (fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  exact hi.indepFun hne

/-- Joint i.i.d. unbiasedness, variance scaling, and Chebyshev concentration of
`ghostIntEstimator` on the canonical product sample space `ghostSampleMeasure μ Ω H`. -/
theorem iid_ghostIntEstimator_unbiased_variance_chebyshev {X Y P S : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] {μ : Measure X} {Ω : Set X}
    (uPhy : P → X → Y) (uSyn : S → X → Y) (H : ℕ) [NeZero H] (Θ : S) (Λ : P)
    (hΩ₀ : 0 < μ Ω) (hΩ_top : μ Ω ≠ ⊤)
    (hLp : MemLp (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) 2 (ProbabilityTheory.cond μ Ω)) :
    (∫ pts, ghostIntEstimator μ Ω uPhy uSyn H Θ Λ pts ∂ghostSampleMeasure μ Ω H =
        intLoss μ Ω uPhy uSyn Θ Λ) ∧
      (variance (ghostIntEstimator μ Ω uPhy uSyn H Θ Λ) (ghostSampleMeasure μ Ω H) =
        (μ.real Ω ^ 2 / (H : ℝ)) *
          variance (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) (ProbabilityTheory.cond μ Ω)) ∧
      (∀ δ > 0,
        (ghostSampleMeasure μ Ω H).real
            {pts | δ ≤ |ghostIntEstimator μ Ω uPhy uSyn H Θ Λ pts -
              intLoss μ Ω uPhy uSyn Θ Λ|} ≤
          (μ.real Ω ^ 2 *
              variance (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) (ProbabilityTheory.cond μ Ω)) /
            ((H : ℝ) * δ ^ 2)) := by
  have hlaw := hasLaw_eval_ghostSampleMeasure hΩ₀ hΩ_top H
  have hindep := pairwise_indepFun_eval_ghostSampleMeasure hΩ₀ hΩ_top H
  exact ⟨integral_ghostIntEstimator_eq hΩ₀ hΩ_top (integrableOn_of_memLp_cond hΩ₀ hΩ_top hLp) hlaw,
    variance_ghostIntEstimator_eq hΩ₀ hΩ_top hlaw hindep hLp,
    fun _ hδ ↦ measureReal_abs_ghostIntEstimator_sub_ge_le hΩ₀ hΩ_top hlaw hindep hLp hδ⟩

/-- **Concrete i.i.d. Product-Space Witness on `[0, 1]`**: for every `H ≥ 1` (`[NeZero H]`),
under `ν = Measure.pi (fun _ : Fin H ↦ ProbabilityTheory.cond volume (Set.Icc 0 1))`, the linear
models `uPhy Λ x = Λ * x` and `uSyn Θ x = Θ * x` at `(Θ, Λ) = (1, 0)` satisfy all hypotheses of
unbiasedness, variance scaling, and Chebyshev concentration jointly, with exact expectation
`1 / 3`, strictly positive variance `4 / (45 * H) > 0`, and tail bound `4 / (45 * H * δ ^ 2)`. -/
theorem exists_iid_ghostIntEstimator_witness (H : ℕ) [NeZero H] :
    let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
    let ν : Measure (Fin H → ℝ) := Measure.pi fun _ : Fin H ↦ ProbabilityTheory.cond volume Ω
    let X_rv : Fin H → (Fin H → ℝ) → ℝ := fun h ω ↦ ω h
    let uPhy : ℝ → ℝ → ℝ := fun Λ x ↦ Λ * x
    let uSyn : ℝ → ℝ → ℝ := fun Θ x ↦ Θ * x
    0 < volume Ω ∧ volume Ω ≠ ⊤ ∧
      (∀ h : Fin H, HasLaw (X_rv h) (ProbabilityTheory.cond volume Ω) ν) ∧
      (Pairwise fun h₁ h₂ : Fin H ↦ IndepFun (X_rv h₁) (X_rv h₂) ν) ∧
      MemLp (fun x ↦ ‖uSyn 1 x - uPhy 0 x‖ ^ 2) 2 (ProbabilityTheory.cond volume Ω) ∧
      intLoss volume Ω uPhy uSyn 1 0 = 1 / 3 ∧
      (∫ ω, ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω) ∂ν = 1 / 3) ∧
      variance (fun ω ↦ ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω)) ν =
        4 / (45 * (H : ℝ)) ∧
      0 < variance (fun ω ↦ ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω)) ν ∧
      (∀ δ > 0,
        ν.real {ω | δ ≤ |ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω) - 1 / 3|} ≤
          4 / (45 * (H : ℝ) * δ ^ 2)) := by
  intro Ω ν X_rv uPhy uSyn
  have hvol1 : volume Ω = 1 := by simp [Ω, Real.volume_Icc]
  have hΩ₀ : 0 < volume Ω := by rw [hvol1]; exact zero_lt_one
  have hΩ_top : volume Ω ≠ ⊤ := by rw [hvol1]; exact ENNReal.one_ne_top
  have hreal1 : volume.real Ω = 1 := by simp [Measure.real, hvol1]
  have hcond_eq : ProbabilityTheory.cond volume Ω = volume.restrict Ω := by
    rw [ProbabilityTheory.cond, hvol1, inv_one, one_smul]
  have hlaw : ∀ h : Fin H, HasLaw (X_rv h) (ProbabilityTheory.cond volume Ω) ν :=
    hasLaw_eval_ghostSampleMeasure hΩ₀ hΩ_top H
  have hindep : Pairwise fun h₁ h₂ : Fin H ↦ IndepFun (X_rv h₁) (X_rv h₂) ν :=
    pairwise_indepFun_eval_ghostSampleMeasure hΩ₀ hΩ_top H
  have hg_eq : (fun x : ℝ ↦ ‖uSyn 1 x - uPhy 0 x‖ ^ 2) = fun x ↦ x ^ 2 := by
    ext x; simp [uSyn, uPhy, Real.norm_eq_abs, sq_abs]
  have hLp : MemLp (fun x ↦ ‖uSyn 1 x - uPhy 0 x‖ ^ 2) 2 (ProbabilityTheory.cond volume Ω) := by
    rw [hg_eq, hcond_eq]
    have hc : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hint_pow : ∀ n : ℕ, ∫ x in Ω, x ^ n = 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_pow]; simp
  have hintLoss : intLoss volume Ω uPhy uSyn 1 0 = 1 / 3 := by
    rw [intLoss_apply, hg_eq, hint_pow 2]; norm_num
  have hvar_cond :
      variance (fun x ↦ ‖uSyn 1 x - uPhy 0 x‖ ^ 2) (ProbabilityTheory.cond volume Ω) = 4 / 45 := by
    have hprob := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hΩ₀.ne' hΩ_top
    rw [@variance_eq_sub _ _ _ hprob _ hLp]
    have hsq_eq : ((fun x ↦ ‖uSyn 1 x - uPhy 0 x‖ ^ 2) ^ 2) = fun x : ℝ ↦ x ^ 4 := by
      rw [hg_eq]; ext x; simp only [Pi.pow_apply]; ring
    rw [hsq_eq, hg_eq, hcond_eq, hint_pow 4, hint_pow 2]; norm_num
  have hbundle := iid_ghostIntEstimator_unbiased_variance_chebyshev
    uPhy uSyn H 1 0 hΩ₀ hΩ_top hLp
  have hexp : ∫ ω, ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω) ∂ν = 1 / 3 := by
    rw [show (fun ω ↦ ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω)) =
        ghostIntEstimator volume Ω uPhy uSyn H 1 0 from rfl,
      show ν = ghostSampleMeasure volume Ω H from rfl, hbundle.1, hintLoss]
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (NeZero.pos H)
  have hvar : variance (fun ω ↦ ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω)) ν =
      4 / (45 * (H : ℝ)) := by
    have hv := hbundle.2.1
    change variance (fun ω ↦ ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω)) ν = _
      at hv
    rw [hv, hreal1, hvar_cond]; field_simp [hH_pos.ne']
  refine ⟨hΩ₀, hΩ_top, hlaw, hindep, hLp, hintLoss, hexp, hvar, by rw [hvar]; positivity, ?_⟩
  intro δ hδ
  have hc := hbundle.2.2 δ hδ
  change ν.real {ω | δ ≤ |ghostIntEstimator volume Ω uPhy uSyn H 1 0 (fun h ↦ X_rv h ω) -
    intLoss volume Ω uPhy uSyn 1 0|} ≤ _ at hc
  rw [hintLoss, hreal1, hvar_cond] at hc
  exact hc.trans_eq (by field_simp [hH_pos.ne', hδ.ne'])

end ProductSampleSpace

end GhostPointEstimator

/-! ### 2. End-to-End Gray-Scott HYCO Coupling -/

section GrayScottHYCO

/-- Number of ghost points `H = 1000` used per training iteration in the Gray-Scott benchmark. -/
def grayScottGhostCount : ℕ := 1000

lemma grayScottGhostCount_def : grayScottGhostCount = 1000 := by rfl

/-- `grayScottGhostCount = 1000` is nonzero. -/
instance instNeZeroGrayScottGhostCount : NeZero grayScottGhostCount := ⟨by decide⟩

/-- Strategy subtype of `4 × 128` feedforward synthetic networks with architecture
`[3, 128, 128, 128, 128, 2]` (`IsGrayScottSynArch`). -/
@[expose] def GrayScottSynNet : Type := {Φ : NeuralNetwork.ANN // IsGrayScottSynArch Φ}

/-- Zero-initialized inhabitant of `GrayScottSynNet`. -/
def zeroGrayScottSynNet : GrayScottSynNet :=
  ⟨zeroGrayScottSynNN, isGrayScottSynArch_zeroGrayScottSynNN⟩

lemma zeroGrayScottSynNet_def :
    zeroGrayScottSynNet = ⟨zeroGrayScottSynNN, isGrayScottSynArch_zeroGrayScottSynNN⟩ := by rfl

/-- Space-time `(x, y, t) ↦ (u_syn, v_syn)` ReLU predictor of a `[3, 128, 128, 128, 128, 2]`
Gray-Scott synthetic network on `TauCeti.CoordinateSpace 2 × ℝ`. -/
noncomputable def grayScottSynPred {Φ : NeuralNetwork.ANN} (hΦ : IsGrayScottSynArch Φ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Φ.realizeAt NeuralNetwork.relu
    (arch_invariants_of_isGrayScottSynArch hΦ).1
    (arch_invariants_of_isGrayScottSynArch hΦ).2.1 ![z.1 0, z.1 1, z.2])

lemma grayScottSynPred_def {Φ : NeuralNetwork.ANN} (hΦ : IsGrayScottSynArch Φ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) :
    grayScottSynPred hΦ z = WithLp.toLp 2 (Φ.realizeAt NeuralNetwork.relu
      (arch_invariants_of_isGrayScottSynArch hΦ).1
      (arch_invariants_of_isGrayScottSynArch hΦ).2.1 ![z.1 0, z.1 1, z.2]) := by rfl

@[simp, grind =] lemma grayScottSynPred_apply {Φ : NeuralNetwork.ANN} (hΦ : IsGrayScottSynArch Φ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) (i : Fin 2) :
    grayScottSynPred hΦ z i = Φ.realizeAt NeuralNetwork.relu
      (arch_invariants_of_isGrayScottSynArch hΦ).1
      (arch_invariants_of_isGrayScottSynArch hΦ).2.1 ![z.1 0, z.1 1, z.2] i := by rfl

private lemma isCompact_grayScottCylinder :
    IsCompact (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) := by
  have hkDom : IsCompact grayScottDomain := by
    rw [grayScottDomain_eq_unitCube]; exact MeasureTheory.isCompact_unitCubeIcc 2
  exact hkDom.prod isCompact_Icc

private lemma volume_grayScottCylinder :
    (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) =
      ENNReal.ofReal grayScottHorizon := by
  rw [Measure.prod_prod, grayScottDomain_eq_unitCube, MeasureTheory.volume_unitCubeIcc, one_mul,
    Real.volume_Icc, sub_zero]

/-- Exact Lebesgue volume `2000` of `grayScottDomain ×ˢ Set.Icc 0 grayScottHorizon`. -/
theorem volume_real_grayScottCylinder :
    (volume.prod volume).real (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) =
      grayScottHorizon := by
  have hhor : (0 : ℝ) ≤ grayScottHorizon := by rw [grayScottHorizon_def]; norm_num
  rw [measureReal_def, volume_grayScottCylinder, ENNReal.toReal_ofReal hhor]

/-- Joint space-time continuity of the `4 × 128` ReLU synthetic predictor `grayScottSynPred hΦ`. -/
theorem continuous_grayScottSynPred {Φ : NeuralNetwork.ANN} (hΦ : IsGrayScottSynArch Φ) :
    Continuous (grayScottSynPred hΦ) := by
  have hin : Continuous (fun z : TauCeti.CoordinateSpace 2 × ℝ ↦ ![z.1 0, z.1 1, z.2]) := by
    refine continuous_pi fun k ↦ ?_
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    ((continuous_realizeAt_relu_of_isGrayScottSynArch hΦ).comp hin)

/-- Square-integrability (`IntegrableOn`) of `grayScottSynPred hΦ` on the compact space-time
cylinder `grayScottDomain ×ˢ Set.Icc 0 grayScottHorizon`. -/
theorem integrableOn_norm_sq_grayScottSynPred {Φ : NeuralNetwork.ANN} (hΦ : IsGrayScottSynArch Φ) :
    IntegrableOn (fun z ↦ ‖grayScottSynPred hΦ z‖ ^ 2)
      (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) (volume.prod volume) :=
  (((continuous_grayScottSynPred hΦ).norm).pow 2).continuousOn.integrableOn_compact
    isCompact_grayScottCylinder

/-- Space-time `EuclideanSpace ℝ (Fin 2)` field bundling a continuous species pair `(u, v)`. -/
noncomputable def grayScottPairField (u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u z.2 z.1, v z.2 z.1]

lemma grayScottPairField_def (u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) :
    grayScottPairField u v z = WithLp.toLp 2 ![u z.2 z.1, v z.2 z.1] := by rfl

@[simp, grind =] lemma grayScottPairField_apply_zero (u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) : grayScottPairField u v z 0 = u z.2 z.1 := by rfl

@[simp, grind =] lemma grayScottPairField_apply_one (u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) : grayScottPairField u v z 1 = v z.2 z.1 := by rfl

/-- Any classical solution `(u, v)` of the Gray-Scott PDE induces a jointly continuous space-time
pair field `grayScottPairField u v`. -/
theorem continuous_grayScottPairField_of_classicalSol {p : GrayScottParams}
    {u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ} {u0 v0 : TauCeti.CoordinateSpace 2 → ℝ}
    (hsol : IsGrayScottClassicalSol p u v u0 v0) : Continuous (grayScottPairField u v) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hsol.contDiff_joint_u.continuous.comp (continuous_snd.prodMk continuous_fst)
  · exact hsol.contDiff_joint_v.continuous.comp (continuous_snd.prodMk continuous_fst)

/-- Integrability and `L²(ProbabilityTheory.cond)` membership of the squared discrepancy between
`grayScottSynPred hΦ` and any continuous space-time field `w` on the Gray-Scott cylinder. -/
theorem integrableOn_and_memLp_grayScottSynPred_sub_continuous {Φ : NeuralNetwork.ANN}
    (hΦ : IsGrayScottSynArch Φ) {w : TauCeti.CoordinateSpace 2 × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw : ContinuousOn w (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)) :
    IntegrableOn (fun z ↦ ‖grayScottSynPred hΦ z - w z‖ ^ 2)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) (volume.prod volume) ∧
      MemLp (fun z ↦ ‖grayScottSynPred hΦ z - w z‖ ^ 2) 2
        (ProbabilityTheory.cond (volume.prod volume)
          (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)) := by
  let Q := grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon
  have hdiff_cont : ContinuousOn (fun z ↦ ‖grayScottSynPred hΦ z - w z‖ ^ 2) Q :=
    (((continuous_grayScottSynPred hΦ).continuousOn.sub hw).norm).pow 2
  have hint : IntegrableOn (fun z ↦ ‖grayScottSynPred hΦ z - w z‖ ^ 2) Q (volume.prod volume) :=
    hdiff_cont.integrableOn_compact isCompact_grayScottCylinder
  have hint_sq : IntegrableOn (fun z ↦ (‖grayScottSynPred hΦ z - w z‖ ^ 2) ^ 2)
      Q (volume.prod volume) :=
    (hdiff_cont.pow 2).integrableOn_compact isCompact_grayScottCylinder
  have hQ₀ : 0 < (volume.prod volume) Q := by
    rw [volume_grayScottCylinder, grayScottHorizon_def]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have haesm : AEStronglyMeasurable (fun z ↦ ‖grayScottSynPred hΦ z - w z‖ ^ 2)
      (ProbabilityTheory.cond (volume.prod volume) Q) := by
    rw [ProbabilityTheory.cond]; exact hint.aestronglyMeasurable.smul_measure _
  exact ⟨hint,
    (memLp_two_iff_integrable_sq haesm).mpr (integrable_cond_of_integrableOn hQ₀ hint_sq)⟩

/-- Piecewise-constant space-time field lifting the `64 × 64` periodic finite-difference physical
rollout `grayScottFDPhysical p u0 v0` to `TauCeti.CoordinateSpace 2 × ℝ` via spatial cell index
`(⌊64 x₀⌋, ⌊64 x₁⌋) ∈ ZMod 64 × ZMod 64` and clamped step index `min ⌊t / grayScottDt⌋₊ 5000`. -/
noncomputable def grayScottFDField (p : GrayScottParams) (u0 v0 : ZMod 64 × ZMod 64 → ℝ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let state := grayScottFDPhysical p u0 v0 (min ⌊z.2 / grayScottDt⌋₊ grayScottTimeSteps)
  let idx : ZMod 64 × ZMod 64 := (((⌊64 * z.1 0⌋ : ℤ) : ZMod 64), ((⌊64 * z.1 1⌋ : ℤ) : ZMod 64))
  WithLp.toLp 2 ![state.1 idx, state.2 idx]

lemma grayScottFDField_def (p : GrayScottParams) (u0 v0 : ZMod 64 × ZMod 64 → ℝ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) :
    grayScottFDField p u0 v0 z = WithLp.toLp 2
      ![(grayScottFDPhysical p u0 v0 (min ⌊z.2 / grayScottDt⌋₊ grayScottTimeSteps)).1
          (((⌊64 * z.1 0⌋ : ℤ) : ZMod 64), ((⌊64 * z.1 1⌋ : ℤ) : ZMod 64)),
        (grayScottFDPhysical p u0 v0 (min ⌊z.2 / grayScottDt⌋₊ grayScottTimeSteps)).2
          (((⌊64 * z.1 0⌋ : ℤ) : ZMod 64), ((⌊64 * z.1 1⌋ : ℤ) : ZMod 64))] := by rfl

@[simp, grind =] lemma grayScottFDField_apply (p : GrayScottParams) (u0 v0 : ZMod 64 × ZMod 64 → ℝ)
    (z : TauCeti.CoordinateSpace 2 × ℝ) (i : Fin 2) :
    grayScottFDField p u0 v0 z i =
      ![(grayScottFDPhysical p u0 v0 (min ⌊z.2 / grayScottDt⌋₊ grayScottTimeSteps)).1
          (((⌊64 * z.1 0⌋ : ℤ) : ZMod 64), ((⌊64 * z.1 1⌋ : ℤ) : ZMod 64)),
        (grayScottFDPhysical p u0 v0 (min ⌊z.2 / grayScottDt⌋₊ grayScottTimeSteps)).2
          (((⌊64 * z.1 0⌋ : ℤ) : ZMod 64), ((⌊64 * z.1 1⌋ : ℤ) : ZMod 64))] i := by rfl

/-- Exact grid-node consistency: at every spatial grid point `grayScottGridPoint idx` and discrete
time `(n : ℝ) * grayScottDt` (`n ≤ grayScottTimeSteps`), `grayScottFDField` recovers
`grayScottFDPhysical p u0 v0 n` at `idx`. -/
theorem grayScottFDField_gridPoint (p : GrayScottParams) (u0 v0 : ZMod 64 × ZMod 64 → ℝ)
    (idx : ZMod 64 × ZMod 64) {n : ℕ} (hn : n ≤ grayScottTimeSteps) :
    grayScottFDField p u0 v0 (grayScottGridPoint idx, (n : ℝ) * grayScottDt) =
      WithLp.toLp 2 ![(grayScottFDPhysical p u0 v0 n).1 idx,
        (grayScottFDPhysical p u0 v0 n).2 idx] := by
  have hdt : grayScottDt ≠ 0 := by rw [grayScottDt_eq]; norm_num
  have htime : min ⌊((n : ℝ) * grayScottDt) / grayScottDt⌋₊ grayScottTimeSteps = n := by
    rw [mul_div_cancel_right₀ _ hdt, Nat.floor_natCast, Nat.min_eq_left hn]
  have hx0 : ((⌊64 * (grayScottGridPoint idx) 0⌋ : ℤ) : ZMod 64) = idx.1 := by
    have hc : 64 * (grayScottGridPoint idx) 0 = (idx.1.val : ℝ) := by
      rw [grayScottGridPoint_apply_zero]; ring
    rw [hc, Int.floor_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hx1 : ((⌊64 * (grayScottGridPoint idx) 1⌋ : ℤ) : ZMod 64) = idx.2 := by
    have hc : 64 * (grayScottGridPoint idx) 1 = (idx.2.val : ℝ) := by
      rw [grayScottGridPoint_apply_one]; ring
    rw [hc, Int.floor_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [grayScottFDField_def, htime, hx0, hx1]

/-- Borel measurability of the piecewise-constant finite-difference lift `grayScottFDField`. -/
theorem measurable_grayScottFDField (p : GrayScottParams) (u0 v0 : ZMod 64 × ZMod 64 → ℝ) :
    Measurable (grayScottFDField p u0 v0) := by
  let idxMap : TauCeti.CoordinateSpace 2 × ℝ → ℕ × ℤ × ℤ :=
    fun z ↦ (⌊z.2 / grayScottDt⌋₊, ⌊64 * z.1 0⌋, ⌊64 * z.1 1⌋)
  let valMap : ℕ × ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun q ↦
    let state := grayScottFDPhysical p u0 v0 (min q.1 grayScottTimeSteps)
    WithLp.toLp 2 ![state.1 ((q.2.1 : ZMod 64), (q.2.2 : ZMod 64)),
      state.2 ((q.2.1 : ZMod 64), (q.2.2 : ZMod 64))]
  have hc0 : Continuous (fun z : TauCeti.CoordinateSpace 2 × ℝ ↦ 64 * z.1 0) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)
  have hc1 : Continuous (fun z : TauCeti.CoordinateSpace 2 × ℝ ↦ 64 * z.1 1) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst)
  have hm_idx : Measurable idxMap :=
    (Nat.measurable_floor.comp (measurable_snd.div_const grayScottDt)).prodMk
      ((Int.measurable_floor.comp hc0.measurable).prodMk (Int.measurable_floor.comp hc1.measurable))
  exact (Measurable.of_discrete (f := valMap)).comp hm_idx

/-- Square-integrability (`IntegrableOn`) and `L²(ProbabilityTheory.cond)` membership of the
squared discrepancy coupling `grayScottSynPred hΦ` with `grayScottFDField p u0 v0` on the
Gray-Scott cylinder `grayScottDomain ×ˢ Set.Icc 0 grayScottHorizon`. -/
theorem integrableOn_and_memLp_grayScottSynPred_sub_fdField {Φ : NeuralNetwork.ANN}
    (hΦ : IsGrayScottSynArch Φ) (p : GrayScottParams) (u0 v0 : ZMod 64 × ZMod 64 → ℝ) :
    IntegrableOn (fun z ↦ ‖grayScottSynPred hΦ z - grayScottFDField p u0 v0 z‖ ^ 2)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) (volume.prod volume) ∧
      MemLp (fun z ↦ ‖grayScottSynPred hΦ z - grayScottFDField p u0 v0 z‖ ^ 2) 2
        (ProbabilityTheory.cond (volume.prod volume)
          (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)) := by
  let Q := grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon
  obtain ⟨B₁, hB₁⟩ := isCompact_grayScottCylinder.exists_bound_of_continuousOn
    (continuous_grayScottSynPred hΦ).continuousOn
  let lookup : Fin (grayScottTimeSteps + 1) × (ZMod 64 × ZMod 64) → ℝ := fun q ↦
    let state := grayScottFDPhysical p u0 v0 q.1.val
    ‖WithLp.toLp 2 ![state.1 q.2, state.2 q.2]‖
  obtain ⟨B₂, hB₂⟩ := Set.Finite.bddAbove (Set.finite_range lookup)
  have hmeas : Measurable (fun z ↦ ‖grayScottSynPred hΦ z - grayScottFDField p u0 v0 z‖ ^ 2) :=
    (((continuous_grayScottSynPred hΦ).measurable.sub
      (measurable_grayScottFDField p u0 v0)).norm).pow_const 2
  have hbd : ∀ z ∈ Q,
      ‖grayScottSynPred hΦ z - grayScottFDField p u0 v0 z‖ ^ 2 ∈ Set.Icc 0 ((B₁ + B₂) ^ 2) := by
    intro z hz
    have h2 : ‖grayScottFDField p u0 v0 z‖ ≤ B₂ :=
      hB₂ ⟨(⟨min ⌊z.2 / grayScottDt⌋₊ grayScottTimeSteps,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
        (((⌊64 * z.1 0⌋ : ℤ) : ZMod 64), ((⌊64 * z.1 1⌋ : ℤ) : ZMod 64))), rfl⟩
    exact ⟨sq_nonneg _,
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hB₁ z hz) h2)) 2⟩
  have hQ₀ : 0 < (volume.prod volume) Q := by
    rw [volume_grayScottCylinder, grayScottHorizon_def]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hQ_top : (volume.prod volume) Q ≠ ⊤ := by
    rw [volume_grayScottCylinder]; exact ENNReal.ofReal_ne_top
  have hLp : MemLp (fun z ↦ ‖grayScottSynPred hΦ z - grayScottFDField p u0 v0 z‖ ^ 2) 2
      (ProbabilityTheory.cond (volume.prod volume) Q) :=
    memLp_of_bounded (ae_cond_of_forall_mem isCompact_grayScottCylinder.isClosed.measurableSet hbd)
      hmeas.aestronglyMeasurable 2
  exact ⟨integrableOn_of_memLp_cond hQ₀ hQ_top hLp, hLp⟩

/-- Space-time interaction loss `timeIntLoss` coupling the `64 × 64` finite-difference Gray-Scott
physical rollout `grayScottFDField` with `grayScottSynPred` over `Ω × [0, 2000]`. -/
noncomputable def grayScottTimeIntLoss (Φ : GrayScottSynNet) (p : GrayScottParams) : ℝ :=
  timeIntLoss volume grayScottDomain grayScottHorizon
    (fun q ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0)
    (fun Ψ ↦ grayScottSynPred Ψ.2) Φ p

lemma grayScottTimeIntLoss_def (Φ : GrayScottSynNet) (p : GrayScottParams) :
    grayScottTimeIntLoss Φ p = timeIntLoss volume grayScottDomain grayScottHorizon
      (fun q ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0)
      (fun Ψ ↦ grayScottSynPred Ψ.2) Φ p := by rfl

/-- Nonnegativity and Fubini time-slice decomposition of `grayScottTimeIntLoss`. -/
theorem grayScottTimeIntLoss_nonneg_and_eq_integral_time (Φ : GrayScottSynNet)
    (p : GrayScottParams) :
    0 ≤ grayScottTimeIntLoss Φ p ∧
      grayScottTimeIntLoss Φ p =
        ∫ t in Set.Icc (0 : ℝ) grayScottHorizon,
          intLoss volume grayScottDomain
            (fun q x ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0 (x, t))
            (fun Ψ x ↦ grayScottSynPred Ψ.2 (x, t)) Φ p := by
  rw [grayScottTimeIntLoss_def]
  exact ⟨timeIntLoss_nonneg _ _ _ _ _ Φ p,
    timeIntLoss_eq_integral_time volume grayScottDomain grayScottHorizon _ _ Φ p
      (integrableOn_and_memLp_grayScottSynPred_sub_fdField Φ.2 p
        grayScottFDInitU0 grayScottFDInitV0).1⟩

/-- Two-player HYCO cost profile for the Gray-Scott benchmark coupling `grayScottFDField` and
`grayScottSynPred` on a finite space-time sensor dataset `(obsZ, obsU)` with MSE data loss. -/
noncomputable def grayScottPlayerCost {ι : Type*} [Fintype ι] (α β : ℝ)
    (obsZ : ι → TauCeti.CoordinateSpace 2 × ℝ) (obsU : ι → EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) (x : ∀ j, HycoPlayers GrayScottParams GrayScottSynNet j) : ℝ :=
  hycoPlayerCost α β (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)
    (fun q ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0)
    (fun Ψ ↦ grayScottSynPred Ψ.2) obsZ obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) i x

lemma grayScottPlayerCost_def {ι : Type*} [Fintype ι] (α β : ℝ)
    (obsZ : ι → TauCeti.CoordinateSpace 2 × ℝ) (obsU : ι → EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) (x : ∀ j, HycoPlayers GrayScottParams GrayScottSynNet j) :
    grayScottPlayerCost α β obsZ obsU i x =
      hycoPlayerCost α β (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)
        (fun q ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0)
        (fun Ψ ↦ grayScottSynPred Ψ.2) obsZ obsU
        (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) i x := by rfl

/-- Exact potential-game property for the Gray-Scott HYCO two-player cost profile. -/
theorem isExactPotential_neg_grayScottPlayerCost {ι : Type*} [Fintype ι] (α β : ℝ)
    (obsZ : ι → TauCeti.CoordinateSpace 2 × ℝ) (obsU : ι → EuclideanSpace ℝ (Fin 2)) :
    GameTheory.IsExactPotential
      (fun i x ↦ -grayScottPlayerCost α β obsZ obsU i x)
      (fun x ↦ -totalLoss α β (volume.prod volume)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)
        (fun q ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0)
        (fun Ψ ↦ grayScottSynPred Ψ.2) obsZ obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0)
        (hycoEquivProd GrayScottParams GrayScottSynNet x)) :=
  isExactPotential_neg_hycoPlayerCost α β _ _ _ _ obsZ obsU _ _ _

/-- **Exact Unbiasedness of the `H = 1000` Gray-Scott Ghost-Point Estimator**: under uniform
sampling on `grayScottDomain ×ˢ Set.Icc 0 grayScottHorizon` (`T = 2000`), the `1000`-point
ghost estimator has exact expectation `grayScottTimeIntLoss Φ p`. -/
theorem integral_ghostIntEstimator_grayScottFD {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {ν : Measure Ω_prob} {Z_rv : Fin grayScottGhostCount → Ω_prob → TauCeti.CoordinateSpace 2 × ℝ}
    (Φ : GrayScottSynNet) (p : GrayScottParams)
    (hlaw : ∀ h : Fin grayScottGhostCount, HasLaw (Z_rv h)
      (ProbabilityTheory.cond (volume.prod volume)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)) ν) :
    ∫ ω, ghostIntEstimator (volume.prod volume)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)
        (fun q ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0)
        (fun Ψ ↦ grayScottSynPred Ψ.2) grayScottGhostCount Φ p (fun h ↦ Z_rv h ω) ∂ν =
      grayScottTimeIntLoss Φ p := by
  have hQ₀ : 0 < (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) := by
    rw [volume_grayScottCylinder, grayScottHorizon_def]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hQ_top : (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) ≠ ⊤ := by
    rw [volume_grayScottCylinder]; exact ENNReal.ofReal_ne_top
  rw [grayScottTimeIntLoss_def, timeIntLoss_def]
  exact integral_ghostIntEstimator_eq hQ₀ hQ_top
    (integrableOn_and_memLp_grayScottSynPred_sub_fdField Φ.2 p
      grayScottFDInitU0 grayScottFDInitV0).1 hlaw

/-- **Exact Variance Identity for the `H = 1000` Gray-Scott Ghost-Point Estimator**: since
`|(Ω × [0, 2000])| = 2000` and `H = 1000`, pairwise independent uniform ghost points satisfy
`Var(ghostIntEstimator) = 4000 * Var(‖uSyn - uPhy‖²; (volume.prod volume)[|Ω × [0, 2000]])`. -/
theorem variance_ghostIntEstimator_grayScottFD {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {ν : Measure Ω_prob} {Z_rv : Fin grayScottGhostCount → Ω_prob → TauCeti.CoordinateSpace 2 × ℝ}
    (Φ : GrayScottSynNet) (p : GrayScottParams)
    (hlaw : ∀ h : Fin grayScottGhostCount, HasLaw (Z_rv h)
      (ProbabilityTheory.cond (volume.prod volume)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)) ν)
    (hindep : Pairwise fun h₁ h₂ : Fin grayScottGhostCount ↦ IndepFun (Z_rv h₁) (Z_rv h₂) ν) :
    variance (fun ω ↦ ghostIntEstimator (volume.prod volume)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)
        (fun q ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0)
        (fun Ψ ↦ grayScottSynPred Ψ.2) grayScottGhostCount Φ p (fun h ↦ Z_rv h ω)) ν =
      4000 * variance
        (fun z ↦ ‖grayScottSynPred Φ.2 z -
          grayScottFDField p grayScottFDInitU0 grayScottFDInitV0 z‖ ^ 2)
        (ProbabilityTheory.cond (volume.prod volume)
          (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)) := by
  have hQ₀ : 0 < (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) := by
    rw [volume_grayScottCylinder, grayScottHorizon_def]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hQ_top : (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) ≠ ⊤ := by
    rw [volume_grayScottCylinder]; exact ENNReal.ofReal_ne_top
  have hv := variance_ghostIntEstimator_eq
    (uPhy := fun q ↦ grayScottFDField q grayScottFDInitU0 grayScottFDInitV0)
    (uSyn := fun Ψ : GrayScottSynNet ↦ grayScottSynPred Ψ.2) (Θ := Φ) (Λ := p)
    hQ₀ hQ_top hlaw hindep
    (integrableOn_and_memLp_grayScottSynPred_sub_fdField Φ.2 p
      grayScottFDInitU0 grayScottFDInitV0).2
  rw [hv, volume_real_grayScottCylinder, grayScottGhostCount_def, grayScottHorizon_def]
  norm_num

/-- **Exact Unbiasedness of the `H = 1000` Ghost-Point Estimator for Continuous Gray-Scott
Solutions**: for any classical solution family `(u q, v q)` (`IsGrayScottClassicalSol`), uniform
ghost points on `grayScottDomain ×ˢ Set.Icc 0 grayScottHorizon` yield an unbiased estimator of
`timeIntLoss`. -/
theorem integral_ghostIntEstimator_grayScottPair {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {ν : Measure Ω_prob} {Z_rv : Fin grayScottGhostCount → Ω_prob → TauCeti.CoordinateSpace 2 × ℝ}
    {u v : GrayScottParams → ℝ → TauCeti.CoordinateSpace 2 → ℝ}
    {u0 v0 : TauCeti.CoordinateSpace 2 → ℝ} (Φ : GrayScottSynNet) (p : GrayScottParams)
    (hsol : IsGrayScottClassicalSol p (u p) (v p) u0 v0)
    (hlaw : ∀ h : Fin grayScottGhostCount, HasLaw (Z_rv h)
      (ProbabilityTheory.cond (volume.prod volume)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)) ν) :
    ∫ ω, ghostIntEstimator (volume.prod volume)
        (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon)
        (fun q ↦ grayScottPairField (u q) (v q))
        (fun Ψ ↦ grayScottSynPred Ψ.2) grayScottGhostCount Φ p (fun h ↦ Z_rv h ω) ∂ν =
      timeIntLoss volume grayScottDomain grayScottHorizon
        (fun q ↦ grayScottPairField (u q) (v q)) (fun Ψ ↦ grayScottSynPred Ψ.2) Φ p := by
  have hQ₀ : 0 < (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) := by
    rw [volume_grayScottCylinder, grayScottHorizon_def]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hQ_top : (volume.prod volume) (grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon) ≠ ⊤ := by
    rw [volume_grayScottCylinder]; exact ENNReal.ofReal_ne_top
  rw [timeIntLoss_def]
  exact integral_ghostIntEstimator_eq
    (uPhy := fun q ↦ grayScottPairField (u q) (v q))
    (uSyn := fun Ψ : GrayScottSynNet ↦ grayScottSynPred Ψ.2) (Θ := Φ) (Λ := p)
    hQ₀ hQ_top
    (integrableOn_and_memLp_grayScottSynPred_sub_continuous Φ.2
      (continuous_grayScottPairField_of_classicalSol hsol).continuousOn).1 hlaw

end GrayScottHYCO

/-! ### 3. End-to-End Helmholtz HYCO Coupling -/

section HelmholtzHYCO

/-- Number of ghost points `H = 200` used per training iteration in the Helmholtz benchmark. -/
def helmholtzGhostCount : ℕ := 200

lemma helmholtzGhostCount_def : helmholtzGhostCount = 200 := by rfl

/-- `helmholtzGhostCount = 200` is nonzero. -/
instance instNeZeroHelmholtzGhostCount : NeZero helmholtzGhostCount := ⟨by decide⟩

private lemma isClosed_helmholtzDomain' : IsClosed helmholtzDomain := by
  rw [helmholtzDomain_def]
  exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private lemma isCompact_helmholtzDomain' : IsCompact helmholtzDomain := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_helmholtzDomain', ?_⟩
  rw [Metric.isBounded_iff]
  refine ⟨4 * Real.pi, fun x hx y hy ↦ ?_⟩
  have hnorm : ∀ z ∈ helmholtzDomain, ‖z‖ ≤ 2 * Real.pi := fun z hz ↦ by
    rw [mem_helmholtzDomain_iff] at hz
    have h0 : z 0 ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs (z 0)]
      exact (sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).mpr (abs_le.mpr hz.1)
    have h1 : z 1 ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs (z 1)]
      exact (sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).mpr (abs_le.mpr hz.2)
    refine (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [Real.pi_pos]
  calc dist x y = ‖x - y‖ := dist_eq_norm x y
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 4 * Real.pi := by linarith [hnorm x hx, hnorm y hy]

private lemma volume_pos_and_ne_top_helmholtzDomain :
    0 < volume helmholtzDomain ∧ volume helmholtzDomain ≠ ⊤ := by
  have hlt : volume helmholtzDomain < ⊤ := isCompact_helmholtzDomain'.measure_lt_top
  have hreal : 0 < volume.real helmholtzDomain := by rw [volume_real_helmholtzDomain]; positivity
  refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ ?_, hlt.ne⟩
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal; exact lt_irrefl 0 hreal

section GalerkinPhysicalSolver

/-- Energy bilinear-form denominator of the 1-mode Dirichlet Galerkin physical solver on
`span {helmholtzRefU}`:
`∫ x in helmholtzDomain, (κ_Λ(x) (|∂₀ u†|² + |∂₁ u†|²) + η_Λ(x)² u†(x)²)`. -/
noncomputable def helmholtzGalerkinDenom (Λ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ∫ x in helmholtzDomain,
    (helmholtzKappa Λ x * ((TauCeti.coordinateDeriv [0] helmholtzRefU x) ^ 2 +
      (TauCeti.coordinateDeriv [1] helmholtzRefU x) ^ 2) +
      helmholtzEta Λ x ^ 2 * helmholtzRefU x ^ 2)

lemma helmholtzGalerkinDenom_def (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzGalerkinDenom Λ = ∫ x in helmholtzDomain,
      (helmholtzKappa Λ x * ((TauCeti.coordinateDeriv [0] helmholtzRefU x) ^ 2 +
        (TauCeti.coordinateDeriv [1] helmholtzRefU x) ^ 2) +
        helmholtzEta Λ x ^ 2 * helmholtzRefU x ^ 2) := by rfl

@[simp, grind =] lemma helmholtzGalerkinDenom_apply (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzGalerkinDenom Λ = ∫ x in helmholtzDomain,
      (helmholtzKappa Λ x * ((TauCeti.coordinateDeriv [0] helmholtzRefU x) ^ 2 +
        (TauCeti.coordinateDeriv [1] helmholtzRefU x) ^ 2) +
        helmholtzEta Λ x ^ 2 * helmholtzRefU x ^ 2) := by rfl

/-- Identification of `helmholtzGalerkinDenom Λ` with `TauCeti.PDE.energyFormIntegral`. -/
theorem helmholtzGalerkinDenom_eq_energyFormIntegral (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzGalerkinDenom Λ =
      TauCeti.PDE.energyFormIntegral (volume.restrict helmholtzDomain)
        (fun x ↦ helmholtzKappa Λ x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0)
        (fun x ↦ helmholtzEta Λ x ^ 2)
        (fun x ↦ (helmholtzRefU x, gradient helmholtzRefU x))
        (fun x ↦ (helmholtzRefU x, gradient helmholtzRefU x)) :=
  (helmholtz_energyFormIntegral_eq (helmholtzKappa Λ) (helmholtzEta Λ) helmholtzRefU).symm

/-- Coercivity lower bound `π² ≤ helmholtzGalerkinDenom Λ` whenever `0 ≤ Λ 0` and `0 ≤ Λ 3`. -/
theorem pi_sq_le_helmholtzGalerkinDenom {Λ : EuclideanSpace ℝ (Fin 6)}
    (hΛ₀ : 0 ≤ Λ 0) (hΛ₃ : 0 ≤ Λ 3) : Real.pi ^ 2 ≤ helmholtzGalerkinDenom Λ := by
  have hu0 : Continuous (TauCeti.coordinateDeriv [0] helmholtzRefU) :=
    contDiff_zero.mp ((contDiff_helmholtzRefU (n := 2)).coordinateDeriv_of_le (m := 0) [0]
      (by norm_num))
  have hu1 : Continuous (TauCeti.coordinateDeriv [1] helmholtzRefU) :=
    contDiff_zero.mp ((contDiff_helmholtzRefU (n := 2)).coordinateDeriv_of_le (m := 0) [1]
      (by norm_num))
  have hiL : IntegrableOn (fun x ↦ helmholtzRefU x ^ 2) helmholtzDomain volume :=
    ((contDiff_helmholtzRefU (n := 0)).continuous.pow 2).continuousOn.integrableOn_compact
      isCompact_helmholtzDomain'
  have hiR : IntegrableOn (fun x ↦ helmholtzKappa Λ x *
        ((TauCeti.coordinateDeriv [0] helmholtzRefU x) ^ 2 +
          (TauCeti.coordinateDeriv [1] helmholtzRefU x) ^ 2) +
      helmholtzEta Λ x ^ 2 * helmholtzRefU x ^ 2) helmholtzDomain volume :=
    ((((contDiff_helmholtzKappa (n := 0) Λ).continuous.mul ((hu0.pow 2).add (hu1.pow 2))).add
      (((contDiff_helmholtzEta (n := 0) Λ).continuous.pow 2).mul
        ((contDiff_helmholtzRefU (n := 0)).continuous.pow 2)))).continuousOn.integrableOn_compact
      isCompact_helmholtzDomain'
  rw [← integral_helmholtzRefU_sq_eq_pi_sq, helmholtzGalerkinDenom_def]
  refine setIntegral_mono_on hiL hiR isClosed_helmholtzDomain'.measurableSet fun x _ ↦ ?_
  have hκ := one_le_helmholtzKappa hΛ₀ x
  have hη := one_le_helmholtzEta hΛ₃ x
  have hη_sq : 1 ≤ helmholtzEta Λ x ^ 2 := by nlinarith
  have hgrad_nn : 0 ≤ (TauCeti.coordinateDeriv [0] helmholtzRefU x) ^ 2 +
      (TauCeti.coordinateDeriv [1] helmholtzRefU x) ^ 2 := by positivity
  nlinarith [sq_nonneg (helmholtzRefU x)]

/-- Strict positivity of `helmholtzGalerkinDenom Λ` whenever `0 ≤ Λ 0` and `0 ≤ Λ 3`. -/
theorem helmholtzGalerkinDenom_pos {Λ : EuclideanSpace ℝ (Fin 6)}
    (hΛ₀ : 0 ≤ Λ 0) (hΛ₃ : 0 ≤ Λ 3) : 0 < helmholtzGalerkinDenom Λ :=
  (sq_pos_of_pos Real.pi_pos).trans_le (pi_sq_le_helmholtzGalerkinDenom hΛ₀ hΛ₃)

/-- Modal amplitude `helmholtzGalerkinCoeff Λ` of the 1-mode Dirichlet Galerkin physical solver
for the ground-truth forcing `helmholtzRefF paperHelmholtzParams`. -/
noncomputable def helmholtzGalerkinCoeff (Λ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  (∫ x in helmholtzDomain, helmholtzRefF paperHelmholtzParams x * helmholtzRefU x) /
    helmholtzGalerkinDenom Λ

lemma helmholtzGalerkinCoeff_def (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzGalerkinCoeff Λ =
      (∫ x in helmholtzDomain, helmholtzRefF paperHelmholtzParams x * helmholtzRefU x) /
        helmholtzGalerkinDenom Λ := by rfl

@[simp, grind =] lemma helmholtzGalerkinCoeff_apply (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzGalerkinCoeff Λ =
      (∫ x in helmholtzDomain, helmholtzRefF paperHelmholtzParams x * helmholtzRefU x) /
        helmholtzGalerkinDenom Λ := by rfl

/-- Concrete 1-mode Dirichlet Galerkin physical solver on `span {helmholtzRefU}`:
`helmholtzGalerkinPhy Λ x = helmholtzGalerkinCoeff Λ * helmholtzRefU x`. -/
noncomputable def helmholtzGalerkinPhy (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  helmholtzGalerkinCoeff Λ * helmholtzRefU x

lemma helmholtzGalerkinPhy_def (Λ : EuclideanSpace ℝ (Fin 6)) (x : TauCeti.CoordinateSpace 2) :
    helmholtzGalerkinPhy Λ x = helmholtzGalerkinCoeff Λ * helmholtzRefU x := by rfl

@[simp, grind =] lemma helmholtzGalerkinPhy_apply (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) :
    helmholtzGalerkinPhy Λ x = helmholtzGalerkinCoeff Λ * helmholtzRefU x := by rfl

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `helmholtzGalerkinPhy Λ`. -/
theorem contDiff_helmholtzGalerkinPhy {n : WithTop ℕ∞} (Λ : EuclideanSpace ℝ (Fin 6)) :
    ContDiff ℝ n (helmholtzGalerkinPhy Λ) :=
  contDiff_const.mul contDiff_helmholtzRefU

/-- `helmholtzGalerkinPhy Λ` vanishes on `frontier helmholtzDomain` for every `Λ`. -/
theorem helmholtzGalerkinPhy_eq_zero_frontier (Λ : EuclideanSpace ℝ (Fin 6)) :
    ∀ x ∈ frontier helmholtzDomain, helmholtzGalerkinPhy Λ x = 0 := fun x hx ↦ by
  rw [helmholtzGalerkinPhy_apply, helmholtzRefU_eq_zero_frontier x hx, mul_zero]

/-- At the ground-truth parameter vector `paperHelmholtzParams`, Green's energy identity yields
`helmholtzGalerkinCoeff paperHelmholtzParams = 1` identically. -/
theorem helmholtzGalerkinCoeff_paperHelmholtzParams :
    helmholtzGalerkinCoeff paperHelmholtzParams = 1 := by
  have hΛ₀ : 0 ≤ paperHelmholtzParams 0 := by rw [paperHelmholtzParams_def]; norm_num
  have hΛ₃ : 0 ≤ paperHelmholtzParams 3 := by rw [paperHelmholtzParams_def]; norm_num
  have hden_pos := helmholtzGalerkinDenom_pos hΛ₀ hΛ₃
  have hsol := isHelmholtzClassicalSol_helmholtzRefU paperHelmholtzParams
  have hnum : (∫ x in helmholtzDomain, helmholtzRefF paperHelmholtzParams x * helmholtzRefU x) =
      helmholtzGalerkinDenom paperHelmholtzParams := by
    have hcongr : (∫ x in helmholtzDomain, helmholtzRefF paperHelmholtzParams x * helmholtzRefU x) =
        ∫ x in helmholtzDomain, helmholtzOp (helmholtzKappa paperHelmholtzParams)
          (helmholtzEta paperHelmholtzParams) helmholtzRefU x * helmholtzRefU x :=
      setIntegral_congr_fun isClosed_helmholtzDomain'.measurableSet fun x hx ↦ by
        rw [hsol.eq_on_domain x hx]
    rw [hcongr, green_energy_identity_helmholtzDomain (contDiff_helmholtzKappa paperHelmholtzParams)
      contDiff_helmholtzRefU helmholtzRefU_eq_zero_frontier, helmholtzGalerkinDenom_def]
  rw [helmholtzGalerkinCoeff_def, hnum, div_self hden_pos.ne']

/-- At `paperHelmholtzParams`, the 1-mode Galerkin physical solver recovers `helmholtzRefU`
identically across `TauCeti.CoordinateSpace 2`. -/
theorem helmholtzGalerkinPhy_paperHelmholtzParams :
    helmholtzGalerkinPhy paperHelmholtzParams = helmholtzRefU := by
  ext x; rw [helmholtzGalerkinPhy_apply, helmholtzGalerkinCoeff_paperHelmholtzParams, one_mul]

end GalerkinPhysicalSolver

section CoupledLossesAndNash

variable {ι : Type*} [Fintype ι]

/-- Physical-model empirical MSE loss for `helmholtzGalerkinPhy` with zero regularization. -/
noncomputable def helmholtzPhyLossMSE (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  phyLossMSE helmholtzGalerkinPhy obsX obsU (fun _ ↦ 0) Λ

lemma helmholtzPhyLossMSE_def (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzPhyLossMSE obsX obsU Λ =
      phyLossMSE helmholtzGalerkinPhy obsX obsU (fun _ ↦ 0) Λ := by rfl

@[simp, grind =] lemma helmholtzPhyLossMSE_apply (obsX : ι → TauCeti.CoordinateSpace 2)
    (obsU : ι → ℝ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzPhyLossMSE obsX obsU Λ =
      (∑ i : ι, ‖helmholtzGalerkinPhy Λ (obsX i) - obsU i‖ ^ 2) / (Fintype.card ι : ℝ) := by
  rw [helmholtzPhyLossMSE_def, phyLossMSE_apply, add_zero]

/-- Synthetic-model empirical MSE loss for the `(2, 256, 1)` ReLU ResNet
`ReluResNet.evalEuclidScalar` with zero regularization. -/
noncomputable def helmholtzSynLossMSE (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (R : ReluResNet 2 256 1) : ℝ :=
  synLossMSE ReluResNet.evalEuclidScalar obsX obsU (fun _ ↦ 0) R

lemma helmholtzSynLossMSE_def (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (R : ReluResNet 2 256 1) :
    helmholtzSynLossMSE obsX obsU R =
      synLossMSE ReluResNet.evalEuclidScalar obsX obsU (fun _ ↦ 0) R := by rfl

@[simp, grind =] lemma helmholtzSynLossMSE_apply (obsX : ι → TauCeti.CoordinateSpace 2)
    (obsU : ι → ℝ) (R : ReluResNet 2 256 1) :
    helmholtzSynLossMSE obsX obsU R =
      (∑ i : ι, ‖R.evalEuclidScalar (obsX i) - obsU i‖ ^ 2) / (Fintype.card ι : ℝ) := by
  rw [helmholtzSynLossMSE_def, synLossMSE_apply, add_zero]

/-- Domain interaction loss `intLoss` on `helmholtzDomain` coupling `helmholtzGalerkinPhy` and
`ReluResNet.evalEuclidScalar`. -/
noncomputable def helmholtzIntLoss (R : ReluResNet 2 256 1) (Λ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  intLoss volume helmholtzDomain helmholtzGalerkinPhy ReluResNet.evalEuclidScalar R Λ

lemma helmholtzIntLoss_def (R : ReluResNet 2 256 1) (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzIntLoss R Λ =
      intLoss volume helmholtzDomain helmholtzGalerkinPhy ReluResNet.evalEuclidScalar R Λ := by rfl

@[simp, grind =] lemma helmholtzIntLoss_apply (R : ReluResNet 2 256 1)
    (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzIntLoss R Λ =
      ∫ x in helmholtzDomain, ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2 := by
  rw [helmholtzIntLoss, intLoss_apply]

/-- Joint HYCO objective `totalLoss` on `helmholtzDomain` coupling `helmholtzGalerkinPhy` and
`ReluResNet.evalEuclidScalar`. -/
noncomputable def helmholtzTotalLoss (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 6) × ReluResNet 2 256 1) : ℝ :=
  totalLoss α β volume helmholtzDomain helmholtzGalerkinPhy ReluResNet.evalEuclidScalar
    obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) p

lemma helmholtzTotalLoss_def (α β : ℝ) (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 6) × ReluResNet 2 256 1) :
    helmholtzTotalLoss α β obsX obsU p =
      α * helmholtzSynLossMSE obsX obsU p.2 + β * helmholtzPhyLossMSE obsX obsU p.1 +
        helmholtzIntLoss p.2 p.1 := by
  rw [helmholtzTotalLoss, totalLoss_def, helmholtzSynLossMSE_def, synLossMSE_def,
    helmholtzPhyLossMSE_def, phyLossMSE_def, helmholtzIntLoss_def]

@[simp, grind =] lemma helmholtzTotalLoss_apply (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 6) × ReluResNet 2 256 1) :
    helmholtzTotalLoss α β obsX obsU p =
      α * ((∑ i : ι, ‖p.2.evalEuclidScalar (obsX i) - obsU i‖ ^ 2) / (Fintype.card ι : ℝ)) +
        β * ((∑ i : ι, ‖helmholtzGalerkinPhy p.1 (obsX i) - obsU i‖ ^ 2) /
          (Fintype.card ι : ℝ)) +
        ∫ x in helmholtzDomain, ‖p.2.evalEuclidScalar x - helmholtzGalerkinPhy p.1 x‖ ^ 2 := by
  rw [helmholtzTotalLoss_def, helmholtzSynLossMSE_apply, helmholtzPhyLossMSE_apply,
    helmholtzIntLoss_apply]

/-- Player 1 (physical model) HYCO objective on `helmholtzDomain`. -/
noncomputable def helmholtzPlayerOneLoss (β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) (R : ReluResNet 2 256 1) : ℝ :=
  playerOneLoss β volume helmholtzDomain helmholtzGalerkinPhy ReluResNet.evalEuclidScalar
    obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) Λ R

lemma helmholtzPlayerOneLoss_def (β : ℝ) (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) (R : ReluResNet 2 256 1) :
    helmholtzPlayerOneLoss β obsX obsU Λ R =
      β * helmholtzPhyLossMSE obsX obsU Λ + helmholtzIntLoss R Λ := by
  rw [helmholtzPlayerOneLoss, playerOneLoss_def, helmholtzPhyLossMSE_def, phyLossMSE_def,
    helmholtzIntLoss_def R Λ]

@[simp, grind =] lemma helmholtzPlayerOneLoss_apply (β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) (R : ReluResNet 2 256 1) :
    helmholtzPlayerOneLoss β obsX obsU Λ R =
      β * ((∑ i : ι, ‖helmholtzGalerkinPhy Λ (obsX i) - obsU i‖ ^ 2) / (Fintype.card ι : ℝ)) +
        ∫ x in helmholtzDomain, ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2 := by
  rw [helmholtzPlayerOneLoss_def, helmholtzPhyLossMSE_apply, helmholtzIntLoss_apply]

/-- Player 2 (synthetic ResNet) HYCO objective on `helmholtzDomain`. -/
noncomputable def helmholtzPlayerTwoLoss (α : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) (R : ReluResNet 2 256 1) : ℝ :=
  playerTwoLoss α volume helmholtzDomain helmholtzGalerkinPhy ReluResNet.evalEuclidScalar
    obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) Λ R

lemma helmholtzPlayerTwoLoss_def (α : ℝ) (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) (R : ReluResNet 2 256 1) :
    helmholtzPlayerTwoLoss α obsX obsU Λ R =
      α * helmholtzSynLossMSE obsX obsU R + helmholtzIntLoss R Λ := by
  rw [helmholtzPlayerTwoLoss, playerTwoLoss_def, helmholtzSynLossMSE_def, synLossMSE_def,
    helmholtzIntLoss_def R Λ]

@[simp, grind =] lemma helmholtzPlayerTwoLoss_apply (α : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) (R : ReluResNet 2 256 1) :
    helmholtzPlayerTwoLoss α obsX obsU Λ R =
      α * ((∑ i : ι, ‖R.evalEuclidScalar (obsX i) - obsU i‖ ^ 2) / (Fintype.card ι : ℝ)) +
        ∫ x in helmholtzDomain, ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2 := by
  rw [helmholtzPlayerTwoLoss_def, helmholtzSynLossMSE_apply, helmholtzIntLoss_apply]

/-- Two-player HYCO cost profile for the Helmholtz benchmark over
`HycoPlayers (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1)`. -/
noncomputable def helmholtzPlayerCost (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (i : Fin 2) (x : ∀ j, HycoPlayers (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1) j) : ℝ :=
  hycoPlayerCost α β volume helmholtzDomain helmholtzGalerkinPhy ReluResNet.evalEuclidScalar
    obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) i x

lemma helmholtzPlayerCost_def (α β : ℝ) (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (i : Fin 2) (x : ∀ j, HycoPlayers (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1) j) :
    helmholtzPlayerCost α β obsX obsU i x =
      hycoPlayerCost α β volume helmholtzDomain helmholtzGalerkinPhy ReluResNet.evalEuclidScalar
        obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) i x := by rfl

@[simp, grind =] lemma helmholtzPlayerCost_apply (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (i : Fin 2) (x : ∀ j, HycoPlayers (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1) j) :
    helmholtzPlayerCost α β obsX obsU i x =
      if i = 0 then
        β * ((∑ k : ι, ‖helmholtzGalerkinPhy (x 0) (obsX k) - obsU k‖ ^ 2) /
            (Fintype.card ι : ℝ)) +
          ∫ z in helmholtzDomain, ‖(x 1).evalEuclidScalar z - helmholtzGalerkinPhy (x 0) z‖ ^ 2
      else
        α * ((∑ k : ι, ‖(x 1).evalEuclidScalar (obsX k) - obsU k‖ ^ 2) /
            (Fintype.card ι : ℝ)) +
          ∫ z in helmholtzDomain,
            ‖(x 1).evalEuclidScalar z - helmholtzGalerkinPhy (x 0) z‖ ^ 2 := by
  rw [helmholtzPlayerCost_def, hycoPlayerCost_apply, add_zero, add_zero]

/-- Joint `ContinuousOn`, `IntegrableOn`, and `L²(ProbabilityTheory.cond volume helmholtzDomain)`
membership for every parameter-network pair
`(Λ, R) : EuclideanSpace ℝ (Fin 6) × PaperHelmholtzResNet`. -/
theorem continuousOn_and_integrableOn_helmholtz (Λ : EuclideanSpace ℝ (Fin 6))
    (R : PaperHelmholtzResNet) :
    ContinuousOn (helmholtzGalerkinPhy Λ) helmholtzDomain ∧
      ContinuousOn R.evalEuclidScalar helmholtzDomain ∧
      IntegrableOn (fun x ↦ ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2)
        helmholtzDomain volume ∧
      MemLp (fun x ↦ ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2) 2
        (ProbabilityTheory.cond volume helmholtzDomain) := by
  have hcPhy : Continuous (helmholtzGalerkinPhy Λ) :=
    (contDiff_helmholtzGalerkinPhy (n := 0) Λ).continuous
  have hcSyn : Continuous R.evalEuclidScalar := R.continuous_evalEuclidScalar
  have hdiff : Continuous (fun x ↦ ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2) :=
    ((hcSyn.sub hcPhy).norm).pow 2
  have hint : IntegrableOn (fun x ↦ ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2)
      helmholtzDomain volume :=
    hdiff.continuousOn.integrableOn_compact isCompact_helmholtzDomain'
  have hint_sq :
      IntegrableOn (fun x ↦ (‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2) ^ 2)
        helmholtzDomain volume :=
    (hdiff.pow 2).continuousOn.integrableOn_compact isCompact_helmholtzDomain'
  have hLp : MemLp (fun x ↦ ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2) 2
      (ProbabilityTheory.cond volume helmholtzDomain) :=
    (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mpr
      (integrable_cond_of_integrableOn volume_pos_and_ne_top_helmholtzDomain.1 hint_sq)
  exact ⟨hcPhy.continuousOn, hcSyn.continuousOn, hint, hLp⟩

/-- Exact potential-game theorem for the Helmholtz HYCO two-player cost profile. -/
theorem isExactPotential_neg_helmholtzPlayerCost (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ) :
    GameTheory.IsExactPotential
      (fun i x ↦ -helmholtzPlayerCost α β obsX obsU i x)
      (fun x ↦ -helmholtzTotalLoss α β obsX obsU
        (hycoEquivProd (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1) x)) :=
  isExactPotential_neg_hycoPlayerCost α β _ _ _ _ obsX obsU _ _ _

/-- Unilateral minimization characterization of Helmholtz HYCO Nash equilibria. -/
theorem isCostNashEquilibrium_helmholtz_iff (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (ΛStar : EuclideanSpace ℝ (Fin 6)) (RStar : ReluResNet 2 256 1) :
    GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
        (helmholtzPlayerCost α β obsX obsU)
        ((hycoEquivProd (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1)).symm (ΛStar, RStar)) ↔
      IsMinOn (fun Λ ↦ helmholtzTotalLoss α β obsX obsU (Λ, RStar)) Set.univ ΛStar ∧
        IsMinOn (fun R ↦ helmholtzTotalLoss α β obsX obsU (ΛStar, R)) Set.univ RStar :=
  isCostNashEquilibrium_hyco_iff α β _ _ _ _ obsX obsU _ _ _ ΛStar RStar

/-- **Consensus Zero-Loss, Global Minimality, and Nash Equilibrium Theorem for Helmholtz HYCO**
(specialized to the 1-mode Galerkin physical solver `helmholtzGalerkinPhy`; see
`helmholtz_general_consensus_nash_and_minOn` in `HelmholtzFEM.lean` for arbitrary physical solvers):
for any synthetic predictor family `uSyn : S → TauCeti.CoordinateSpace 2 → ℝ`, nonnegative weights
`0 ≤ α`, `0 ≤ β`, and sensor locations `obsX : ι → TauCeti.CoordinateSpace 2` in `helmholtzDomain`
observing `helmholtzRefU`, whenever `ΘStar : S` matches `helmholtzRefU` on `helmholtzDomain`,
`(paperHelmholtzParams, ΘStar)` achieves zero physical, synthetic, interaction, and total loss,
globally minimizes `totalLoss`, and forms a HYCO cost-minimization Nash equilibrium. -/
theorem helmholtz_consensus_nash_and_minOn {S : Type}
    {uSyn : S → TauCeti.CoordinateSpace 2 → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (obsX : ι → TauCeti.CoordinateSpace 2) (hobs : ∀ i : ι, obsX i ∈ helmholtzDomain)
    {ΘStar : S} (hΘ : Set.EqOn (uSyn ΘStar) helmholtzRefU helmholtzDomain) :
    let obsU : ι → ℝ := fun i ↦ helmholtzRefU (obsX i)
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2
    phyLossMSE helmholtzGalerkinPhy obsX obsU (fun _ ↦ 0) paperHelmholtzParams = 0 ∧
      synLossMSE uSyn obsX obsU (fun _ ↦ 0) ΘStar = 0 ∧
      intLoss volume helmholtzDomain helmholtzGalerkinPhy uSyn ΘStar paperHelmholtzParams = 0 ∧
      totalLoss α β volume helmholtzDomain helmholtzGalerkinPhy uSyn obsX obsU ℓ
        (fun _ ↦ 0) (fun _ ↦ 0) (paperHelmholtzParams, ΘStar) = 0 ∧
      IsMinOn (totalLoss α β volume helmholtzDomain helmholtzGalerkinPhy uSyn obsX obsU ℓ
        (fun _ ↦ 0) (fun _ ↦ 0)) Set.univ (paperHelmholtzParams, ΘStar) ∧
      GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
        (hycoPlayerCost α β volume helmholtzDomain helmholtzGalerkinPhy uSyn obsX obsU ℓ
          (fun _ ↦ 0) (fun _ ↦ 0))
        ((hycoEquivProd (EuclideanSpace ℝ (Fin 6)) S).symm (paperHelmholtzParams, ΘStar)) :=
  helmholtz_general_consensus_nash_and_minOn hα hβ helmholtzRefU obsX hobs
    (fun _ _ ↦ by rw [helmholtzGalerkinPhy_paperHelmholtzParams]) hΘ

/-- Non-vacuity witness for `helmholtz_consensus_nash_and_minOn`: augmenting a `(2, 256, 1)` ReLU
ResNet with a scalar sinusoidal skip weight `(R, c) ↦ R.evalEuclidScalar x + c * helmholtzRefU x`
realizes exact zero total loss, global minimality, and a HYCO Nash equilibrium at
`(paperHelmholtzParams, (zeroPaperHelmholtzResNet, 1))` on sensors in `helmholtzQ2`.
For pure `ReluResNet` expressivity without skip augmentation, see
`exists_paperHelmholtzResNet_q2_sensor_fit` (exact zero data loss on `k ≤ 84` sensors) and
`exists_reluResNet_eps_consensus_helmholtzQ1FEM` (`ε`-consensus with `helmholtzQ1FEMPhy m`) in
`HelmholtzFEM.lean`. -/
theorem exists_helmholtz_consensus_witness :
    let S := ReluResNet 2 256 1 × ℝ
    let uSyn : S → TauCeti.CoordinateSpace 2 → ℝ :=
      fun Θ x ↦ Θ.1.evalEuclidScalar x + Θ.2 * helmholtzRefU x
    let obsX : Fin 1 → TauCeti.CoordinateSpace 2 :=
      fun _ ↦ WithLp.toLp 2 ![Real.pi / 2, Real.pi / 2]
    let obsU : Fin 1 → ℝ := fun i ↦ helmholtzRefU (obsX i)
    let ΘStar : S := (zeroPaperHelmholtzResNet, 1)
    obsX 0 ∈ helmholtzQ2 ∧
      Set.EqOn (uSyn ΘStar) helmholtzRefU helmholtzDomain ∧
      totalLoss 1 1 volume helmholtzDomain helmholtzGalerkinPhy uSyn obsX obsU
        (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) (paperHelmholtzParams, ΘStar) = 0 ∧
      GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
        (hycoPlayerCost 1 1 volume helmholtzDomain helmholtzGalerkinPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0))
        ((hycoEquivProd (EuclideanSpace ℝ (Fin 6)) S).symm (paperHelmholtzParams, ΘStar)) := by
  intro S uSyn obsX obsU ΘStar
  have hQ2 : obsX 0 ∈ helmholtzQ2 := by
    rw [mem_helmholtzQ2_iff]
    change Real.pi / 2 ∈ Set.Icc 0 Real.pi ∧ Real.pi / 2 ∈ Set.Icc 0 Real.pi
    exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  have hdom : ∀ i : Fin 1, obsX i ∈ helmholtzDomain := fun i ↦ by
    fin_cases i; exact helmholtzQ1_subset_helmholtzDomain (helmholtzQ2_subset_helmholtzQ1 hQ2)
  have heq : Set.EqOn (uSyn ΘStar) helmholtzRefU helmholtzDomain := fun x _ ↦ by
    dsimp [uSyn, ΘStar]
    rw [ReluResNet.evalEuclidScalar_def, eval_zeroPaperHelmholtzResNet, Pi.zero_apply, zero_add,
      one_mul]
  have hcons := helmholtz_consensus_nash_and_minOn (uSyn := uSyn) zero_le_one zero_le_one
    obsX hdom heq
  exact ⟨hQ2, heq, hcons.2.2.2.1, hcons.2.2.2.2.2⟩

/-- At `(paperHelmholtzParams, zeroPaperHelmholtzResNet)`, `helmholtzIntLoss` equals `π²`. -/
theorem helmholtzIntLoss_zeroPaperHelmholtzResNet :
    helmholtzIntLoss zeroPaperHelmholtzResNet paperHelmholtzParams = Real.pi ^ 2 := by
  rw [helmholtzIntLoss_apply, helmholtzGalerkinPhy_paperHelmholtzParams]
  have hfun : (fun x ↦ ‖zeroPaperHelmholtzResNet.evalEuclidScalar x - helmholtzRefU x‖ ^ 2) =
      fun x ↦ helmholtzRefU x ^ 2 := by
    ext x
    rw [ReluResNet.evalEuclidScalar_def, eval_zeroPaperHelmholtzResNet, Pi.zero_apply, zero_sub,
      norm_neg, Real.norm_eq_abs, sq_abs]
  rw [hfun, integral_helmholtzRefU_sq_eq_pi_sq]

/-- Strict positivity (`π² ≤ helmholtzTotalLoss`, hence `0 < helmholtzTotalLoss`) at
`(paperHelmholtzParams, zeroPaperHelmholtzResNet)` for all nonnegative weights `0 ≤ α`, `0 ≤ β`. -/
theorem helmholtzTotalLoss_pos_zeroPaperHelmholtzResNet {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ) :
    Real.pi ^ 2 ≤
        helmholtzTotalLoss α β obsX obsU (paperHelmholtzParams, zeroPaperHelmholtzResNet) ∧
      0 < helmholtzTotalLoss α β obsX obsU (paperHelmholtzParams, zeroPaperHelmholtzResNet) := by
  have hs_nn : 0 ≤ α * helmholtzSynLossMSE obsX obsU zeroPaperHelmholtzResNet :=
    mul_nonneg hα (by rw [helmholtzSynLossMSE_def]; exact synLossMSE_nonneg _ _ _ le_rfl)
  have hp_nn : 0 ≤ β * helmholtzPhyLossMSE obsX obsU paperHelmholtzParams :=
    mul_nonneg hβ (by rw [helmholtzPhyLossMSE_def]; exact phyLossMSE_nonneg _ _ _ le_rfl)
  have hle : Real.pi ^ 2 ≤
      helmholtzTotalLoss α β obsX obsU (paperHelmholtzParams, zeroPaperHelmholtzResNet) := by
    rw [helmholtzTotalLoss_def, helmholtzIntLoss_zeroPaperHelmholtzResNet]; linarith
  exact ⟨hle, (sq_pos_of_pos Real.pi_pos).trans_le hle⟩

/-- Peer-to-peer specialization (`β = 0`): the physical solver trains solely via `intLoss`. -/
theorem helmholtzPlayerOneLoss_zero_beta (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) (R : ReluResNet 2 256 1) :
    helmholtzPlayerOneLoss 0 obsX obsU Λ R = helmholtzIntLoss R Λ :=
  playerOneLoss_zero_beta _ _ _ _ obsX obsU _ _ Λ R

/-- Peer-to-peer specialization (`α = 0`): the synthetic ResNet trains solely via `intLoss`. -/
theorem helmholtzPlayerTwoLoss_zero_alpha (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (Λ : EuclideanSpace ℝ (Fin 6)) (R : ReluResNet 2 256 1) :
    helmholtzPlayerTwoLoss 0 obsX obsU Λ R = helmholtzIntLoss R Λ :=
  playerTwoLoss_zero_alpha _ _ _ _ obsX obsU _ _ Λ R

end CoupledLossesAndNash

section HelmholtzGhostEstimator

variable {Ω_prob : Type*} [MeasurableSpace Ω_prob]

/-- **Exact Unbiasedness of the `H = 200` Helmholtz Ghost-Point Estimator**: under uniform sampling
`ProbabilityTheory.cond volume helmholtzDomain` on `[-π, π]²`, the `200`-point ghost estimator has
expectation equal to `helmholtzIntLoss R Λ` for every `(Λ, R)`. -/
theorem integral_ghostIntEstimator_helmholtz {ν : Measure Ω_prob}
    {X_rv : Fin helmholtzGhostCount → Ω_prob → TauCeti.CoordinateSpace 2}
    (R : ReluResNet 2 256 1) (Λ : EuclideanSpace ℝ (Fin 6))
    (hlaw : ∀ h : Fin helmholtzGhostCount,
      HasLaw (X_rv h) (ProbabilityTheory.cond volume helmholtzDomain) ν) :
    ∫ ω, ghostIntEstimator volume helmholtzDomain helmholtzGalerkinPhy
        ReluResNet.evalEuclidScalar helmholtzGhostCount R Λ (fun h ↦ X_rv h ω) ∂ν =
      helmholtzIntLoss R Λ := by
  rw [helmholtzIntLoss_def]
  exact integral_ghostIntEstimator_eq volume_pos_and_ne_top_helmholtzDomain.1
    volume_pos_and_ne_top_helmholtzDomain.2
    (continuousOn_and_integrableOn_helmholtz Λ R).2.2.1 hlaw

/-- **Exact Variance Identity for the `H = 200` Helmholtz Ghost-Point Estimator**: since
`volume.real helmholtzDomain = 4 * π ^ 2` and `H = 200`, pairwise independent uniform ghost points
satisfy `Var(ghostIntEstimator) = (2 * π ^ 4 / 25) * Var(‖R - uPhy Λ‖²; volume[|helmholtzDomain])`
(`= ((4 * π ^ 2) ^ 2 / 200) * Var`). -/
theorem variance_ghostIntEstimator_helmholtz {ν : Measure Ω_prob}
    {X_rv : Fin helmholtzGhostCount → Ω_prob → TauCeti.CoordinateSpace 2}
    (R : ReluResNet 2 256 1) (Λ : EuclideanSpace ℝ (Fin 6))
    (hlaw : ∀ h : Fin helmholtzGhostCount,
      HasLaw (X_rv h) (ProbabilityTheory.cond volume helmholtzDomain) ν)
    (hindep : Pairwise fun h₁ h₂ : Fin helmholtzGhostCount ↦ IndepFun (X_rv h₁) (X_rv h₂) ν) :
    variance (fun ω ↦ ghostIntEstimator volume helmholtzDomain helmholtzGalerkinPhy
        ReluResNet.evalEuclidScalar helmholtzGhostCount R Λ (fun h ↦ X_rv h ω)) ν =
      (2 * Real.pi ^ 4 / 25) *
        variance (fun x ↦ ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2)
          (ProbabilityTheory.cond volume helmholtzDomain) := by
  have hv := variance_ghostIntEstimator_eq
    volume_pos_and_ne_top_helmholtzDomain.1 volume_pos_and_ne_top_helmholtzDomain.2
    hlaw hindep (continuousOn_and_integrableOn_helmholtz Λ R).2.2.2
  rw [hv, volume_real_helmholtzDomain, helmholtzGhostCount_def]; ring

/-- **Chebyshev Concentration Bound for the `H = 200` Helmholtz Ghost-Point Estimator** on
`helmholtzDomain = [-π, π]²`. -/
theorem measureReal_abs_ghostIntEstimator_helmholtz_le {ν : Measure Ω_prob}
    {X_rv : Fin helmholtzGhostCount → Ω_prob → TauCeti.CoordinateSpace 2}
    (R : ReluResNet 2 256 1) (Λ : EuclideanSpace ℝ (Fin 6))
    (hlaw : ∀ h : Fin helmholtzGhostCount,
      HasLaw (X_rv h) (ProbabilityTheory.cond volume helmholtzDomain) ν)
    (hindep : Pairwise fun h₁ h₂ : Fin helmholtzGhostCount ↦ IndepFun (X_rv h₁) (X_rv h₂) ν)
    {δ : ℝ} (hδ : 0 < δ) :
    ν.real {ω | δ ≤ |ghostIntEstimator volume helmholtzDomain helmholtzGalerkinPhy
        ReluResNet.evalEuclidScalar helmholtzGhostCount R Λ (fun h ↦ X_rv h ω) -
      helmholtzIntLoss R Λ|} ≤
      (2 * Real.pi ^ 4 *
          variance (fun x ↦ ‖R.evalEuclidScalar x - helmholtzGalerkinPhy Λ x‖ ^ 2)
            (ProbabilityTheory.cond volume helmholtzDomain)) / (25 * δ ^ 2) := by
  rw [helmholtzIntLoss_def]
  have hc := measureReal_abs_ghostIntEstimator_sub_ge_le
    volume_pos_and_ne_top_helmholtzDomain.1 volume_pos_and_ne_top_helmholtzDomain.2
    hlaw hindep (continuousOn_and_integrableOn_helmholtz Λ R).2.2.2 hδ
  refine hc.trans_eq ?_
  rw [volume_real_helmholtzDomain, helmholtzGhostCount_def]; field_simp [hδ.ne']; ring

/-- **Exact Unbiasedness of the `H = 200` Ghost-Point Estimator for `m × m` `Q₁` FEM Helmholtz**:
under uniform sampling on `helmholtzDomain = [-π, π]²`, the `200`-point estimator for
`helmholtzQ1FEMPhy m` has expectation equal to `helmholtzQ1IntLoss m R Λ`. -/
theorem integral_ghostIntEstimator_helmholtzQ1 {ν : Measure Ω_prob}
    {X_rv : Fin helmholtzGhostCount → Ω_prob → TauCeti.CoordinateSpace 2}
    (m : ℕ) (R : ReluResNet 2 256 1) (Λ : EuclideanSpace ℝ (Fin 6))
    (hlaw : ∀ h : Fin helmholtzGhostCount,
      HasLaw (X_rv h) (ProbabilityTheory.cond volume helmholtzDomain) ν) :
    ∫ ω, ghostIntEstimator volume helmholtzDomain (helmholtzQ1FEMPhy m)
        ReluResNet.evalEuclidScalar helmholtzGhostCount R Λ (fun h ↦ X_rv h ω) ∂ν =
      helmholtzQ1IntLoss m R Λ := by
  rw [helmholtzQ1IntLoss_def]
  exact integral_ghostIntEstimator_eq volume_pos_and_ne_top_helmholtzDomain.1
    volume_pos_and_ne_top_helmholtzDomain.2
    (continuousOn_and_integrableOn_helmholtzQ1 m Λ R).2.2.1 hlaw

/-- **Exact Variance Identity for `H = 200` Ghost Points with `m × m` `Q₁` FEM Helmholtz**. -/
theorem variance_ghostIntEstimator_helmholtzQ1 {ν : Measure Ω_prob}
    {X_rv : Fin helmholtzGhostCount → Ω_prob → TauCeti.CoordinateSpace 2}
    (m : ℕ) (R : ReluResNet 2 256 1) (Λ : EuclideanSpace ℝ (Fin 6))
    (hlaw : ∀ h : Fin helmholtzGhostCount,
      HasLaw (X_rv h) (ProbabilityTheory.cond volume helmholtzDomain) ν)
    (hindep : Pairwise fun h₁ h₂ : Fin helmholtzGhostCount ↦ IndepFun (X_rv h₁) (X_rv h₂) ν) :
    variance (fun ω ↦ ghostIntEstimator volume helmholtzDomain (helmholtzQ1FEMPhy m)
        ReluResNet.evalEuclidScalar helmholtzGhostCount R Λ (fun h ↦ X_rv h ω)) ν =
      (2 * Real.pi ^ 4 / 25) *
        variance (fun x ↦ ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2)
          (ProbabilityTheory.cond volume helmholtzDomain) := by
  have hv := variance_ghostIntEstimator_eq
    volume_pos_and_ne_top_helmholtzDomain.1 volume_pos_and_ne_top_helmholtzDomain.2
    hlaw hindep (continuousOn_and_integrableOn_helmholtzQ1 m Λ R).2.2.2
  rw [hv, volume_real_helmholtzDomain, helmholtzGhostCount_def]; ring

/-- **Chebyshev Concentration Bound for `H = 200` Ghost Points with `m × m` `Q₁` FEM Helmholtz**. -/
theorem measureReal_abs_ghostIntEstimator_helmholtzQ1_le {ν : Measure Ω_prob}
    {X_rv : Fin helmholtzGhostCount → Ω_prob → TauCeti.CoordinateSpace 2}
    (m : ℕ) (R : ReluResNet 2 256 1) (Λ : EuclideanSpace ℝ (Fin 6))
    (hlaw : ∀ h : Fin helmholtzGhostCount,
      HasLaw (X_rv h) (ProbabilityTheory.cond volume helmholtzDomain) ν)
    (hindep : Pairwise fun h₁ h₂ : Fin helmholtzGhostCount ↦ IndepFun (X_rv h₁) (X_rv h₂) ν)
    {δ : ℝ} (hδ : 0 < δ) :
    ν.real {ω | δ ≤ |ghostIntEstimator volume helmholtzDomain (helmholtzQ1FEMPhy m)
        ReluResNet.evalEuclidScalar helmholtzGhostCount R Λ (fun h ↦ X_rv h ω) -
      helmholtzQ1IntLoss m R Λ|} ≤
      (2 * Real.pi ^ 4 *
          variance (fun x ↦ ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2)
            (ProbabilityTheory.cond volume helmholtzDomain)) / (25 * δ ^ 2) := by
  rw [helmholtzQ1IntLoss_def]
  have hc := measureReal_abs_ghostIntEstimator_sub_ge_le
    volume_pos_and_ne_top_helmholtzDomain.1 volume_pos_and_ne_top_helmholtzDomain.2
    hlaw hindep (continuousOn_and_integrableOn_helmholtzQ1 m Λ R).2.2.2 hδ
  refine hc.trans_eq ?_
  rw [volume_real_helmholtzDomain, helmholtzGhostCount_def]; field_simp [hδ.ne']; ring

end HelmholtzGhostEstimator

end HelmholtzHYCO

end Papers.arxiv_2602_23859
