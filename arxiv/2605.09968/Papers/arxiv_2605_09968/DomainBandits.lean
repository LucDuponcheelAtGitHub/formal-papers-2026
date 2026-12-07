module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2605_09968.Sensitivity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Consolidation-Expansion Operator Mechanics: Bayesian Multi-Armed Bandits

This module formalizes the state space, tangent subspaces, regular and nonnegative-variance
domains, consolidation operator, and arm-specific Bayesian posterior expansion operator for the
Bayesian multi-armed bandit instantiation in Section 4.9 ("Bandits: Bayesian State with Posterior
Contraction and Mean Shrinkage") of Debashis Guha's preprint *"Consolidation-Expansion Operator
Mechanics: A Unified Framework for Adaptive Learning"* (`arXiv:2605.09968v2`), inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

- `BanditState`, `banditMean`, `banditVar`, `banditStateMk`, `banditCoordEquiv`: Hilbert product
  state space `ℝ^A × ℝ^A` (`L^2` product norm) storing posterior means and variances, coordinate
  projections, constructor, and coordinate equivalence.
- `banditMeanSubspace`, `banditVarSubspace`, `banditRegularDomain`, `banditNonnegVarSet`: mean and
  variance tangent submodules, open domain `{θ | ∀ b, -σ_r² < v̂_b}` of positive Bayesian
  denominators, and nonnegative-variance cone `ℝ^A × ℝ_+^A`.
- `banditQ`, `banditContractionRate`, `norm_banditQ_sub_le`, `banditQ_contractingWith`,
  `banditQ_fixedPoint_iff`, `consolidationFixedPoint_banditQ`: linear-affine consolidation operator
  with mean shrinkage `λ` toward prior `μ_p` and variance contraction `(1 + κ)⁻¹`, contraction rate
  `max (1 - λ) (1 / (1 + κ))`, Banach contraction certificate, and unique fixed point `(μ_p, 0)`.
- `banditP`, `banditP_at_zero_var`: arm-specific conjugate Gaussian posterior expansion operator
  `P_{(a, r)}` and its identity action on zero-variance states.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 ("Bandits: Bayesian State with Posterior Contraction and Mean Shrinkage",
    Equations `\eqref{eq:bayesian_expansion}` and `\eqref{eq:bandit_Q}`): `BanditState`,
    `banditMeanSubspace`, `banditVarSubspace`, `banditRegularDomain`, `banditNonnegVarSet`,
    `banditQ`, `banditContractionRate`, `banditQ_contractingWith`,
    `consolidationFixedPoint_banditQ`, `banditP`, `banditP_at_zero_var`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

/-! ### State Space, Consolidation, and Bayesian Expansion -/

section BanditSetup

/-- Canonical Bayesian bandit knowledge state space `ℝ^A × ℝ^A` equipped with the `L^2` product
Hilbert-space structure, storing posterior means `μ̂` and posterior variances `v̂ = σ̂²`. -/
abbrev BanditState (A : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin A) × EuclideanSpace ℝ (Fin A))

/-- Posterior mean vector `μ̂` of a bandit knowledge state. -/
@[expose] def banditMean {A : ℕ} (θ : BanditState A) : EuclideanSpace ℝ (Fin A) :=
  θ.fst

/-- Definitional unfolding of `banditMean`. -/
theorem banditMean_def {A : ℕ} (θ : BanditState A) : banditMean θ = θ.fst := by
  rw [banditMean]

/-- Posterior variance vector `v̂ = σ̂²` of a bandit knowledge state. -/
@[expose] def banditVar {A : ℕ} (θ : BanditState A) : EuclideanSpace ℝ (Fin A) :=
  θ.snd

/-- Definitional unfolding of `banditVar`. -/
theorem banditVar_def {A : ℕ} (θ : BanditState A) : banditVar θ = θ.snd := by
  rw [banditVar]

/-- Constructor for `BanditState A` from posterior mean `μ̂` and variance `v̂`. -/
@[expose] def banditStateMk {A : ℕ} (μhat vhat : EuclideanSpace ℝ (Fin A)) : BanditState A :=
  WithLp.toLp 2 (μhat, vhat)

/-- Definitional unfolding of `banditStateMk`. -/
theorem banditStateMk_def {A : ℕ} (μhat vhat : EuclideanSpace ℝ (Fin A)) :
    banditStateMk μhat vhat = WithLp.toLp 2 (μhat, vhat) := by
  rw [banditStateMk]

/-- Posterior mean of `banditStateMk μhat vhat`. -/
@[simp, grind =]
theorem banditMean_banditStateMk {A : ℕ} (μhat vhat : EuclideanSpace ℝ (Fin A)) :
    banditMean (banditStateMk μhat vhat) = μhat := by
  rw [banditMean_def, banditStateMk_def]; rfl

/-- Posterior variance of `banditStateMk μhat vhat`. -/
@[simp, grind =]
theorem banditVar_banditStateMk {A : ℕ} (μhat vhat : EuclideanSpace ℝ (Fin A)) :
    banditVar (banditStateMk μhat vhat) = vhat := by
  rw [banditVar_def, banditStateMk_def]; rfl

/-- Additivity of `banditMean`. -/
@[simp, grind =]
theorem banditMean_add {A : ℕ} (θ₁ θ₂ : BanditState A) :
    banditMean (θ₁ + θ₂) = banditMean θ₁ + banditMean θ₂ := by
  rw [banditMean_def, banditMean_def, banditMean_def]; rfl

/-- Additivity of `banditVar`. -/
@[simp, grind =]
theorem banditVar_add {A : ℕ} (θ₁ θ₂ : BanditState A) :
    banditVar (θ₁ + θ₂) = banditVar θ₁ + banditVar θ₂ := by
  rw [banditVar_def, banditVar_def, banditVar_def]; rfl

/-- Linearity of `banditMean` under subtraction. -/
@[simp, grind =]
theorem banditMean_sub {A : ℕ} (θ₁ θ₂ : BanditState A) :
    banditMean (θ₁ - θ₂) = banditMean θ₁ - banditMean θ₂ := by
  rw [banditMean_def, banditMean_def, banditMean_def]; rfl

/-- Linearity of `banditVar` under subtraction. -/
@[simp, grind =]
theorem banditVar_sub {A : ℕ} (θ₁ θ₂ : BanditState A) :
    banditVar (θ₁ - θ₂) = banditVar θ₁ - banditVar θ₂ := by
  rw [banditVar_def, banditVar_def, banditVar_def]; rfl

/-- Scalar homogeneity of `banditMean`. -/
@[simp, grind =]
theorem banditMean_smul {A : ℕ} (c : ℝ) (θ : BanditState A) :
    banditMean (c • θ) = c • banditMean θ := by
  rw [banditMean_def, banditMean_def]; rfl

/-- Scalar homogeneity of `banditVar`. -/
@[simp, grind =]
theorem banditVar_smul {A : ℕ} (c : ℝ) (θ : BanditState A) :
    banditVar (c • θ) = c • banditVar θ := by
  rw [banditVar_def, banditVar_def]; rfl

/-- Posterior mean of the zero state. -/
@[simp, grind =]
theorem banditMean_zero {A : ℕ} : banditMean (0 : BanditState A) = 0 := by
  rw [banditMean_def]; rfl

/-- Posterior variance of the zero state. -/
@[simp, grind =]
theorem banditVar_zero {A : ℕ} : banditVar (0 : BanditState A) = 0 := by
  rw [banditVar_def]; rfl

/-- Two bandit states are equal when their posterior mean and variance vectors agree. -/
@[local ext]
theorem banditState_ext {A : ℕ} {θ₁ θ₂ : BanditState A}
    (hμ : banditMean θ₁ = banditMean θ₂) (hv : banditVar θ₁ = banditVar θ₂) :
    θ₁ = θ₂ := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).injective
  rw [banditMean_def] at hμ
  rw [banditVar_def] at hv
  ext i <;> [exact congrArg (fun u : EuclideanSpace ℝ (Fin A) ↦ u i) hμ;
    exact congrArg (fun u : EuclideanSpace ℝ (Fin A) ↦ u i) hv]

/-- Squared `L^2` product norm decomposition `‖θ‖² = ‖banditMean θ‖² + ‖banditVar θ‖²`. -/
theorem banditState_norm_sq {A : ℕ} (θ : BanditState A) :
    ‖θ‖ ^ 2 = ‖banditMean θ‖ ^ 2 + ‖banditVar θ‖ ^ 2 := by
  rw [banditMean_def, banditVar_def]
  exact WithLp.prod_norm_sq_eq_of_L2 θ

/-- Coordinate bound `|banditMean θ a| ≤ ‖θ‖` in the `L^2` product norm. -/
theorem abs_banditMean_le_norm {A : ℕ} (θ : BanditState A) (a : Fin A) :
    |banditMean θ a| ≤ ‖θ‖ := by
  have h1 : |banditMean θ a| ≤ ‖banditMean θ‖ :=
    (PiLp.norm_apply_le (banditMean θ) a).trans_eq' (Real.norm_eq_abs _)
  have h2 : ‖banditMean θ‖ ≤ ‖θ‖ := by
    have := banditState_norm_sq θ
    nlinarith [sq_nonneg ‖banditVar θ‖, norm_nonneg (banditMean θ), norm_nonneg θ]
  exact h1.trans h2

/-- Coordinate bound `|banditVar θ a| ≤ ‖θ‖` in the `L^2` product norm. -/
theorem abs_banditVar_le_norm {A : ℕ} (θ : BanditState A) (a : Fin A) :
    |banditVar θ a| ≤ ‖θ‖ := by
  have h1 : |banditVar θ a| ≤ ‖banditVar θ‖ :=
    (PiLp.norm_apply_le (banditVar θ) a).trans_eq' (Real.norm_eq_abs _)
  have h2 : ‖banditVar θ‖ ≤ ‖θ‖ := by
    have := banditState_norm_sq θ
    nlinarith [sq_nonneg ‖banditMean θ‖, norm_nonneg (banditVar θ), norm_nonneg θ]
  exact h1.trans h2

/-- Continuous linear equivalence identifying `BanditState A` with `(Fin A → ℝ) × (Fin A → ℝ)`. -/
@[expose] noncomputable def banditCoordEquiv (A : ℕ) :
    BanditState A ≃L[ℝ] ((Fin A → ℝ) × (Fin A → ℝ)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).trans
    ((EuclideanSpace.equiv (Fin A) ℝ).prodCongr (EuclideanSpace.equiv (Fin A) ℝ))

/-- Mean coordinate value under `banditCoordEquiv`. -/
@[simp, grind =]
theorem banditCoordEquiv_fst_apply {A : ℕ} (θ : BanditState A) (b : Fin A) :
    (banditCoordEquiv A θ).1 b = banditMean θ b := by
  simp [banditCoordEquiv, banditMean_def]

/-- Variance coordinate value under `banditCoordEquiv`. -/
@[simp, grind =]
theorem banditCoordEquiv_snd_apply {A : ℕ} (θ : BanditState A) (b : Fin A) :
    (banditCoordEquiv A θ).2 b = banditVar θ b := by
  simp [banditCoordEquiv, banditVar_def]

/-- Mean component of `(banditCoordEquiv A).symm p`. -/
@[simp, grind =]
theorem banditMean_banditCoordEquiv_symm_apply {A : ℕ}
    (p : (Fin A → ℝ) × (Fin A → ℝ)) (b : Fin A) :
    banditMean ((banditCoordEquiv A).symm p) b = p.1 b := by
  simp [banditCoordEquiv, banditMean_def]

/-- Variance component of `(banditCoordEquiv A).symm p`. -/
@[simp, grind =]
theorem banditVar_banditCoordEquiv_symm_apply {A : ℕ}
    (p : (Fin A → ℝ) × (Fin A → ℝ)) (b : Fin A) :
    banditVar ((banditCoordEquiv A).symm p) b = p.2 b := by
  simp [banditCoordEquiv, banditVar_def]

/-- The mean tangent subspace `{(dx_μ, 0) : dx_μ ∈ ℝ^A}` of `BanditState A`. -/
def banditMeanSubspace (A : ℕ) : Submodule ℝ (BanditState A) :=
  LinearMap.ker (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).toLinearMap

/-- Definitional unfolding of `banditMeanSubspace`. -/
theorem banditMeanSubspace_def (A : ℕ) :
    banditMeanSubspace A =
      LinearMap.ker
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).toLinearMap := by
  rw [banditMeanSubspace]

/-- Membership characterization for `banditMeanSubspace`. -/
@[simp, grind =]
theorem mem_banditMeanSubspace_iff {A : ℕ} (x : BanditState A) :
    x ∈ banditMeanSubspace A ↔ banditVar x = 0 := by
  rw [banditMeanSubspace_def, banditVar_def]
  rfl

/-- The variance tangent subspace `{(0, dx_v) : dx_v ∈ ℝ^A}` of `BanditState A`. -/
def banditVarSubspace (A : ℕ) : Submodule ℝ (BanditState A) :=
  LinearMap.ker (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).toLinearMap

/-- Definitional unfolding of `banditVarSubspace`. -/
theorem banditVarSubspace_def (A : ℕ) :
    banditVarSubspace A =
      LinearMap.ker
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).toLinearMap := by
  rw [banditVarSubspace]

/-- Membership characterization for `banditVarSubspace`. -/
@[simp, grind =]
theorem mem_banditVarSubspace_iff {A : ℕ} (x : BanditState A) :
    x ∈ banditVarSubspace A ↔ banditMean x = 0 := by
  rw [banditVarSubspace_def, banditMean_def]
  rfl

/-- For `x ∈ banditVarSubspace A`, `‖x‖²` equals the sum of squared variance coordinates. -/
theorem norm_sq_eq_var_of_mem_banditVarSubspace {A : ℕ} {x : BanditState A}
    (hx : x ∈ banditVarSubspace A) :
    ‖x‖ ^ 2 = ∑ a : Fin A, (banditVar x a) ^ 2 := by
  rw [banditState_norm_sq, (mem_banditVarSubspace_iff x).mp hx, norm_zero, zero_pow two_ne_zero,
    zero_add, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Open domain `{θ | ∀ b, -σ_r² < v̂_b}` on which every Bayesian denominator `v̂_b + σ_r²`
is strictly positive. -/
def banditRegularDomain {A : ℕ} (σ_r : ℝ) : Set (BanditState A) :=
  {θ | ∀ b : Fin A, -(σ_r ^ 2) < banditVar θ b}

/-- Definitional unfolding of `banditRegularDomain`. -/
theorem banditRegularDomain_def {A : ℕ} (σ_r : ℝ) :
    banditRegularDomain (A := A) σ_r = {θ | ∀ b : Fin A, -(σ_r ^ 2) < banditVar θ b} := by
  rw [banditRegularDomain]

/-- Membership characterization for `banditRegularDomain`. -/
@[simp, grind =]
theorem mem_banditRegularDomain_iff {A : ℕ} (σ_r : ℝ) (θ : BanditState A) :
    θ ∈ banditRegularDomain σ_r ↔ ∀ b : Fin A, -(σ_r ^ 2) < banditVar θ b := by
  rw [banditRegularDomain_def]; rfl

/-- The regular domain `banditRegularDomain σ_r` is open in `BanditState A`. -/
theorem isOpen_banditRegularDomain {A : ℕ} (σ_r : ℝ) :
    IsOpen (banditRegularDomain (A := A) σ_r) := by
  have heq : banditRegularDomain (A := A) σ_r =
      ⋂ b : Fin A, (fun θ : BanditState A ↦ banditVar θ b) ⁻¹' Set.Ioi (-(σ_r ^ 2)) := by
    ext θ; simp [banditRegularDomain_def]
  rw [heq]
  refine isOpen_iInter_of_finite fun b ↦ ?_
  have hcont : Continuous (fun θ : BanditState A ↦ banditVar θ b) :=
    (EuclideanSpace.proj b).continuous.comp
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).continuous
  exact isOpen_Ioi.preimage hcont

/-- Physical nonnegative-variance cone `ℝ^A × ℝ_+^A`. -/
def banditNonnegVarSet (A : ℕ) : Set (BanditState A) :=
  {θ | ∀ b : Fin A, 0 ≤ banditVar θ b}

/-- Definitional unfolding of `banditNonnegVarSet`. -/
theorem banditNonnegVarSet_def (A : ℕ) :
    banditNonnegVarSet A = {θ | ∀ b : Fin A, 0 ≤ banditVar θ b} := by
  rw [banditNonnegVarSet]

/-- Membership characterization for `banditNonnegVarSet`. -/
@[simp, grind =]
theorem mem_banditNonnegVarSet_iff {A : ℕ} (θ : BanditState A) :
    θ ∈ banditNonnegVarSet A ↔ ∀ b : Fin A, 0 ≤ banditVar θ b := by
  rw [banditNonnegVarSet_def]; rfl

/-- When `σ_r ≠ 0`, the nonnegative-variance cone is contained in `banditRegularDomain σ_r`. -/
theorem banditNonnegVarSet_subset_banditRegularDomain {A : ℕ} {σ_r : ℝ} (hσ : σ_r ≠ 0) :
    banditNonnegVarSet A ⊆ banditRegularDomain σ_r := by
  intro θ hθ b
  have hpos : 0 < σ_r ^ 2 := sq_pos_of_ne_zero hσ
  linarith [hθ b]

/-- Bandit consolidation operator `Q(μ̂, v̂) = ((1 - λ) • μ̂ + λ • μ_p, (1 + κ)⁻¹ • v̂)` shrinking
posterior means toward the prior `μ_p` and contracting posterior variances. -/
noncomputable def banditQ {A : ℕ} (lam kappa : ℝ) (μ_p : EuclideanSpace ℝ (Fin A))
    (θ : BanditState A) : BanditState A :=
  banditStateMk ((1 - lam) • banditMean θ + lam • μ_p) ((1 + kappa)⁻¹ • banditVar θ)

/-- Definitional unfolding of `banditQ`. -/
theorem banditQ_def {A : ℕ} (lam kappa : ℝ) (μ_p : EuclideanSpace ℝ (Fin A))
    (θ : BanditState A) :
    banditQ lam kappa μ_p θ =
      banditStateMk ((1 - lam) • banditMean θ + lam • μ_p) ((1 + kappa)⁻¹ • banditVar θ) := by
  rw [banditQ]

/-- Mean component of `banditQ`. -/
@[simp, grind =]
theorem banditMean_banditQ {A : ℕ} (lam kappa : ℝ) (μ_p : EuclideanSpace ℝ (Fin A))
    (θ : BanditState A) :
    banditMean (banditQ lam kappa μ_p θ) = (1 - lam) • banditMean θ + lam • μ_p := by
  rw [banditQ_def, banditMean_banditStateMk]

/-- Variance component of `banditQ`. -/
@[simp, grind =]
theorem banditVar_banditQ {A : ℕ} (lam kappa : ℝ) (μ_p : EuclideanSpace ℝ (Fin A))
    (θ : BanditState A) :
    banditVar (banditQ lam kappa μ_p θ) = (1 + kappa)⁻¹ • banditVar θ := by
  rw [banditQ_def, banditVar_banditStateMk]

/-- Contraction rate `ρ = max (1 - λ) (1 / (1 + κ))` of `banditQ`. -/
noncomputable def banditContractionRate (lam kappa : ℝ) : ℝ :=
  max (1 - lam) (1 / (1 + kappa))

/-- Definitional unfolding of `banditContractionRate`. -/
theorem banditContractionRate_def (lam kappa : ℝ) :
    banditContractionRate lam kappa = max (1 - lam) (1 / (1 + kappa)) := by
  rw [banditContractionRate]

/-- Nonnegativity of `banditContractionRate lam kappa` whenever `lam ≤ 1`. -/
theorem banditContractionRate_nonneg {lam kappa : ℝ} (hlam1 : lam ≤ 1) :
    0 ≤ banditContractionRate lam kappa := by
  rw [banditContractionRate_def]
  exact le_max_of_le_left (sub_nonneg.mpr hlam1)

/-- Strict contractivity `banditContractionRate lam kappa < 1` when `0 < lam` and `0 < kappa`. -/
theorem banditContractionRate_lt_one {lam kappa : ℝ} (hlam0 : 0 < lam) (hkap : 0 < kappa) :
    banditContractionRate lam kappa < 1 := by
  rw [banditContractionRate_def]
  refine max_lt (by linarith) ?_
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Lipschitz bound for `banditQ` in the `L^2` product norm with constant
`banditContractionRate lam kappa` when `lam ≤ 1` and `0 ≤ kappa`. -/
theorem norm_banditQ_sub_le {A : ℕ} {lam kappa : ℝ} (hlam1 : lam ≤ 1)
    (hkap : 0 ≤ kappa) (μ_p : EuclideanSpace ℝ (Fin A)) (θ₁ θ₂ : BanditState A) :
    ‖banditQ lam kappa μ_p θ₁ - banditQ lam kappa μ_p θ₂‖ ≤
      banditContractionRate lam kappa * ‖θ₁ - θ₂‖ := by
  set ρ := banditContractionRate lam kappa
  have hρ0 : 0 ≤ ρ := banditContractionRate_nonneg hlam1
  have h1lam : |1 - lam| ≤ ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlam1)]
    exact le_max_left _ _
  have h1kap : |(1 + kappa)⁻¹| ≤ ρ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith)), ← one_div]
    exact le_max_right _ _
  have hdiff_μ : banditMean (banditQ lam kappa μ_p θ₁ - banditQ lam kappa μ_p θ₂) =
      (1 - lam) • (banditMean θ₁ - banditMean θ₂) := by
    ext a; simp only [banditMean_sub, banditMean_banditQ, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hdiff_v : banditVar (banditQ lam kappa μ_p θ₁ - banditQ lam kappa μ_p θ₂) =
      (1 + kappa)⁻¹ • (banditVar θ₁ - banditVar θ₂) := by
    ext a; simp only [banditVar_sub, banditVar_banditQ, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hsq : ‖banditQ lam kappa μ_p θ₁ - banditQ lam kappa μ_p θ₂‖ ^ 2 ≤
      (ρ * ‖θ₁ - θ₂‖) ^ 2 := by
    rw [banditState_norm_sq, hdiff_μ, hdiff_v, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, banditState_norm_sq, mul_add]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (1 - lam)]) h1lam) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (1 + kappa)⁻¹]) h1kap) (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hρ0 (norm_nonneg _))] at hsqrt

/-- When `0 < lam ≤ 1` and `0 < kappa`, `banditQ lam kappa μ_p` is `ContractingWith` rate
`banditContractionRate lam kappa`. -/
theorem banditQ_contractingWith {A : ℕ} {lam kappa : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hkap : 0 < kappa) (μ_p : EuclideanSpace ℝ (Fin A)) :
    ContractingWith
      ⟨banditContractionRate lam kappa, banditContractionRate_nonneg hlam1⟩
      (banditQ lam kappa μ_p) :=
  contractingWith_of_norm_le (banditQ lam kappa μ_p)
    (banditContractionRate_nonneg hlam1) (banditContractionRate_lt_one hlam0 hkap)
    (norm_banditQ_sub_le hlam1 hkap.le μ_p)

/-- Fixed points of `banditQ` coincide with `θ★ = (μ_p, 0)`. -/
theorem banditQ_fixedPoint_iff {A : ℕ} {lam kappa : ℝ} (hlam : lam ≠ 0) (hkap : kappa ≠ 0)
    (hkap1 : 1 + kappa ≠ 0) (μ_p : EuclideanSpace ℝ (Fin A)) (θ : BanditState A) :
    banditQ lam kappa μ_p θ = θ ↔ θ = banditStateMk μ_p 0 := by
  constructor
  · intro h
    have hμ : (1 - lam) • banditMean θ + lam • μ_p = banditMean θ := by
      simpa using congrArg banditMean h
    have hv : (1 + kappa)⁻¹ • banditVar θ = banditVar θ := by
      simpa using congrArg banditVar h
    ext a
    · have hμa := congrArg (fun u : EuclideanSpace ℝ (Fin A) ↦ u a) hμ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hμa
      have : lam * (banditMean θ a - μ_p a) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hlam
      · exact sub_eq_zero.mp h0
    · have hva := congrArg (fun u : EuclideanSpace ℝ (Fin A) ↦ u a) hv
      simp only [PiLp.smul_apply, smul_eq_mul, banditVar_banditStateMk, PiLp.zero_apply] at hva ⊢
      have : (1 + kappa)⁻¹ * banditVar θ a = banditVar θ a := hva
      have hmul : banditVar θ a = (1 + kappa) * banditVar θ a :=
        (inv_mul_eq_iff_eq_mul₀ hkap1).mp this
      have : kappa * banditVar θ a = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hkap
      · exact h0
  · rintro rfl
    ext a <;> simp [banditQ_def]
    ring

/-- The unique consolidation fixed point `consolidationFixedPoint` of `banditQ` is `(μ_p, 0)`. -/
theorem consolidationFixedPoint_banditQ {A : ℕ} {lam kappa : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hkap : 0 < kappa) (μ_p : EuclideanSpace ℝ (Fin A)) :
    consolidationFixedPoint (banditQ lam kappa μ_p)
      (banditContractionRate_nonneg hlam1) (banditContractionRate_lt_one hlam0 hkap)
      (norm_banditQ_sub_le hlam1 hkap.le μ_p) = banditStateMk μ_p 0 := by
  symm
  refine consolidationFixedPoint_unique (banditQ lam kappa μ_p)
    (banditContractionRate_nonneg hlam1) (banditContractionRate_lt_one hlam0 hkap)
    (norm_banditQ_sub_le hlam1 hkap.le μ_p) ?_
  exact (banditQ_fixedPoint_iff hlam0.ne' hkap.ne' (by linarith) μ_p _).mpr rfl

/-- Arm-specific Bayesian posterior expansion operator `P_{(a, r)}` updating coordinate `a` to
`((μ̂_a σ_r² + r v̂_a) / (v̂_a + σ_r²), (v̂_a σ_r²) / (v̂_a + σ_r²))` and leaving all `b ≠ a`
unchanged. -/
noncomputable def banditP {A : ℕ} (σ_r : ℝ) (e : Fin A × ℝ) (θ : BanditState A) :
    BanditState A :=
  banditStateMk
    (WithLp.toLp 2 fun b ↦
      if b = e.1 then (banditMean θ b * σ_r ^ 2 + e.2 * banditVar θ b) / (banditVar θ b + σ_r ^ 2)
      else banditMean θ b)
    (WithLp.toLp 2 fun b ↦
      if b = e.1 then (banditVar θ b * σ_r ^ 2) / (banditVar θ b + σ_r ^ 2)
      else banditVar θ b)

/-- Definitional unfolding of `banditP`. -/
theorem banditP_def {A : ℕ} (σ_r : ℝ) (e : Fin A × ℝ) (θ : BanditState A) :
    banditP σ_r e θ =
      banditStateMk
        (WithLp.toLp 2 fun b ↦
          if b = e.1 then
            (banditMean θ b * σ_r ^ 2 + e.2 * banditVar θ b) / (banditVar θ b + σ_r ^ 2)
          else banditMean θ b)
        (WithLp.toLp 2 fun b ↦
          if b = e.1 then (banditVar θ b * σ_r ^ 2) / (banditVar θ b + σ_r ^ 2)
          else banditVar θ b) := by
  rw [banditP]

/-- Coordinatewise posterior mean update under `banditP`. -/
@[simp, grind =]
theorem banditMean_banditP_apply {A : ℕ} (σ_r : ℝ) (e : Fin A × ℝ) (θ : BanditState A)
    (b : Fin A) :
    banditMean (banditP σ_r e θ) b =
      if b = e.1 then (banditMean θ b * σ_r ^ 2 + e.2 * banditVar θ b) / (banditVar θ b + σ_r ^ 2)
      else banditMean θ b := by
  rw [banditP_def, banditMean_banditStateMk, PiLp.toLp_apply]

/-- Coordinatewise posterior variance update under `banditP`. -/
@[simp, grind =]
theorem banditVar_banditP_apply {A : ℕ} (σ_r : ℝ) (e : Fin A × ℝ) (θ : BanditState A)
    (b : Fin A) :
    banditVar (banditP σ_r e θ) b =
      if b = e.1 then (banditVar θ b * σ_r ^ 2) / (banditVar θ b + σ_r ^ 2)
      else banditVar θ b := by
  rw [banditP_def, banditVar_banditStateMk, PiLp.toLp_apply]

/-- At zero variance (`v̂ = 0`) with `σ_r ≠ 0`, `banditP σ_r e θ = θ` identically. -/
theorem banditP_at_zero_var {A : ℕ} {σ_r : ℝ} (hσ : σ_r ≠ 0) (e : Fin A × ℝ)
    {θ : BanditState A} (hv : banditVar θ = 0) :
    banditP σ_r e θ = θ := by
  have hσ2 : σ_r ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  ext b
  · rw [banditMean_banditP_apply, hv]
    split_ifs <;> simp [hσ2]
  · rw [banditVar_banditP_apply, hv]
    split_ifs <;> simp

end BanditSetup

end Papers.arxiv_2605_09968
