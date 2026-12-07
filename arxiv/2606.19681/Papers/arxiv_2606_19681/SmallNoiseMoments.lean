module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Uniqueness
public import Papers.arxiv_2606_19681.DetFlow

import PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderLp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Small-Noise Smoothness Data and Fourth-Moment Perturbation Bound

Formalization of the first part of Section 3.5 of Shingyu Leung's preprint *A Moment-Based
Eulerian Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows*
(`arXiv:2606.19681v1`), establishing:

1. **Smoothness and interior-trajectory assumptions** (Assumption 3.8):
   `Papers.«arxiv-2606.19681».TrajectoryInDomain`,
   `Papers.«arxiv-2606.19681».SmoothSmallNoiseFlowData`, quadratic spatial Taylor remainder for
   `u`, and clamped small-noise SDE coefficients `smallNoiseDrift` / `smallNoiseDiff`.
2. **Small-noise fourth-moment deviation bound**:
   `E[‖X_t^ε - x(t)‖⁴] ≤ C_Y ε⁴`
   (`Papers.«arxiv-2606.19681».integral_norm_sub_detFlow_pow_four_le`) via the Burkholder–Davis–
   Gundy `L⁴` inequality and Grönwall's inequality.

All results are proved under standard Lean axioms.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.5
  (Assumption 3.8 and the fourth-moment step of Theorem 3.9).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal InnerProductSpace Interval Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Assumption 3.8: Smoothness, Interior Trajectory, and Taylor Remainder -/

section SmoothnessAssumption

variable {d m : ℕ}

/-- Interior-trajectory condition from Assumption 3.8: the deterministic trajectory
`t ↦ detFlow u 0 T 0 x₀ t` remains inside `Ω` for all `t ∈ [0, T]`. -/
def TrajectoryInDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ Icc 0 T, detFlow u 0 T 0 x₀ t ∈ Ω

/-- Unfolded definition of `TrajectoryInDomain`. -/
theorem trajectoryInDomain_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    TrajectoryInDomain Ω u T x₀ = (∀ t ∈ Icc 0 T, detFlow u 0 T 0 x₀ t ∈ Ω) := by rfl

/-- Characterization of `TrajectoryInDomain`. -/
@[grind =]
theorem trajectoryInDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    TrajectoryInDomain Ω u T x₀ ↔ ∀ t ∈ Icc 0 T, detFlow u 0 T 0 x₀ t ∈ Ω := by rfl

/-- Regularity and uniform derivative-bound data for Assumption 3.8 on `ℝᵈ × [0, T]`:
`u` and `B` are jointly continuous, `u(·, τ)` is `C²` in space with jointly continuous first
spatial Fréchet derivative and uniformly bounded first and second spatial Fréchet derivatives, and
`B` is uniformly bounded and uniformly spatially Lipschitz. -/
structure SmoothSmallNoiseFlowData (d m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ) where
  /-- Joint continuity of the drift `u` on `ℝᵈ × [0, T]`. -/
  u_continuousOn : ContinuousOn (uncurry u) (univ ×ˢ Icc 0 T)
  /-- Spatial `C²` smoothness of `u(·, τ)` for every `τ ∈ [0, T]`. -/
  u_contDiff_space : ∀ τ ∈ Icc 0 T, ContDiff ℝ 2 (fun x ↦ u x τ)
  /-- Joint continuity of the spatial Fréchet derivative `D_x u` on `[0, T] × ℝᵈ`. -/
  fderiv_u_continuousOn : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc 0 T ×ˢ univ)
  /-- Uniform bound constant for `‖D_x u‖` on `ℝᵈ × [0, T]`. -/
  Ku : ℝ
  /-- Nonnegativity of `Ku`. -/
  Ku_nonneg : 0 ≤ Ku
  /-- Uniform bound `‖D_x u(x, τ)‖ ≤ Ku` on `ℝᵈ × [0, T]`. -/
  fderiv_u_norm_le : ∀ x, ∀ τ ∈ Icc 0 T, ‖fderiv ℝ (fun z ↦ u z τ) x‖ ≤ Ku
  /-- Uniform bound constant for `‖D²_x u‖` on `ℝᵈ × [0, T]`. -/
  Mu : ℝ
  /-- Nonnegativity of `Mu`. -/
  Mu_nonneg : 0 ≤ Mu
  /-- Uniform bound `‖D²_x u(x, τ)‖ ≤ Mu` on `ℝᵈ × [0, T]`. -/
  second_fderiv_u_norm_le : ∀ x, ∀ τ ∈ Icc 0 T,
    ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x‖ ≤ Mu
  /-- Joint continuity of the diffusion coefficient `B` on `ℝᵈ × [0, T]`. -/
  B_continuousOn : ContinuousOn (uncurry B) (univ ×ˢ Icc 0 T)
  /-- Uniform entrywise bound constant for `B` on `ℝᵈ × [0, T]`. -/
  Bmax : ℝ
  /-- Nonnegativity of `Bmax`. -/
  Bmax_nonneg : 0 ≤ Bmax
  /-- Uniform entrywise bound `|B(x, τ)_{i, k}| ≤ Bmax` on `ℝᵈ × [0, T]`. -/
  B_entry_le : ∀ x, ∀ τ ∈ Icc 0 T, ∀ i k, |B x τ i k| ≤ Bmax
  /-- Uniform spatial Lipschitz constant for entries of `B` on `ℝᵈ × [0, T]`. -/
  LB : ℝ
  /-- Nonnegativity of `LB`. -/
  LB_nonneg : 0 ≤ LB
  /-- Uniform spatial Lipschitz bound `|B(x, τ)_{i, k} - B(y, τ)_{i, k}| ≤ LB ‖x - y‖`. -/
  B_entry_lip : ∀ τ ∈ Icc 0 T, ∀ x y i k, |B x τ i k - B y τ i k| ≤ LB * ‖x - y‖

/-- Domain-local regularity data for Assumption 3.8 on an open spatial domain `Ω × [0, T]`:
`u` and `B` are jointly continuous on `Ω × [0, T]`, `u(·, τ)` is `C²` on `Ω` with jointly
continuous `D_x u`, `D²_x u` is bounded on every compact `K × [0, T]` (`K ⊆ Ω`), and `B` is
spatially Lipschitz on every compact `K ⊆ Ω` uniformly over `τ ∈ [0, T]`. No boundedness or
regularity is assumed outside `Ω`. -/
structure DomainSmoothSmallNoiseFlowData (d m : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ) where
  /-- Openness of the spatial domain `Ω`. -/
  Ω_open : IsOpen Ω
  /-- Joint continuity of the drift `u` on `Ω × [0, T]`. -/
  u_continuousOn : ContinuousOn (uncurry u) (Ω ×ˢ Icc 0 T)
  /-- Spatial `C²` smoothness of `u(·, τ)` on `Ω` for every `τ ∈ [0, T]`. -/
  u_contDiff_space : ∀ τ ∈ Icc 0 T, ContDiffOn ℝ 2 (fun x ↦ u x τ) Ω
  /-- Joint continuity of the spatial Fréchet derivative `D_x u` on `[0, T] × Ω`. -/
  fderiv_u_continuousOn : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc 0 T ×ˢ Ω)
  /-- Uniform bound for `‖D²_x u(x, τ)‖` on every compact `K × [0, T]` with `K ⊆ Ω`. -/
  second_fderiv_u_loc_bound : ∀ K ⊆ Ω, IsCompact K →
    ∃ M_u : ℝ, 0 ≤ M_u ∧
      ∀ x ∈ K, ∀ τ ∈ Icc 0 T, ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x‖ ≤ M_u
  /-- Joint continuity of the diffusion coefficient `B` on `Ω × [0, T]`. -/
  B_continuousOn : ContinuousOn (uncurry B) (Ω ×ˢ Icc 0 T)
  /-- Spatial Lipschitz bound for entries of `B` on every compact `K ⊆ Ω` uniformly in `τ`. -/
  B_loc_lip : ∀ K ⊆ Ω, IsCompact K →
    ∃ L_B : ℝ, 0 ≤ L_B ∧ ∀ τ ∈ Icc 0 T, ∀ x ∈ K, ∀ y ∈ K, ∀ i k,
      |B x τ i k - B y τ i k| ≤ L_B * ‖x - y‖

/-- Every global `SmoothSmallNoiseFlowData` induces `DomainSmoothSmallNoiseFlowData` on
`Set.univ`. -/
theorem SmoothSmallNoiseFlowData.toDomain
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ}
    (hdata : SmoothSmallNoiseFlowData d m u B T) :
    DomainSmoothSmallNoiseFlowData d m Set.univ u B T where
  Ω_open := isOpen_univ
  u_continuousOn := hdata.u_continuousOn
  u_contDiff_space τ hτ := (hdata.u_contDiff_space τ hτ).contDiffOn
  fderiv_u_continuousOn := hdata.fderiv_u_continuousOn
  second_fderiv_u_loc_bound _ _ _ :=
    ⟨hdata.Mu, hdata.Mu_nonneg, fun x _ τ hτ ↦ hdata.second_fderiv_u_norm_le x τ hτ⟩
  B_continuousOn := hdata.B_continuousOn
  B_loc_lip _ _ _ :=
    ⟨hdata.LB, hdata.LB_nonneg, fun τ hτ x _ y _ i k ↦ hdata.B_entry_lip τ hτ x y i k⟩

/-- Local deterministic trajectory predicate inside `interior Ω` on `[0, T]` starting from `x₀`,
defined solely via the integral equation inside `Ω` without global well-posedness of `u`. -/
def IsLocalDetTrajectory (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ T ∧ ContinuousOn γ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, γ t ∈ interior Ω) ∧
    (∀ t ∈ Icc 0 T, γ t = x₀ + ∫ s in (0 : ℝ)..t, u (γ s) s)

/-- Unfolded definition of `IsLocalDetTrajectory`. -/
theorem isLocalDetTrajectory_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLocalDetTrajectory Ω u T x₀ γ =
      (0 ≤ T ∧ ContinuousOn γ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, γ t ∈ interior Ω) ∧
        (∀ t ∈ Icc 0 T, γ t = x₀ + ∫ s in (0 : ℝ)..t, u (γ s) s)) := by rfl

/-- Characterization of `IsLocalDetTrajectory`. -/
@[grind =]
theorem isLocalDetTrajectory_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsLocalDetTrajectory Ω u T x₀ γ ↔
      0 ≤ T ∧ ContinuousOn γ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, γ t ∈ interior Ω) ∧
        (∀ t ∈ Icc 0 T, γ t = x₀ + ∫ s in (0 : ℝ)..t, u (γ s) s) := by rfl

/-- Existence of a deterministic trajectory from `x₀` remaining in `interior Ω` on `[0, T]`
(Assumption 3.8). -/
def HasDetTrajectoryInDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), IsLocalDetTrajectory Ω u T x₀ γ

/-- Unfolded definition of `HasDetTrajectoryInDomain`. -/
theorem hasDetTrajectoryInDomain_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasDetTrajectoryInDomain Ω u T x₀ =
      (∃ γ : ℝ → EuclideanSpace ℝ (Fin d), IsLocalDetTrajectory Ω u T x₀ γ) := by rfl

/-- Characterization of `HasDetTrajectoryInDomain`. -/
@[grind =]
theorem hasDetTrajectoryInDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    HasDetTrajectoryInDomain Ω u T x₀ ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), IsLocalDetTrajectory Ω u T x₀ γ := by rfl

/-- Global linear drift growth and bounded diffusion on `ℝᵈ × [0, T]`, ensuring global SDE
solutions `Xε` possess finite fourth moments outside the exit event. -/
def HasLinearGrowthOn
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (T C_lin : ℝ) : Prop :=
  0 ≤ C_lin ∧
  (∀ x, ∀ τ ∈ Icc 0 T, ‖u x τ‖ ≤ C_lin * (1 + ‖x‖)) ∧
  (∀ x, ∀ τ ∈ Icc 0 T, ∀ i k, |B x τ i k| ≤ C_lin)

/-- Unfolded definition of `HasLinearGrowthOn`. -/
theorem hasLinearGrowthOn_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (T C_lin : ℝ) :
    HasLinearGrowthOn u B T C_lin =
      (0 ≤ C_lin ∧
       (∀ x, ∀ τ ∈ Icc 0 T, ‖u x τ‖ ≤ C_lin * (1 + ‖x‖)) ∧
       (∀ x, ∀ τ ∈ Icc 0 T, ∀ i k, |B x τ i k| ≤ C_lin)) := by rfl

/-- Characterization of `HasLinearGrowthOn`. -/
@[grind =]
theorem hasLinearGrowthOn_iff
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {T C_lin : ℝ} :
    HasLinearGrowthOn u B T C_lin ↔
      0 ≤ C_lin ∧
      (∀ x, ∀ τ ∈ Icc 0 T, ‖u x τ‖ ≤ C_lin * (1 + ‖x‖)) ∧
      (∀ x, ∀ τ ∈ Icc 0 T, ∀ i k, |B x τ i k| ≤ C_lin) := by rfl

/-- Uniform spatial Lipschitz bound for `u` deduced from `SmoothSmallNoiseFlowData`. -/
theorem SmoothSmallNoiseFlowData.u_lipschitz
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ}
    (hdata : SmoothSmallNoiseFlowData d m u B T) {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖u x τ - u y τ‖ ≤ hdata.Ku * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ ((hdata.u_contDiff_space τ hτ).differentiable (by simp)) z)
    (fun z _ ↦ hdata.fderiv_u_norm_le z τ hτ) (mem_univ y) (mem_univ x)

/-- Quadratic spatial Taylor remainder bound for `u` deduced from `SmoothSmallNoiseFlowData`:
`‖u(x, τ) - u(y, τ) - D_x u(y, τ)(x - y)‖ ≤ (M_u / 2) ‖x - y‖²`. -/
theorem SmoothSmallNoiseFlowData.u_taylor_remainder
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ}
    (hdata : SmoothSmallNoiseFlowData d m u B T) {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖u x τ - u y τ - fderiv ℝ (fun z ↦ u z τ) y (x - y)‖ ≤
      (hdata.Mu / 2) * ‖x - y‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ u z τ
  let Df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fderiv ℝ f
  have hf_c2 : ContDiff ℝ 2 f := hdata.u_contDiff_space τ hτ
  have hDf_diff : ∀ z, DifferentiableAt ℝ Df z :=
    fun z ↦ ((hf_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) z
  let v : EuclideanSpace ℝ (Fin d) := x - y
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ y + s • v
  have hγ_deriv (s : ℝ) : HasDerivAt γ v s := by
    have h := ((hasDerivAt_id' s).smul_const v).const_add y
    simpa only [one_smul] using h
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ f (γ s) - f y - s • (Df y v)
  have hg_deriv (s : ℝ) : HasDerivAt g ((Df (γ s) - Df y) v) s := by
    have h1 : HasDerivAt (fun r ↦ f (γ r)) (Df (γ s) v) s :=
      (((hf_c2.differentiable (by simp)) (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
    have h2 : HasDerivAt (fun r : ℝ ↦ r • Df y v) (Df y v) s := by
      have h := (hasDerivAt_id' s).smul_const (Df y v)
      simpa only [one_smul] using h
    have h3 : HasDerivAt g (Df (γ s) v - Df y v) s := (h1.sub_const (f y)).sub h2
    exact h3.congr_deriv (by simp)
  have hg'_cont : Continuous (fun s ↦ (Df (γ s) - Df y) v) :=
    (((hf_c2.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).clm_apply continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
    (hg'_cont.intervalIntegrable 0 1)
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = f x - f y - Df y v := by simp [g, γ, v]
  rw [hg1, hg0, sub_zero] at hint; rw [← hint]
  have hbound : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(Df (γ s) - Df y) v‖ ≤ hdata.Mu * ‖v‖ ^ 2 * s := by
    intro s hs
    have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hDf_diff z) (fun z _ ↦ hdata.second_fderiv_u_norm_le z τ hτ)
      (mem_univ y) (mem_univ (γ s))
    have hdist : ‖γ s - y‖ = s * ‖v‖ := by simp [γ, norm_smul, Real.norm_of_nonneg hs.1.le]
    calc ‖(Df (γ s) - Df y) v‖
        ≤ ‖Df (γ s) - Df y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (hdata.Mu * ‖γ s - y‖) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = hdata.Mu * ‖v‖ ^ 2 * s := by rw [hdist]; ring
  calc ‖∫ s in (0 : ℝ)..1, (Df (γ s) - Df y) v‖
      ≤ ∫ s in (0 : ℝ)..1, hdata.Mu * ‖v‖ ^ 2 * s :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (.of_forall hbound) ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    _ = (hdata.Mu / 2) * ‖v‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring

/-- Clamped small-noise drift `(τ, x) ↦ u(x, projIcc 0 T τ)` on `[0, T]`. -/
noncomputable def smallNoiseDrift
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ)

/-- Unfolded definition of `smallNoiseDrift`. -/
theorem smallNoiseDrift_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    smallNoiseDrift u T τ x = u x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ) := by rfl

/-- Coordinate evaluation of `smallNoiseDrift`. -/
@[simp, grind =]
theorem smallNoiseDrift_apply
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    smallNoiseDrift u T τ x i = u x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ) i := by rfl

/-- Clamped small-noise diffusion `(τ, x) ↦ ε • B(x, projIcc 0 T τ)` on `[0, T]`. -/
noncomputable def smallNoiseDiff
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (ε : ℝ) (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin m) ℝ :=
  ε • B x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ)

/-- Unfolded definition of `smallNoiseDiff`. -/
theorem smallNoiseDiff_def
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (ε : ℝ) (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    smallNoiseDiff B T ε τ x = ε • B x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ) := by rfl

/-- Entrywise evaluation of `smallNoiseDiff`. -/
@[simp, grind =]
theorem smallNoiseDiff_apply
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (ε : ℝ) (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (k : Fin m) :
    smallNoiseDiff B T ε τ x i k =
      ε * B x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ) i k := by rfl

end SmoothnessAssumption

/-! ### 2. Small-Noise Fourth-Moment Deviation Estimate -/

section FourthMomentBound

variable {d m : ℕ}

/-- Globally extended deterministic flow obtained by clamping the time argument of `u` to `[0, T]`.
Agrees with `detFlow u 0 T 0 x₀` on `[0, T]`. -/
noncomputable def clampedDetFlow
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  ODE.nonautFlowGlobal (fun τ x ↦ u x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ)) 0 x₀

/-- Unfolded definition of `clampedDetFlow`. -/
theorem clampedDetFlow_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    clampedDetFlow u T x₀ =
      ODE.nonautFlowGlobal (fun τ x ↦ u x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ)) 0 x₀ := by rfl

/-- Regularity, integral equation, and agreement on `[0, T]` with `detFlow` for
`clampedDetFlow`. -/
theorem clampedDetFlow_spec
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (clampedDetFlow u T x₀) ∧
    (∀ t : ℝ, clampedDetFlow u T x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t, u (clampedDetFlow u T x₀ s) (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)) ∧
    (∀ t ∈ Icc (0 : ℝ) (T : ℝ), clampedDetFlow u T x₀ t = detFlow u 0 (T : ℝ) 0 x₀ t) := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun τ x ↦ u x (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ)
  have hproj : Continuous fun τ : ℝ ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hF_cont : Continuous (uncurry F) :=
    hdata.u_continuousOn.comp_continuous (continuous_snd.prodMk (hproj.comp continuous_fst))
      fun p ↦ ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1).2⟩
  have hF_lip : ∀ τ : ℝ, ∀ x y, ‖F τ x - F τ y‖ ≤ hdata.Ku * ‖x - y‖ :=
    fun τ x y ↦ hdata.u_lipschitz (Set.projIcc 0 (T : ℝ) T.coe_nonneg τ).2 x y
  have hderiv : ∀ t : ℝ, HasDerivAt (clampedDetFlow u T x₀) (F t (clampedDetFlow u T x₀ t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 x₀
  have hcont : Continuous (clampedDetFlow u T x₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  refine ⟨hcont, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hgc : Continuous fun s : ℝ ↦ F s (clampedDetFlow u T x₀ s) :=
      hF_cont.comp (continuous_id.prodMk hcont)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hgc.intervalIntegrable 0 t)
    dsimp only [clampedDetFlow] at hint; rw [ODE.nonautFlowGlobal_init] at hint
    exact eq_add_of_sub_eq' hint.symm
  · have ht₀ : (0 : ℝ) ∈ Icc 0 (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
    dsimp only [clampedDetFlow]
    rw [ODE.nonautFlowGlobal_eq_nonautFlow ht₀ ht hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x₀]
    refine eq_detFlow_of_hasDerivAt ht₀ hdata.u_continuousOn
      (fun τ hτ x y ↦ hdata.u_lipschitz hτ x y)
      (ODE.continuousOn_nonautFlow ht₀ hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x₀)
      (ODE.nonautFlow_init _ ht₀ x₀) (fun r hr ↦ ?_) ht
    simpa only [F, Set.projIcc_of_mem T.coe_nonneg (Ioo_subset_Icc_self hr)] using
      ODE.hasDerivAt_nonautFlow ht₀ hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x₀ hr

/-- Coordinatewise `nnvolume` integral equation for `clampedDetFlow`. -/
theorem clampedDetFlow_coord_eq_integral
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (i : Fin d) :
    clampedDetFlow u T x₀ t i =
      x₀ i + ∫ s in Set.Ioc 0 t, smallNoiseDrift u T s (clampedDetFlow u T x₀ s) i ∂nnvolume := by
  obtain ⟨hcont, hint, _⟩ := clampedDetFlow_spec hdata x₀
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hint (t : ℝ))
  rw [PiLp.add_apply] at h1
  have hproj : Continuous fun s : ℝ ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hgc : Continuous fun s : ℝ ↦
      u (clampedDetFlow u T x₀ s) (Set.projIcc 0 (T : ℝ) T.coe_nonneg s) :=
    hdata.u_continuousOn.comp_continuous (hcont.prodMk hproj) fun s ↦
      ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg s).2⟩
  have hcomm : (∫ s in (0 : ℝ)..(t : ℝ),
      u (clampedDetFlow u T x₀ s) (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)) i =
      ∫ s in (0 : ℝ)..(t : ℝ),
        u (clampedDetFlow u T x₀ s) (Set.projIcc 0 (T : ℝ) T.coe_nonneg s) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
      (hgc.intervalIntegrable 0 (t : ℝ))).symm
  have hnn : ∫ s in (0 : ℝ)..(t : ℝ),
      u (clampedDetFlow u T x₀ s) (Set.projIcc 0 (T : ℝ) T.coe_nonneg s) i =
      ∫ s in Set.Ioc 0 t, smallNoiseDrift u T s (clampedDetFlow u T x₀ s) i ∂nnvolume := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
    simp only [timeMeasure_def, nnvolume_def, smallNoiseDrift_apply]
  rwa [hcomm, hnn] at h1

/-- Continuity on `[0, T]` of the running supremum `r ↦ sSup (f '' Icc 0 r.toNNReal)` for any
continuous `f : ℝ≥0 → ℝ`. -/
theorem continuousOn_sSup_Icc_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ ↦ sSup (f '' Icc 0 r.toNNReal)) (Icc 0 (T : ℝ)) := by
  let F : ℝ≥0 → ℝ := fun t ↦ sSup (f '' Icc 0 t)
  have hF_mono : Monotone F := fun s t hst ↦
    csSup_le_csSup (isCompact_Icc.image hf).bddAbove ⟨f 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
      (image_mono (Icc_subset_Icc_right hst))
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]; intro t ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hf t (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun s hst ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
    have hdiff {a b : ℝ≥0} (ha : dist a t < δ) (hb : dist b t < δ) : F b - F a < ε := by
      have hb_le : F b ≤ max (F a) (f t + ε / 2) := by
        refine csSup_le ⟨f 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        rcases le_or_gt u a with hua | hau
        · exact le_max_of_le_left
            (le_csSup (isCompact_Icc.image hf).bddAbove ⟨u, ⟨zero_le, hua⟩, rfl⟩)
        · have hut : dist u t < δ := by
            rw [NNReal.dist_eq, abs_lt] at ha hb ⊢
            exact ⟨lt_of_lt_of_le ha.1 (sub_le_sub_right (NNReal.coe_le_coe.mpr hau.le) _),
              lt_of_le_of_lt (sub_le_sub_right (NNReal.coe_le_coe.mpr hu.2) _) hb.2⟩
          have hfu := hδ u hut; rw [Real.dist_eq,
            abs_lt] at hfu; exact le_max_of_le_right (by linarith)
      have hft_lt : f t < F a + ε / 2 := by
        by_cases hta : t ≤ a
        · have := le_csSup (isCompact_Icc.image hf).bddAbove ⟨t, ⟨zero_le, hta⟩, rfl⟩; linarith
        · have hfa := hδ a ha; rw [Real.dist_eq, abs_lt] at hfa
          have := le_csSup (isCompact_Icc.image hf).bddAbove ⟨a, ⟨zero_le, le_rfl⟩, rfl⟩; linarith
      have hmax : max (F a) (f t + ε / 2) < F a + ε := max_lt (by linarith) (by linarith)
      linarith [hb_le, hmax]
    rcases le_total s t with hst' | hts'
    · exact ⟨by linarith [hdiff (b := t) hst (by simpa using hδ_pos)], by linarith [hF_mono hst']⟩
    · exact ⟨by linarith [hF_mono hts'], hdiff (a := t) (by simpa using hδ_pos) hst⟩
  exact hF_cont.comp_continuousOn continuous_real_toNNReal.continuousOn

/-- Bound on the Euclidean norm `‖v‖` by the `ℓ¹` sum of coordinate absolute values. -/
theorem norm_euclideanSpace_le_sum_abs (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  have h1 : ‖v‖ ^ 2 ≤ (∑ i : Fin d, |v i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, (v i) ^ 2
        = ∑ i : Fin d, |v i| ^ 2 := Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
      _ ≤ (∑ i : Fin d, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp h1

/-- Fourth-power Hölder inequality for finite sums: `(∑ |f i|)⁴ ≤ card³ ∑ (f i)⁴`. -/
theorem sum_pow_four_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, |f i|) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, (f i) ^ 4 := by
  have hcs (g : ι → ℝ) : (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
    have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 - (∑ i ∈ s, g i) ^ 2) := by
      have h1 : ∀ i, ∑ j ∈ s, (g i - g j) ^ 2 =
          (s.card : ℝ) * g i ^ 2 - 2 * (g i * ∑ j ∈ s, g j) + ∑ j ∈ s, g j ^ 2 := fun i ↦ by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have h2 : (∑ i ∈ s, |f i|) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
    simpa only [sq_abs] using hcs (fun i ↦ |f i|)
  have h4 : (∑ i ∈ s, (f i) ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 4 := by
    have h4' := hcs (fun i ↦ (f i) ^ 2)
    have hpow : ∀ i, ((f i) ^ 2) ^ 2 = (f i) ^ 4 := fun i ↦ by ring
    simp_rw [hpow] at h4'
    exact h4'
  calc (∑ i ∈ s, |f i|) ^ 4
      = ((∑ i ∈ s, |f i|) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, (f i) ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 4) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, (f i) ^ 4 := by ring

private lemma bounded_multiIto_sSup_fourth_moment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {H : Fin d → Fin m → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i k, BrownianIntegrable ℱ P (H i k))
    {B_max : ℝ} (_hB_max : 0 ≤ B_max) {ε : ℝ}
    (hH_bound : ∀ i k s ω, |H i k s ω| ≤ |ε| * B_max) (T : ℝ≥0) :
    let S_M : Ω → ℝ := fun ω ↦ ∑ i : Fin d,
      sSup ((fun s ↦ |indepMultiIto hW (H i) s ω|) '' Icc 0 T)
    MemLp S_M 4 P ∧
    ∫ ω, (S_M ω) ^ 4 ∂P ≤
      (d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4 := by
  have := hW.isProbabilityMeasure
  intro S_M
  let S_i (i : Fin d) (ω : Ω) : ℝ := sSup ((fun s ↦ |indepMultiIto hW (H i) s ω|) '' Icc 0 T)
  have hQV_le (i : Fin d) (ω : Ω) :
      multiItoQuadVar (H i) T ω ≤ (m : ℝ) * B_max ^ 2 * (T : ℝ) * ε ^ 2 := by
    rw [multiItoQuadVar_apply]
    calc ∑ k : Fin m, itoQuadVar (H i k) T ω
        ≤ ∑ _ : Fin m, (B_max ^ 2 * (T : ℝ) * ε ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [itoQuadVar_apply]
          have hmeas_s : StronglyMeasurable fun s : ℝ≥0 ↦ H i k s ω :=
            ((hH i k).isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
              (measurable_id.prodMk measurable_const)
          have hfin : nnvolume (Ioc 0 T) ≠ ⊤ := by rw [nnvolume_Ioc]; simp
          have hpt_s : ∀ s : ℝ≥0, (H i k s ω) ^ 2 ≤ B_max ^ 2 * ε ^ 2 := fun s ↦
            (sq_abs _).symm.trans_le
              ((pow_le_pow_left₀ (abs_nonneg _) (hH_bound i k s ω) 2).trans_eq
                (by rw [mul_pow, sq_abs]; ring))
          have hint_s : IntegrableOn (fun s ↦ (H i k s ω) ^ 2) (Ioc 0 T) nnvolume :=
            (integrableOn_const (C := B_max ^ 2 * ε ^ 2) hfin).mono'
              (hmeas_s.pow 2).aestronglyMeasurable
              (Filter.Eventually.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_s s)
          calc ∫ s in Ioc 0 T, (H i k s ω) ^ 2 ∂nnvolume
              ≤ ∫ _ in Ioc 0 T, (B_max ^ 2 * ε ^ 2) ∂nnvolume :=
                setIntegral_mono_on hint_s (integrableOn_const hfin) measurableSet_Ioc
                  fun s _ ↦ hpt_s s
            _ = B_max ^ 2 * (T : ℝ) * ε ^ 2 := by
                simp only [Measure.real, setIntegral_const, smul_eq_mul, nnvolume_Ioc, tsub_zero,
                  ENNReal.coe_toReal]; ring
      _ = (m : ℝ) * B_max ^ 2 * (T : ℝ) * ε ^ 2 := by simp; ring
  have hQV_int (i : Fin d) : Integrable (fun ω ↦ multiItoQuadVar (H i) T ω ^ 2) P :=
    Integrable.of_bound
      (((((isStronglyPredictable_multiItoQuadVar fun k ↦
        (hH i k).isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable).pow
        2)
      (((m : ℝ) * B_max ^ 2 * (T : ℝ) * ε ^ 2) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (multiItoQuadVar_nonneg (H i) T ω) (hQV_le i ω) 2)
  have hS_lp (i : Fin d) : MemLp (S_i i) 4 P := by
    have hQV_rpow : Integrable (fun ω ↦ multiItoQuadVar (H i) T ω ^ ((4 : ℝ) / 2)) P := by
      simpa only [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hQV_int i
    simpa only [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num] using
      memLp_sSup_abs_indepMultiIto_of_integrable_quadVar_rpow hW hW_cont (hH i) T
        (by norm_num : (1 : ℝ) ≤ 4) hQV_rpow
  have hSM_lp : MemLp S_M 4 P := by
    change MemLp (fun ω ↦ ∑ i ∈ Finset.univ, S_i i ω) 4 P
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact (hS_lp a).add ih
  have hint_pow {g : Ω → ℝ} (hg : MemLp g 4 P) : Integrable (fun ω ↦ (g ω) ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_pow,
      Even.pow_abs (by decide : Even 4)] using hg.integrable_norm_rpow (by norm_num) (by norm_num)
  refine ⟨hSM_lp, ?_⟩
  have hpt (ω : Ω) : (S_M ω) ^ 4 ≤ (d : ℝ) ^ 3 * ∑ i : Fin d, (S_i i ω) ^ 4 := by
    have hnn (i : Fin d) : 0 ≤ S_i i ω := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    simpa only [S_M, Finset.card_univ, Fintype.card_fin, abs_of_nonneg (hnn _)] using
      sum_pow_four_le Finset.univ (fun i ↦ S_i i ω)
  have hS_bdg (i : Fin d) :
      ∫ ω, (S_i i ω) ^ 4 ∂P ≤ bdgConst 4 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4 := by
    have h2 : ∫ ω, multiItoQuadVar (H i) T ω ^ 2 ∂P ≤
        ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4 :=
      (integral_mono (hQV_int i) (integrable_const _) fun ω ↦
        pow_le_pow_left₀ (multiItoQuadVar_nonneg (H i) T ω) (hQV_le i ω) 2).trans_eq (by
        simp only [integral_const, probReal_univ, one_smul]; ring)
    exact (integral_sSup_pow_four_indepMultiIto_le hW hW_cont (hH i) T (hQV_int i)).trans
      ((mul_le_mul_of_nonneg_left h2 (bdgConst_nonneg 4)).trans_eq (by ring))
  calc ∫ ω, (S_M ω) ^ 4 ∂P
      ≤ (d : ℝ) ^ 3 * ∑ i : Fin d, ∫ ω, (S_i i ω) ^ 4 ∂P := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_pow (hS_lp i), ← integral_const_mul]
        exact integral_mono (hint_pow hSM_lp)
          ((integrable_finsetSum Finset.univ fun i _ ↦ hint_pow (hS_lp i)).const_mul _) hpt
    _ ≤ (d : ℝ) ^ 3 * ∑ _ : Fin d,
          (bdgConst 4 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hS_bdg i) (by positivity)
    _ = (d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4 := by simp; ring

private lemma ae_sSup_sub_clampedDetFlow_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXε : IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε) :
    let γ := clampedDetFlow u T x₀
    let H : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
      smallNoiseDiff B T ε s (Xε s ω) i k
    let S_M : Ω → ℝ := fun ω ↦ ∑ i : Fin d,
      sSup ((fun s ↦ |indepMultiIto hW (H i) s ω|) '' Icc 0 T)
    ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Xε t ω - γ t‖ ≤ S_M ω * Real.exp ((d : ℝ) * hdata.Ku * (T : ℝ)) := by
  have := hW.isProbabilityMeasure
  intro γ H S_M
  obtain ⟨hγ_cont, _, _⟩ := clampedDetFlow_spec hdata x₀
  have hγ_nn : Continuous fun t : ℝ≥0 ↦ γ t := hγ_cont.comp NNReal.continuous_coe
  have hM_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous fun t ↦ indepMultiIto hW (H i) t ω :=
    fun i ↦ hW.ae_continuous_indepMultiIto hW_cont (fun k ↦ hXε.brownianIntegrable_diff i k)
  have hD_cont : ∀ i : Fin d, ∀ᵐ ω ∂P,
      Continuous fun t ↦ ∫ s in Ioc 0 t, smallNoiseDrift u T s (Xε s ω) i ∂nnvolume :=
    fun i ↦ (ae_integrableOn_and_continuous_integral_Ioc_general
      (hXε.brownianIntegrable_drift i)).mono fun ω hω ↦ hω.2
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ i : Fin d,
      Xε (q : ℝ).toNNReal ω i = x₀ i +
        (∫ s in Ioc 0 (q : ℝ).toNNReal, smallNoiseDrift u T s (Xε s ω) i ∂nnvolume) +
        indepMultiIto hW (H i) (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦
      (hXε.ae_eq (q : ℝ).toNNReal i).mono fun ω hω ↦ by
        rw [indepMultiIto_apply]; exact hω
  filter_upwards [hXε.ae_continuous, ae_all_iff.mpr hM_cont, ae_all_iff.mpr hD_cont, hrat]
    with ω hωX hωM hωD hω_rat
  have hY_cont : Continuous fun t : ℝ≥0 ↦ Xε t ω - γ t := hωX.sub hγ_nn
  have hproj : Continuous fun z : ℝ≥0 ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg z : ℝ) :=
    (continuous_subtype_val.comp continuous_projIcc).comp NNReal.continuous_coe
  have heq_all : ∀ (t : ℝ≥0) (i : Fin d),
      Xε t ω i - γ t i =
        (∫ s in Ioc 0 t, (smallNoiseDrift u T s (Xε s ω) i -
          smallNoiseDrift u T s (γ s) i) ∂nnvolume) + indepMultiIto hW (H i) t ω := by
    intro t i
    have h1 : Continuous fun s : ℝ≥0 ↦ Xε s ω i :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hωX
    have h2 : Continuous fun s : ℝ≥0 ↦ x₀ i +
        (∫ r in Ioc 0 s, smallNoiseDrift u T r (Xε r ω) i ∂nnvolume) +
        indepMultiIto hW (H i) s ω := (continuous_const.add (hωD i)).add (hωM i)
    have hsurj : Function.Surjective Real.toNNReal := fun x ↦ ⟨(x : ℝ), Real.toNNReal_coe⟩
    have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
      hsurj.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
    have hdrift_int : IntegrableOn (fun s ↦ smallNoiseDrift u T s (γ s) i) (Ioc 0 t) nnvolume :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (hdata.u_continuousOn.comp_continuous (hγ_nn.prodMk hproj) fun s ↦
          ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg s).2⟩)).continuousOn.integrableOn_Icc
        ).mono_set Ioc_subset_Icc_self
    have hX_int : IntegrableOn (fun s ↦ smallNoiseDrift u T s (Xε s ω) i) (Ioc 0 t) nnvolume :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (hdata.u_continuousOn.comp_continuous (hωX.prodMk hproj) fun s ↦
          ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg s).2⟩)).continuousOn.integrableOn_Icc
        ).mono_set Ioc_subset_Icc_self
    rw [congrFun (hdense.equalizer h1 h2 (funext fun q ↦ hω_rat q i)) t,
      clampedDetFlow_coord_eq_integral hdata x₀ t i, integral_sub hX_int hdrift_int]; ring
  let φ (r : ℝ) : ℝ := sSup ((fun s ↦ ‖Xε s ω - γ s‖) '' Icc 0 r.toNNReal)
  have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) :=
    continuousOn_sSup_Icc_of_continuous hY_cont.norm T
  have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      φ r ≤ S_M ω + (d : ℝ) * hdata.Ku * ∫ v in (0 : ℝ)..r, φ v := by
    intro r hr
    refine csSup_le ⟨‖Xε 0 ω - γ 0‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs_le_T : s ≤ T := by
      rw [← NNReal.coe_le_coe]
      exact (NNReal.coe_le_coe.mpr hs.2).trans ((Real.coe_toNNReal r hr.1).le.trans hr.2)
    have hcoord (i : Fin d) :
        |Xε s ω i - γ s i| ≤
          sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) +
          hdata.Ku * ∫ v in (0 : ℝ)..r, φ v := by
      rw [heq_all s i]
      have hM_le : |indepMultiIto hW (H i) s ω| ≤
          sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) :=
        le_csSup (isCompact_Icc.image (hωM i).abs).bddAbove ⟨s, ⟨zero_le, hs_le_T⟩, rfl⟩
      have hD_int_lip :
          |∫ z in Ioc 0 s, (smallNoiseDrift u T z (Xε z ω) i -
            smallNoiseDrift u T z (γ z) i) ∂nnvolume| ≤
          ∫ z in Ioc 0 s, hdata.Ku * ‖Xε z ω - γ z‖ ∂nnvolume := by
        have hc : Continuous fun z : ℝ≥0 ↦
            ‖smallNoiseDrift u T z (Xε z ω) i - smallNoiseDrift u T z (γ z) i‖ :=
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
            (hdata.u_continuousOn.comp_continuous (hωX.prodMk hproj) fun z ↦
              ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg z).2⟩) |>.sub
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
              (hdata.u_continuousOn.comp_continuous (hγ_nn.prodMk hproj) fun z ↦
                ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg z).2⟩))).norm
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((continuous_const.mul hY_cont.norm).continuousOn.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
          measurableSet_Ioc fun z _ ↦ ?_)
        rw [Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ i).trans
          (hdata.u_lipschitz (Set.projIcc 0 (T : ℝ) T.coe_nonneg z).2 (Xε z ω) (γ z))
      have hnn_eq : ∫ z in Ioc 0 s, hdata.Ku * ‖Xε z ω - γ z‖ ∂nnvolume =
          ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * ‖Xε v.toNNReal ω - γ v.toNNReal‖ := by
        rw [intervalIntegral.integral_of_le s.coe_nonneg, ← map_coe_timeMeasure s,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
        simp only [timeMeasure_def, nnvolume_def, Real.toNNReal_coe]
      have hsr : (s : ℝ) ≤ r := (NNReal.coe_le_coe.mpr hs.2).trans (Real.coe_toNNReal r hr.1).le
      have hint_mono : ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * ‖Xε v.toNNReal ω - γ v.toNNReal‖ ≤
          ∫ v in (0 : ℝ)..r, hdata.Ku * φ v := by
        have hcont1 : Continuous fun v : ℝ ↦ hdata.Ku * ‖Xε v.toNNReal ω - γ v.toNNReal‖ :=
          continuous_const.mul (hY_cont.norm.comp continuous_real_toNNReal)
        calc ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * ‖Xε v.toNNReal ω - γ v.toNNReal‖
            ≤ ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * φ v :=
              intervalIntegral.integral_mono_on s.coe_nonneg (hcont1.intervalIntegrable 0 (s : ℝ))
                (((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩
                  ⟨s.coe_nonneg, hsr.trans hr.2⟩)).const_mul hdata.Ku).intervalIntegrable)
                fun v _ ↦ mul_le_mul_of_nonneg_left
                  (le_csSup (isCompact_Icc.image hY_cont.norm).bddAbove
                    ⟨v.toNNReal, ⟨zero_le, le_rfl⟩, rfl⟩) hdata.Ku_nonneg
          _ ≤ ∫ v in (0 : ℝ)..r, hdata.Ku * φ v :=
              intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg hsr
                (Filter.Eventually.of_forall fun v ↦
                  mul_nonneg hdata.Ku_nonneg (Real.sSup_nonneg fun _ ⟨_, _,
                    hq⟩ ↦ hq ▸ norm_nonneg _))
                (((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr)).const_mul
                  hdata.Ku).intervalIntegrable)
      rw [hnn_eq] at hD_int_lip
      have hD_le : |∫ z in Ioc 0 s, (smallNoiseDrift u T z (Xε z ω) i -
            smallNoiseDrift u T z (γ z) i) ∂nnvolume| ≤
          hdata.Ku * ∫ v in (0 : ℝ)..r, φ v := by
        simpa only [intervalIntegral.integral_const_mul] using hD_int_lip.trans hint_mono
      exact (abs_add_le _ _).trans (by rw [add_comm]; exact add_le_add hM_le hD_le)
    calc ‖Xε s ω - γ s‖
        ≤ ∑ i : Fin d, |Xε s ω i - γ s i| := norm_euclideanSpace_le_sum_abs _
      _ ≤ ∑ i : Fin d, (sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) +
            hdata.Ku * ∫ v in (0 : ℝ)..r, φ v) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = S_M ω + (d : ℝ) * hdata.Ku * ∫ v in (0 : ℝ)..r, φ v := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont
    (mul_nonneg (Nat.cast_nonneg d) hdata.Ku_nonneg) hφ_ineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  intro t ht
  have hle : ‖Xε t ω - γ t‖ ≤ φ (T : ℝ) := by
    dsimp only [φ]; rw [Real.toNNReal_coe]
    exact le_csSup (isCompact_Icc.image hY_cont.norm).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩
  simpa only [sub_zero] using hle.trans hgr

/-- **Fourth-moment small-noise deviation bound** (Section 3.5, Theorem 3.9): under
Assumption 3.8, there exists a constant `C_Y ≥ 0` independent of `x₀`, `ε`, `Xε`, and `t ≤ T`
such that `E[‖X_t^ε - x(t)‖⁴] ≤ C_Y ε⁴` for every strong SDE solution `Xε` on `[0, T]`. -/
theorem integral_norm_sub_detFlow_pow_four_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) :
    ∃ C_Y : ℝ, 0 ≤ C_Y ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ∀ t ≤ T,
          Integrable (fun ω ↦ ‖Xε t ω - detFlow u 0 (T : ℝ) 0 x₀ t‖ ^ 4) P ∧
          ∫ ω, ‖Xε t ω - detFlow u 0 (T : ℝ) 0 x₀ t‖ ^ 4 ∂P ≤ C_Y * ε ^ 4 := by
  have := hW.isProbabilityMeasure
  have hbdg_nn : 0 ≤ bdgConst 4 := bdgConst_nonneg 4
  let C_Y : ℝ := Real.exp (4 * (d : ℝ) * hdata.Ku * (T : ℝ)) *
    ((d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * hdata.Bmax ^ 2 * (T : ℝ)) ^ 2)
  refine ⟨C_Y, by positivity, fun x₀ ε Xε hXε t ht ↦ ?_⟩
  obtain ⟨_, _, hγ_flow⟩ := clampedDetFlow_spec hdata x₀
  have hγt : clampedDetFlow u T x₀ t = detFlow u 0 (T : ℝ) 0 x₀ t :=
    hγ_flow (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  let H : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
    smallNoiseDiff B T ε s (Xε s ω) i k
  let S_M : Ω → ℝ := fun ω ↦ ∑ i : Fin d,
    sSup ((fun s ↦ |indepMultiIto hW (H i) s ω|) '' Icc 0 T)
  have hH_bound : ∀ i k s ω, |H i k s ω| ≤ |ε| * hdata.Bmax := fun i k s ω ↦ by
    simp only [H, smallNoiseDiff_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hdata.B_entry_le _ _ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s).2 i k) (abs_nonneg _)
  obtain ⟨hSM_lp, hSM_bdg⟩ := bounded_multiIto_sSup_fourth_moment (hW := hW) hW_cont
    (fun i k ↦ hXε.brownianIntegrable_diff i k) hdata.Bmax_nonneg hH_bound T
  have hae := ae_sSup_sub_clampedDetFlow_le hW_cont hdata x₀ ε hXε
  let E := Real.exp ((d : ℝ) * hdata.Ku * (T : ℝ))
  have hE_nn : 0 ≤ E := Real.exp_nonneg _
  have hYt_lp : MemLp (fun ω ↦ Xε t ω - clampedDetFlow u T x₀ t) 4 P := by
    refine MemLp.of_le_mul (c := E) hSM_lp
      (((hXε.memLp t).sub (memLp_const _)).aestronglyMeasurable) (hae.mono fun ω hω ↦ ?_)
    have hSM_nn : 0 ≤ S_M ω := Finset.sum_nonneg fun i _ ↦
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    rw [Real.norm_of_nonneg hSM_nn, mul_comm]
    exact hω t ht
  have hint : Integrable (fun ω ↦ ‖Xε t ω - detFlow u 0 (T : ℝ) 0 x₀ t‖ ^ 4) P := by
    rw [← hγt]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hYt_lp.integrable_norm_rpow (by norm_num) (by norm_num)
  refine ⟨hint, ?_⟩
  rw [← hγt] at hint ⊢
  have hSM4_int : Integrable (fun ω ↦ (S_M ω) ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_pow,
      Even.pow_abs (by decide : Even 4)] using
      hSM_lp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hE4 : E ^ 4 = Real.exp (4 * (d : ℝ) * hdata.Ku * (T : ℝ)) := by
    dsimp only [E]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc ∫ ω, ‖Xε t ω - clampedDetFlow u T x₀ t‖ ^ 4 ∂P
      ≤ ∫ ω, E ^ 4 * (S_M ω) ^ 4 ∂P :=
        integral_mono_ae hint (hSM4_int.const_mul _) (hae.mono fun ω hω ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 4).trans_eq (by rw [mul_pow, mul_comm]))
    _ = E ^ 4 * ∫ ω, (S_M ω) ^ 4 ∂P := integral_const_mul _ _
    _ ≤ E ^ 4 * ((d : ℝ) ^ 4 * bdgConst 4 *
          ((m : ℝ) * hdata.Bmax ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4) :=
        mul_le_mul_of_nonneg_left hSM_bdg (pow_nonneg hE_nn 4)
    _ = C_Y * ε ^ 4 := by rw [hE4]; simp only [C_Y]; ring

private lemma integral_norm_linearGrowth_pow_four_le_aux
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_X : ℝ, 0 ≤ C_X ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)), ‖x₀‖ ≤ R →
      ∀ (ε : ℝ) (Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ∀ t ≤ T,
          Integrable (fun ω ↦ ‖Xε t ω‖ ^ 4) P ∧
          ∫ ω, ‖Xε t ω‖ ^ 4 ∂P ≤ C_X * (1 + ε ^ 4) := by
  have := hW.isProbabilityMeasure
  rcases hlin with ⟨hC_nn, hu_lin, hB_lin⟩
  let A₀ : ℝ := (d : ℝ) * R + (d : ℝ) * C_lin * (T : ℝ)
  have hA₀_nn : 0 ≤ A₀ := by positivity
  let E_lin : ℝ := Real.exp ((d : ℝ) * C_lin * (T : ℝ))
  have hE_nn : 0 ≤ E_lin := Real.exp_nonneg _
  let M_bdg : ℝ := (d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * C_lin ^ 2 * (T : ℝ)) ^ 2
  have hbdg_nn : 0 ≤ bdgConst 4 := bdgConst_nonneg 4
  have hM_nn : 0 ≤ M_bdg := by positivity
  let C_X : ℝ := 8 * E_lin ^ 4 * (A₀ ^ 4 + M_bdg)
  refine ⟨C_X, by positivity, fun x₀ hx₀ ε Xε hXε t ht ↦ ?_⟩
  let H : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
    smallNoiseDiff B T ε s (Xε s ω) i k
  let S_M : Ω → ℝ := fun ω ↦ ∑ i : Fin d,
    sSup ((fun s ↦ |indepMultiIto hW (H i) s ω|) '' Icc 0 T)
  have hH_bound : ∀ i k s ω, |H i k s ω| ≤ |ε| * C_lin := fun i k s ω ↦ by
    simp only [H, smallNoiseDiff_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hB_lin _ _ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s).2 i k) (abs_nonneg _)
  obtain ⟨hSM_lp, hSM_bdg⟩ := bounded_multiIto_sSup_fourth_moment (hW := hW) hW_cont
    (fun i k ↦ hXε.brownianIntegrable_diff i k) hC_nn hH_bound T
  have hM_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous fun t ↦ indepMultiIto hW (H i) t ω :=
    fun i ↦ hW.ae_continuous_indepMultiIto hW_cont fun k ↦ hXε.brownianIntegrable_diff i k
  have hD_info : ∀ i : Fin d, ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, IntegrableOn (fun s ↦ smallNoiseDrift u T s (Xε s ω) i) (Ioc 0 t) nnvolume) ∧
      Continuous fun t ↦ ∫ s in Ioc 0 t, smallNoiseDrift u T s (Xε s ω) i ∂nnvolume :=
    fun i ↦ ae_integrableOn_and_continuous_integral_Ioc_general (hXε.brownianIntegrable_drift i)
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ i : Fin d,
      Xε (q : ℝ).toNNReal ω i = x₀ i +
        (∫ s in Ioc 0 (q : ℝ).toNNReal, smallNoiseDrift u T s (Xε s ω) i ∂nnvolume) +
        indepMultiIto hW (H i) (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦
      (hXε.ae_eq (q : ℝ).toNNReal i).mono fun ω hω ↦ by rw [indepMultiIto_apply]; exact hω
  have hae : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖Xε s ω‖ ≤ (A₀ + S_M ω) * E_lin := by
    filter_upwards [hXε.ae_continuous, ae_all_iff.mpr hM_cont, ae_all_iff.mpr hD_info, hrat]
      with ω hωX hωM hωD hω_rat
    have hsurj : Function.Surjective Real.toNNReal := fun x ↦ ⟨(x : ℝ), Real.toNNReal_coe⟩
    have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
      hsurj.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
    have heq_all (s : ℝ≥0) (i : Fin d) :
        Xε s ω i = x₀ i +
          (∫ z in Ioc 0 s, smallNoiseDrift u T z (Xε z ω) i ∂nnvolume) +
          indepMultiIto hW (H i) s ω := by
      have h1 : Continuous fun z : ℝ≥0 ↦ Xε z ω i :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hωX
      have h2 : Continuous fun z : ℝ≥0 ↦ x₀ i +
          (∫ r in Ioc 0 z, smallNoiseDrift u T r (Xε r ω) i ∂nnvolume) +
          indepMultiIto hW (H i) z ω :=
        (continuous_const.add (hωD i).2).add (hωM i)
      exact congrFun (hdense.equalizer h1 h2 (funext fun q ↦ hω_rat q i)) s
    let φ (r : ℝ) : ℝ := sSup ((fun s ↦ ‖Xε s ω‖) '' Icc 0 r.toNNReal)
    have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) :=
      continuousOn_sSup_Icc_of_continuous hωX.norm T
    have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
        φ r ≤ (A₀ + S_M ω) + (d : ℝ) * C_lin * ∫ v in (0 : ℝ)..r, φ v := by
      intro r hr
      refine csSup_le ⟨‖Xε 0 ω‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hs_le_T : s ≤ T := by
        rw [← NNReal.coe_le_coe]
        exact (NNReal.coe_le_coe.mpr hs.2).trans ((Real.coe_toNNReal r hr.1).le.trans hr.2)
      have hsr : (s : ℝ) ≤ r := (NNReal.coe_le_coe.mpr hs.2).trans (Real.coe_toNNReal r hr.1).le
      have hcoord (i : Fin d) :
          |Xε s ω i| ≤ R + C_lin * (T : ℝ) +
            sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) +
            C_lin * ∫ v in (0 : ℝ)..r, φ v := by
        rw [heq_all s i]
        have hx₀_i : |x₀ i| ≤ R :=
          (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le x₀ i).trans hx₀)
        have hM_le : |indepMultiIto hW (H i) s ω| ≤
            sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) :=
          le_csSup (isCompact_Icc.image (hωM i).abs).bddAbove ⟨s, ⟨zero_le, hs_le_T⟩, rfl⟩
        have hD_int_le :
            |∫ z in Ioc 0 s, smallNoiseDrift u T z (Xε z ω) i ∂nnvolume| ≤
            ∫ z in Ioc 0 s, C_lin * (1 + ‖Xε z ω‖) ∂nnvolume := by
          have hrhs_cont : Continuous fun z : ℝ≥0 ↦ C_lin * (1 + ‖Xε z ω‖) :=
            continuous_const.mul (continuous_const.add hωX.norm)
          refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
            ((hωD i).1 s).norm
            (hrhs_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            measurableSet_Ioc fun z _ ↦ ?_)
          rw [Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ i).trans
            (hu_lin (Xε z ω) _ (Set.projIcc 0 (T : ℝ) T.coe_nonneg z).2)
        have hnn_eq : ∫ z in Ioc 0 s, C_lin * (1 + ‖Xε z ω‖) ∂nnvolume =
            ∫ v in (0 : ℝ)..(s : ℝ), C_lin * (1 + ‖Xε v.toNNReal ω‖) := by
          rw [intervalIntegral.integral_of_le s.coe_nonneg, ← map_coe_timeMeasure s,
            NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
          simp only [timeMeasure_def, nnvolume_def, Real.toNNReal_coe]
        have hint_mono : ∫ v in (0 : ℝ)..(s : ℝ), C_lin * (1 + ‖Xε v.toNNReal ω‖) ≤
            C_lin * (T : ℝ) + C_lin * ∫ v in (0 : ℝ)..r, φ v := by
          have hcont1 : Continuous fun v : ℝ ↦ C_lin * (1 + ‖Xε v.toNNReal ω‖) :=
            continuous_const.mul (continuous_const.add (hωX.norm.comp continuous_real_toNNReal))
          have hφ_int_r : IntervalIntegrable φ volume 0 r :=
            (hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr)).intervalIntegrable
          have hφ_int_s : IntervalIntegrable φ volume 0 (s : ℝ) :=
            (hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩
              ⟨s.coe_nonneg, hsr.trans hr.2⟩)).intervalIntegrable
          have h1 : ∫ v in (0 : ℝ)..(s : ℝ), C_lin * (1 + ‖Xε v.toNNReal ω‖) ≤
              ∫ v in (0 : ℝ)..(s : ℝ), (C_lin + C_lin * φ v) :=
            intervalIntegral.integral_mono_on s.coe_nonneg (hcont1.intervalIntegrable 0 (s : ℝ))
              (intervalIntegrable_const.add (hφ_int_s.const_mul C_lin)) fun v hv ↦ by
                have hle_sup : ‖Xε v.toNNReal ω‖ ≤ φ v :=
                  le_csSup (isCompact_Icc.image hωX.norm).bddAbove
                    ⟨v.toNNReal, ⟨zero_le, le_rfl⟩, rfl⟩
                nlinarith
          have h2 : ∫ v in (0 : ℝ)..(s : ℝ), (C_lin + C_lin * φ v) ≤
              ∫ v in (0 : ℝ)..r, (C_lin + C_lin * φ v) :=
            intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg hsr
              (Filter.Eventually.of_forall fun v ↦
                add_nonneg hC_nn (mul_nonneg hC_nn
                  (Real.sSup_nonneg fun _ ⟨_, _, hq⟩ ↦ hq ▸ norm_nonneg _)))
              (intervalIntegrable_const.add (hφ_int_r.const_mul C_lin))
          have h3 : ∫ v in (0 : ℝ)..r, (C_lin + C_lin * φ v) =
              C_lin * r + C_lin * ∫ v in (0 : ℝ)..r, φ v := by
            rw [intervalIntegral.integral_add intervalIntegrable_const (hφ_int_r.const_mul C_lin),
              intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r C_lin,
              intervalIntegral.integral_const_mul]
          exact h1.trans (h2.trans (h3.le.trans (add_le_add
            (mul_le_mul_of_nonneg_left hr.2 hC_nn) le_rfl)))
        rw [hnn_eq] at hD_int_le
        have hD_le := hD_int_le.trans hint_mono
        have h12 : |x₀ i + ∫ z in Ioc 0 s, smallNoiseDrift u T z (Xε z ω) i ∂nnvolume| ≤
            R + (C_lin * (T : ℝ) + C_lin * ∫ v in (0 : ℝ)..r, φ v) :=
          (abs_add_le _ _).trans (add_le_add hx₀_i hD_le)
        have h123 : |x₀ i + (∫ z in Ioc 0 s, smallNoiseDrift u T z (Xε z ω) i ∂nnvolume) +
              indepMultiIto hW (H i) s ω| ≤
            (R + (C_lin * (T : ℝ) + C_lin * ∫ v in (0 : ℝ)..r, φ v)) +
              sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) :=
          (abs_add_le _ _).trans (add_le_add h12 hM_le)
        linarith
      calc ‖Xε s ω‖
          ≤ ∑ i : Fin d, |Xε s ω i| := norm_euclideanSpace_le_sum_abs _
        _ ≤ ∑ i : Fin d, (R + C_lin * (T : ℝ) +
              sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) +
              C_lin * ∫ v in (0 : ℝ)..r, φ v) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (A₀ + S_M ω) + (d : ℝ) * C_lin * ∫ v in (0 : ℝ)..r, φ v := by
            simp only [A₀, S_M, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont
      (mul_nonneg (Nat.cast_nonneg d) hC_nn) hφ_ineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    intro s hs
    have hle : ‖Xε s ω‖ ≤ φ (T : ℝ) := by
      dsimp only [φ]; rw [Real.toNNReal_coe]
      exact le_csSup (isCompact_Icc.image hωX.norm).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
    simpa only [sub_zero] using hle.trans hgr
  have hYt_lp : MemLp (fun ω ↦ Xε t ω) 4 P := by
    refine MemLp.of_le_mul (c := E_lin) ((memLp_const A₀).add hSM_lp)
      (hXε.memLp t).aestronglyMeasurable (hae.mono fun ω hω ↦ ?_)
    have hSM_nn : 0 ≤ S_M ω := Finset.sum_nonneg fun i _ ↦
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (add_nonneg hA₀_nn hSM_nn), mul_comm]
    exact hω t ht
  have hint : Integrable (fun ω ↦ ‖Xε t ω‖ ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hYt_lp.integrable_norm_rpow (by norm_num) (by norm_num)
  refine ⟨hint, ?_⟩
  have hSM4_int : Integrable (fun ω ↦ (S_M ω) ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_pow,
      Even.pow_abs (by decide : Even 4)] using
      hSM_lp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hpow4 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := by linarith
      _ = 8 * (a ^ 4 + b ^ 4) := by ring
  have hSM_nn : ∀ ω, 0 ≤ S_M ω := fun ω ↦ Finset.sum_nonneg fun i _ ↦
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hrhs_int : Integrable (fun ω ↦ 8 * E_lin ^ 4 * (A₀ ^ 4 + (S_M ω) ^ 4)) P :=
    ((integrable_const _).add hSM4_int).const_mul _
  have h_bound1 : ∫ ω, ‖Xε t ω‖ ^ 4 ∂P ≤
      8 * E_lin ^ 4 * (A₀ ^ 4 + M_bdg * ε ^ 4) := by
    calc ∫ ω, ‖Xε t ω‖ ^ 4 ∂P
        ≤ ∫ ω, 8 * E_lin ^ 4 * (A₀ ^ 4 + (S_M ω) ^ 4) ∂P :=
          integral_mono_ae hint hrhs_int (hae.mono fun ω hω ↦ by
            have hle := pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 4
            have h8 := hpow4 A₀ (S_M ω) hA₀_nn (hSM_nn ω)
            have : ((A₀ + S_M ω) * E_lin) ^ 4 ≤ 8 * E_lin ^ 4 * (A₀ ^ 4 + (S_M ω) ^ 4) := by
              rw [mul_pow]
              nlinarith [pow_nonneg hE_nn 4]
            exact hle.trans this)
      _ = 8 * E_lin ^ 4 * (A₀ ^ 4 + ∫ ω, (S_M ω) ^ 4 ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) hSM4_int, integral_const,
            probReal_univ, one_smul]
      _ ≤ 8 * E_lin ^ 4 * (A₀ ^ 4 + M_bdg * ε ^ 4) := by
          gcongr
  have h_eps : A₀ ^ 4 + M_bdg * ε ^ 4 ≤ (A₀ ^ 4 + M_bdg) * (1 + ε ^ 4) := by
    have hε4 : 0 ≤ ε ^ 4 := by positivity
    nlinarith [pow_nonneg hA₀_nn 4]
  exact h_bound1.trans ((mul_le_mul_of_nonneg_left h_eps
    (by positivity : 0 ≤ 8 * E_lin ^ 4)).trans_eq (by simp only [C_X]; ring))

/-- Radius-uniform unstopped fourth-moment bound for any `IsMultiSDESolution` under global
linear drift growth and uniformly bounded diffusion (`HasLinearGrowthOn`), uniform across all
initial states `‖x₀‖ ≤ R`. -/
theorem integral_norm_linearGrowth_pow_four_le_of_norm_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_X : ℝ, 0 ≤ C_X ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)), ‖x₀‖ ≤ R →
      ∀ (ε : ℝ) (Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ∀ t ≤ T,
          Integrable (fun ω ↦ ‖Xε t ω‖ ^ 4) P ∧
          ∫ ω, ‖Xε t ω‖ ^ 4 ∂P ≤ C_X * (1 + ε ^ 4) :=
  integral_norm_linearGrowth_pow_four_le_aux hW_cont hlin hR

/-- Unstopped fourth-moment bound for any `IsMultiSDESolution` under global linear drift growth
and uniformly bounded diffusion (`HasLinearGrowthOn`). -/
theorem integral_norm_linearGrowth_pow_four_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C_X : ℝ, 0 ≤ C_X ∧
      ∀ (ε : ℝ) (Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ∀ t ≤ T,
          Integrable (fun ω ↦ ‖Xε t ω‖ ^ 4) P ∧
          ∫ ω, ‖Xε t ω‖ ^ 4 ∂P ≤ C_X * (1 + ε ^ 4) := by
  obtain ⟨C_X, hC_X_nn, hbound⟩ :=
    integral_norm_linearGrowth_pow_four_le_aux hW_cont hlin (norm_nonneg x₀)
  exact ⟨C_X, hC_X_nn, fun ε Xε hXε t ht ↦ hbound x₀ le_rfl ε Xε hXε t ht⟩

end FourthMomentBound

end Papers.arxiv_2606_19681
