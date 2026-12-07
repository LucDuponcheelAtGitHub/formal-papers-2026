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

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Deterministic Flow Maps, Variational Propagators, and Cauchy–Green FTLE

Formalization of Section 2.1 of Shingyu Leung's preprint *A Moment-Based Eulerian Method for
Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows*
(`arXiv:2606.19681v1`),
covering the spatial Jacobian helper, deterministic nonautonomous flow map, backward Liouville
labeling function, variational fundamental matrix, Cauchy–Green deformation tensor, deterministic
FTLE, and matrix symmetrization.

## Main declarations

- **Jacobian helper**: `Papers.arxiv_2606_19681.jacMatrix`,
  `Papers.arxiv_2606_19681.jacMatrix_mulVec`, `Papers.arxiv_2606_19681.jacMatrix_comp`,
  `Papers.arxiv_2606_19681.continuous_jacMatrix`.
- **Deterministic flow & backward labeling**: `Papers.arxiv_2606_19681.detFlow`,
  `Papers.arxiv_2606_19681.detFlow_comp`, `Papers.arxiv_2606_19681.contDiff_detFlow`,
  `Papers.arxiv_2606_19681.backwardLabel`,
  `Papers.arxiv_2606_19681.hasDerivWithinAt_backwardLabel`.
- **Variational fundamental matrix**: `Papers.arxiv_2606_19681.variationalGen`,
  `Papers.arxiv_2606_19681.variationalMat`,
  `Papers.arxiv_2606_19681.continuous_variationalGen`,
  `Papers.arxiv_2606_19681.hasDerivAt_variationalMat_left`,
  `Papers.arxiv_2606_19681.hasDerivAt_variationalMat_right`,
  `Papers.arxiv_2606_19681.variationalMat_mul_variationalMat`,
  `Papers.arxiv_2606_19681.isUnit_variationalMat`,
  `Papers.arxiv_2606_19681.det_variationalMat_pos`,
  `Papers.arxiv_2606_19681.variationalMat_const`,
  `Papers.arxiv_2606_19681.variationalMat_eq_jacMatrix_detFlow`.
- **Cauchy–Green, FTLE & symmetrization**: `Papers.arxiv_2606_19681.cauchyGreenTensor`,
  `Papers.arxiv_2606_19681.eigenvalues₀_cauchyGreenTensor_pos`,
  `Papers.arxiv_2606_19681.detFTLE`, `Papers.arxiv_2606_19681.detFTLE_eq_ftle_opNorm`,
  `Papers.arxiv_2606_19681.detFTLE_eq_variationalMat_ftle`,
  `Papers.arxiv_2606_19681.symPart`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 2.1 (Eq. (2.1), lines 163–180).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Interval Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Jacobian Matrix Helper -/

section JacMatrix

variable {d : ℕ}

/-- Jacobian matrix `(Matrix.toEuclideanCLM).symm (fderiv ℝ f x)` of `f` at `x`. -/
@[expose]
noncomputable def jacMatrix (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ f x)

/-- Unfolded definition of `jacMatrix`. -/
theorem jacMatrix_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    jacMatrix f x = (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ f x) := rfl

@[simp, grind =]
theorem toEuclideanCLM_jacMatrix (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacMatrix f x) = fderiv ℝ f x := by
  rw [jacMatrix_def, StarAlgEquiv.apply_symm_apply]

@[simp, grind =]
theorem jacMatrix_mulVec (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x v : EuclideanSpace ℝ (Fin d)) :
    (jacMatrix f x).toEuclideanLin v = fderiv ℝ f x v := by
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_jacMatrix]

/-- Entry `(i, j)` of `jacMatrix f x` equals `(fderiv ℝ f x (EuclideanSpace.single j 1)) i`. -/
theorem jacMatrix_apply (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacMatrix f x i j = fderiv ℝ f x (EuclideanSpace.single j 1) i := by
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i)
    (jacMatrix_mulVec f x (EuclideanSpace.single j 1))
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one] at h
  exact h.symm

/-- Chain rule for `jacMatrix`. -/
theorem jacMatrix_comp {g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    jacMatrix (g ∘ f) x = jacMatrix g (f x) * jacMatrix f x := by
  rw [jacMatrix_def, fderiv_comp x hg hf, ← ContinuousLinearMap.mul_def, map_mul,
    ← jacMatrix_def, ← jacMatrix_def]

@[simp]
theorem jacMatrix_id (x : EuclideanSpace ℝ (Fin d)) :
    jacMatrix (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 1 := by
  rw [jacMatrix_def, show (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
    fun y ↦ y from rfl, fderiv_fun_id, ← ContinuousLinearMap.one_def, map_one]

@[simp]
theorem jacMatrix_const_add (c : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    jacMatrix (fun y ↦ c + f y) x = jacMatrix f x := by
  rw [jacMatrix_def, fderiv_const_add, jacMatrix_def]

@[simp]
theorem jacMatrix_linear (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    jacMatrix (fun y ↦ L y) x = (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm L := by
  rw [jacMatrix_def, ContinuousLinearMap.fderiv]

@[simp]
theorem jacMatrix_toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jacMatrix A.toEuclideanLin x = A := by
  have hfun : (A.toEuclideanLin : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun y ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A y :=
    funext fun y ↦ (Matrix.toEuclideanCLM_apply A y).symm
  rw [hfun, jacMatrix_linear, StarAlgEquiv.symm_apply_apply]

/-- Continuity of `x ↦ jacMatrix f x` from continuity of `x ↦ fderiv ℝ f x`. -/
theorem continuous_jacMatrix {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous fun x ↦ fderiv ℝ f x) : Continuous (jacMatrix f) := by
  change Continuous fun x ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ f x)
  exact Matrix.continuous_toEuclideanCLM_symm.comp hf

end JacMatrix

/-! ### 2. Deterministic Trajectory, Flow Map, and Backward Liouville Labeling -/

section DetFlow

variable {d : ℕ}

private lemma continuousOn_swap_u
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hu : ContinuousOn (uncurry u) (univ ×ˢ Icc a b)) :
    ContinuousOn (uncurry fun τ x ↦ u x τ) (Icc a b ×ˢ univ) :=
  hu.comp continuous_swap.continuousOn fun _ hp ↦ ⟨mem_univ _, hp.1⟩

/-- Deterministic flow map solving `dx/dt = u(x(t), t)` on `[a, b]` with `x(t₀) = x₀`. -/
@[expose]
noncomputable def detFlow (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ODE.nonautFlow (fun τ x ↦ u x τ) a b t₀ x₀ t

/-- Unfolded definition of `detFlow`. -/
theorem detFlow_def (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    detFlow u a b t₀ x₀ t = ODE.nonautFlow (fun τ x ↦ u x τ) a b t₀ x₀ t := rfl

@[simp, grind =]
theorem detFlow_init (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : EuclideanSpace ℝ (Fin d)) :
    detFlow u a b t₀ x₀ t₀ = x₀ :=
  ODE.nonautFlow_init (fun τ x ↦ u x τ) ht₀ x₀

section DetFlowTheory

variable {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {a b K t₀ : ℝ}
  (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
  (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
include ht₀ hu_cont hu_lip

/-- Continuity of `t ↦ detFlow u a b t₀ x₀ t` on `[a, b]`. -/
theorem continuousOn_detFlow (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (detFlow u a b t₀ x₀) (Icc a b) :=
  ODE.continuousOn_nonautFlow ht₀ (continuousOn_swap_u hu_cont) hu_lip x₀

/-- Picard integral representation of `detFlow` on `[a, b]`. -/
theorem detFlow_eq_integral (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc a b) :
    detFlow u a b t₀ x₀ t = x₀ + ∫ s in t₀..t, u (detFlow u a b t₀ x₀ s) s :=
  ODE.nonautFlow_eq_integral ht₀ (continuousOn_swap_u hu_cont) hu_lip x₀ ht

/-- Within-interval derivative of `detFlow` on `[a, b]`. -/
theorem hasDerivWithinAt_detFlow (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (detFlow u a b t₀ x₀) (u (detFlow u a b t₀ x₀ t) t) (Icc a b) t :=
  ODE.hasDerivWithinAt_nonautFlow ht₀ (continuousOn_swap_u hu_cont) hu_lip x₀ ht

/-- Interior derivative of `detFlow` on `(a, b)`. -/
theorem hasDerivAt_detFlow (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (detFlow u a b t₀ x₀) (u (detFlow u a b t₀ x₀ t) t) t :=
  ODE.hasDerivAt_nonautFlow ht₀ (continuousOn_swap_u hu_cont) hu_lip x₀ ht

/-- Uniqueness of trajectories solving `γ'(t) = u(γ(t), t)` on `(a, b)` with `γ(t₀) = x₀`. -/
theorem eq_detFlow_of_hasDerivAt {x₀ : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_init : γ t₀ = x₀) (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (u (γ t) t) t) :
    EqOn γ (detFlow u a b t₀ x₀) (Icc a b) :=
  ODE.eq_nonautFlow_of_hasDerivAt ht₀ (continuousOn_swap_u hu_cont) hu_lip
    hγ_cont hγ_init hγ_deriv

/-- Flow cocycle composition law on `[a, b]`. -/
theorem detFlow_comp {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    detFlow u a b s (detFlow u a b t₀ x₀ s) t = detFlow u a b t₀ x₀ t :=
  ODE.nonautFlow_comp ht₀ hs ht (continuousOn_swap_u hu_cont) hu_lip x₀

/-- Inverse flow law on `[a, b]`. -/
theorem detFlow_inv {s : ℝ} (hs : s ∈ Icc a b) (x₀ : EuclideanSpace ℝ (Fin d)) :
    detFlow u a b s (detFlow u a b t₀ x₀ s) t₀ = x₀ :=
  ODE.nonautFlow_inv ht₀ hs (continuousOn_swap_u hu_cont) hu_lip x₀

/-- Exponential Grönwall Lipschitz bound for `detFlow` in the initial state. -/
theorem dist_detFlow_self_le {t : ℝ} (ht : t ∈ Icc a b) (x₀ y₀ : EuclideanSpace ℝ (Fin d)) :
    dist (detFlow u a b t₀ x₀ t) (detFlow u a b t₀ y₀ t) ≤
      dist x₀ y₀ * Real.exp (K * |t - t₀|) :=
  ODE.dist_nonautFlow_self_le ht₀ ht (continuousOn_swap_u hu_cont) hu_lip x₀ y₀

end DetFlowTheory

/-- Smooth `C^(n+1)` dependence of `x ↦ detFlow u a b t₀ x t` on the initial state. -/
theorem contDiff_detFlow {n : ℕ∞} {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b K t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ (n + 1) (fun x ↦ u x τ))
    (hu_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖) :
    ContDiff ℝ (n + 1) (fun x ↦ detFlow u a b t₀ x t) :=
  ODE.contDiff_nonautFlow ht₀ ht hu_smooth hu_iter hu_lip

/-- Eulerian backward Liouville labeling function `Ψ(y, t) = Φ_t^{t₀}(y)`. -/
@[expose]
noncomputable def backwardLabel (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  detFlow u a b t y t₀

/-- Unfolded definition of `backwardLabel`. -/
theorem backwardLabel_def (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    backwardLabel u a b t₀ t y = detFlow u a b t y t₀ := rfl

@[simp, grind =]
theorem backwardLabel_init (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (y : EuclideanSpace ℝ (Fin d)) :
    backwardLabel u a b t₀ t₀ y = y :=
  detFlow_init u ht₀ y

/-- **Backward Liouville labeling identity**: `∂_t Ψ(y, t) + (∇_y Ψ(y, t)) u(y, t) = 0`. -/
theorem hasDerivWithinAt_backwardLabel
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    {y : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ (backwardLabel u a b t₀ t) y) :
    HasDerivWithinAt (fun τ ↦ backwardLabel u a b t₀ τ y)
      (-((jacMatrix (backwardLabel u a b t₀ t) y).toEuclideanLin (u y t))) (Icc a b) t := by
  have h := ODE.hasDerivWithinAt_nonautFlow_initTime (F := fun τ x ↦ u x τ) ht ht₀
    (continuousOn_swap_u hu_cont) hu_lip hdiff
  have hfn : (fun y ↦ ODE.nonautFlow (fun τ x ↦ u x τ) a b t y t₀) =
      backwardLabel u a b t₀ t := rfl
  rw [hfn, map_neg, ← jacMatrix_mulVec] at h
  exact h

end DetFlow

/-! ### 3. Variational Fundamental Matrix and Jacobian Identification -/

section VariationalMatrix

open scoped Matrix.Norms.Operator

variable {d : ℕ}

/-- Clamped velocity Jacobian generator `A(τ) = ∇_x u(Φ_{t₀}^{τ}(x₀), τ)`. -/
@[expose]
noncomputable def variationalGen (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  jacMatrix (fun x ↦ u x (Set.projIcc a b hab τ)) (detFlow u a b t₀ x₀ (Set.projIcc a b hab τ))

/-- Unfolded definition of `variationalGen`. -/
theorem variationalGen_def (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    variationalGen u a b hab t₀ x₀ τ =
      jacMatrix (fun x ↦ u x (Set.projIcc a b hab τ))
        (detFlow u a b t₀ x₀ (Set.projIcc a b hab τ)) := rfl

@[simp, grind =]
theorem variationalGen_of_mem (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    {τ : ℝ} (hτ : τ ∈ Icc a b) :
    variationalGen u a b hab t₀ x₀ τ = jacMatrix (fun x ↦ u x τ) (detFlow u a b t₀ x₀ τ) := by
  simp only [variationalGen_def, Set.projIcc_of_mem hab hτ]

/-- Two-parameter variational fundamental matrix solving `∂_t F = A(t) F`, `F(s, s) = 1`. -/
@[expose]
noncomputable def variationalMat (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.linearPropagator (variationalGen u a b hab t₀ x₀) t s

/-- Unfolded definition of `variationalMat`. -/
theorem variationalMat_def (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    variationalMat u a b hab t₀ x₀ t s =
      TauCeti.linearPropagator (variationalGen u a b hab t₀ x₀) t s := rfl

section VariationalTheory

variable {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {a b K t₀ : ℝ}
  (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
  (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
  (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
include ht₀ hu_cont hFu_cont hu_lip

/-- Global continuity of the clamped variational generator `variationalGen`. -/
theorem continuous_variationalGen (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (variationalGen u a b (ht₀.1.trans ht₀.2) t₀ x₀) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hproj : Continuous fun τ : ℝ ↦ (Set.projIcc a b hab τ : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hflow : Continuous fun τ : ℝ ↦ detFlow u a b t₀ x₀ (Set.projIcc a b hab τ) :=
    (continuousOn_detFlow ht₀ hu_cont hu_lip x₀).comp_continuous hproj fun τ ↦
      (Set.projIcc a b hab τ).2
  have hfderiv : Continuous fun τ : ℝ ↦ fderiv ℝ (fun x ↦ u x (Set.projIcc a b hab τ))
      (detFlow u a b t₀ x₀ (Set.projIcc a b hab τ)) :=
    continuousOn_univ.mp <| hFu_cont.comp (hproj.prodMk hflow).continuousOn fun τ _ ↦
      ⟨(Set.projIcc a b hab τ).2, mem_univ _⟩
  exact Matrix.continuous_toEuclideanCLM_symm.comp hfderiv

/-- At coinciding times `t = s`, `variationalMat` equals the identity matrix `1`. -/
theorem variationalMat_self (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t t = 1 :=
  TauCeti.linearPropagator_self (continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀) t

/-- Forward ODE for `variationalMat` in its target time argument. -/
theorem hasDerivAt_variationalMat_left (x₀ : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    HasDerivAt (fun τ ↦ variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ τ s)
      (variationalGen u a b (ht₀.1.trans ht₀.2) t₀ x₀ t *
        variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t s) t :=
  TauCeti.hasDerivAt_linearPropagator_left
    (continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀) t s

/-- Backward (adjoint) ODE for `variationalMat` in its initial time argument. -/
theorem hasDerivAt_variationalMat_right (x₀ : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    HasDerivAt (fun σ ↦ variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t σ)
      (-(variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t s *
        variationalGen u a b (ht₀.1.trans ht₀.2) t₀ x₀ s)) s :=
  TauCeti.hasDerivAt_linearPropagator_right
    (continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀) t s

/-- Cocycle multiplicative property of `variationalMat`. -/
theorem variationalMat_mul_variationalMat (x₀ : EuclideanSpace ℝ (Fin d)) (t r s : ℝ) :
    variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t r *
        variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ r s =
      variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t s :=
  TauCeti.linearPropagator_mul_linearPropagator
    (continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀) t r s

/-- Swapping the time arguments inverts `variationalMat`. -/
theorem variationalMat_mul_swap (x₀ : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t s *
        variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ s t = 1 :=
  TauCeti.linearPropagator_mul_swap
    (continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀) t s

/-- Every value of `variationalMat` is an invertible matrix (`IsUnit`). -/
theorem isUnit_variationalMat (x₀ : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    IsUnit (variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t s) :=
  TauCeti.isUnit_linearPropagator
    (continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀) t s

/-- Positivity of the determinant of `variationalMat`. -/
theorem det_variationalMat_pos (x₀ : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    0 < (variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t s).det :=
  TauCeti.det_linearPropagator_matrix_pos
    (continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀) t s

end VariationalTheory

/-- Constant-Jacobian specialization: when `jacMatrix (fun y ↦ u y τ) y = A` on `[a, b]`,
`variationalMat` reduces to `NormedSpace.exp ((t - s) • A)`. -/
theorem variationalMat_const {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hjac : ∀ y, ∀ τ ∈ Icc a b, jacMatrix (fun z ↦ u z τ) y = A)
    (t s : ℝ) :
    variationalMat u a b hab t₀ x₀ t s = NormedSpace.exp ((t - s) • A) := by
  have hgen : variationalGen u a b hab t₀ x₀ = fun _ ↦ A := funext fun τ ↦ by
    simpa only [variationalGen_def] using hjac _ _ (Set.projIcc a b hab τ).2
  rw [variationalMat_def, hgen]
  convert TauCeti.linearPropagator_const A t s
  exact (Matrix.linftyOpTopologicalSpace_eq (Fin d) (Fin d) ℝ).symm

private lemma eq_linearPropagator_mul_on_Icc {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b) {Y : ℝ → B} (hY_cont : ContinuousOn Y (Icc a b))
    (hY_int : ∀ r ∈ Icc a b, Y r = 1 + ∫ s in t₀..r, p s * Y s) :
    TauCeti.linearPropagator p t t₀ = Y t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let V : ℝ → B := fun r ↦ TauCeti.linearPropagator p r t₀
  have hV_cont : ContinuousOn V (Icc a b) := ((TauCeti.continuous_linearPropagator hp).comp
    (continuous_id.prodMk continuous_const)).continuousOn
  have hY_deriv : ∀ r ∈ Ioo a b, HasDerivAt Y (p r * Y r) r := fun r hr ↦ by
    let g : ℝ → B := fun s ↦ p s * Y (Set.projIcc a b hab s)
    have hg : Continuous g := hp.mul (hY_cont.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc a b hab s).2)
    have hprim := (hg.integral_hasStrictDerivAt t₀ r).hasDerivAt.const_add 1
    have hg_r : g r = p r * Y r := by
      simp only [g, Set.projIcc_of_mem hab (Ioo_subset_Icc_self hr)]
    rw [hg_r] at hprim
    refine hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) fun s hs ↦ ?_)
    rw [hY_int s hs]
    exact congrArg (1 + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [g, Set.projIcc_of_mem hab (uIcc_subset_Icc ht₀ hs hτ)])
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn (s := Icc a b)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun r ↦ V r - Y r)
    (f' := fun r ↦ p r * (V r - Y r)) (δ := 0) (K := M) (ε := 0) ht₀ (hV_cont.sub hY_cont)
    (fun r hr ↦ ((TauCeti.hasDerivAt_linearPropagator_left hp r t₀).sub
      (hY_deriv r hr)).congr_deriv (by rw [mul_sub]))
    (by have h0 := hY_int t₀ ht₀; simp [V, TauCeti.linearPropagator_self hp t₀, h0])
    (fun r hr ↦ by
      rw [add_zero]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hM r (Ioo_subset_Icc_self hr)) (norm_nonneg _))) t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

private lemma jacMatrix_detFlow_eq_one_add_integral
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 1 (fun x ↦ u x τ))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ jacMatrix (fun x ↦ detFlow u a b t₀ x r) x₀) (Icc a b) ∧
    ∀ r ∈ Icc a b, jacMatrix (fun x ↦ detFlow u a b t₀ x r) x₀ =
      1 + ∫ s in t₀..r, variationalGen u a b (ht₀.1.trans ht₀.2) t₀ x₀ s *
        jacMatrix (fun x ↦ detFlow u a b t₀ x s) x₀ := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let E := EuclideanSpace ℝ (Fin d); let F : ℝ → E → E := fun τ x ↦ u x τ
  have hF_cont := continuousOn_swap_u hu_cont
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F p.1) p.2) (Icc a b ×ˢ univ) := by
    intro k hk; have hk1 : k ≤ 1 := by exact_mod_cast hk
    interval_cases k
    · have h0 : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) =
          (continuousMultilinearCurryFin0 ℝ E E).symm ∘ (uncurry F) := by ext p v; simp [uncurry]
      rw [h0]
      exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn hF_cont
    · have h1 : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 1 (F p.1) p.2) =
          (continuousMultilinearCurryFin1 ℝ E E).symm ∘
            (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2) := by
        ext p v; simp [continuousMultilinearCurryFin1_symm_apply]
      rw [h1]
      exact (continuousMultilinearCurryFin1 ℝ E E).symm.continuous.comp_continuousOn hFu_cont
  let Φ : E → C(Icc a b, E) := fun x ↦ ⟨fun s : Icc a b ↦ detFlow u a b t₀ x s,
    (continuousOn_detFlow ht₀ hu_cont hu_lip x).comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  have hΦ_diff : DifferentiableAt ℝ Φ x₀ := ((ODE.contDiff_nonautFlow_path (n := 0) ht₀ hF_cont
    (fun τ hτ ↦ by simpa using hu_smooth τ hτ) hF_iter hu_lip).differentiable (by simp)) x₀
  let DΦ : E →L[ℝ] C(Icc a b, E) := fderiv ℝ Φ x₀
  let Y : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ jacMatrix (fun x ↦ detFlow u a b t₀ x r) x₀
  have hY_cont : ContinuousOn Y (Icc a b) := by
    change ContinuousOn (fun r i j ↦ Y r i j) (Icc a b)
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    have hcomp_cont : Continuous fun r : ℝ ↦
        (DΦ (EuclideanSpace.single j 1)) (Set.projIcc a b hab r) i :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        ((DΦ (EuclideanSpace.single j 1)).continuous.comp (continuous_projIcc (h := hab)))
    refine hcomp_cont.continuousOn.congr fun r hr ↦ ?_
    have hcomp := (ContinuousMap.evalCLM (R := ℝ) (⟨r, hr⟩ : Icc a b)).hasFDerivAt.comp x₀
      hΦ_diff.hasFDerivAt
    have hfn : (fun x ↦ detFlow u a b t₀ x r) =
        ⇑(ContinuousMap.evalCLM (R := ℝ) (⟨r, hr⟩ : Icc a b)) ∘ Φ := rfl
    have hpr : Set.projIcc a b hab r = ⟨r, hr⟩ := Set.projIcc_of_mem hab hr
    change jacMatrix (fun x ↦ detFlow u a b t₀ x r) x₀ i j = _
    rw [jacMatrix_apply, hfn, hcomp.fderiv]
    dsimp only [ContinuousLinearMap.comp_apply]
    rw [ContinuousMap.evalCLM_apply, hpr]
  have hDf_cont : ContinuousOn (fun s ↦ fderiv ℝ (fun x ↦ detFlow u a b t₀ x s) x₀) (Icc a b) := by
    have hfun : (fun s ↦ fderiv ℝ (fun x ↦ detFlow u a b t₀ x s) x₀) =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) ∘ Y := by ext s; simp [Y]
    rw [hfun]; exact Matrix.continuous_toEuclideanCLM.comp_continuousOn hY_cont
  refine ⟨hY_cont, fun r hr ↦ ?_⟩
  let G : E → ℝ → E := fun x s ↦ u (detFlow u a b t₀ x s) s
  let G' : ℝ → E →L[ℝ] E := fun s ↦ (fderiv ℝ (fun y ↦ u y s)
    (detFlow u a b t₀ x₀ s)).comp (fderiv ℝ (fun x ↦ detFlow u a b t₀ x s) x₀)
  let K' : ℝ := max K 0; have hK' : 0 ≤ K' := le_max_right K 0
  let C : ℝ := K' * Real.exp (K' * (b - a)); have hC : 0 ≤ C := by positivity
  have hG_meas : ∀ x : E, ContinuousOn (G x) (Icc a b) := fun x ↦ hu_cont.comp
    ((continuousOn_detFlow ht₀ hu_cont hu_lip x).prodMk continuousOn_id) fun s hs ↦ ⟨mem_univ _, hs⟩
  have hsub : uIcc t₀ r ⊆ Icc a b := uIcc_subset_Icc ht₀ hr
  have hG'_cont : ContinuousOn G' (Icc a b) :=
    (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.continuous.comp_continuousOn
      ((hFu_cont.comp (continuousOn_id.prodMk (continuousOn_detFlow ht₀ hu_cont hu_lip x₀))
        fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk hDf_cont)
  have hG_lip : ∀ᵐ s ∂volume, s ∈ Ι t₀ r → LipschitzOnWith (Real.nnabs C) (fun x ↦ G x s) univ :=
    Eventually.of_forall fun s hs ↦ by
      have hs_icc := hsub (uIoc_subset_uIcc hs)
      rw [Real.nnabs_of_nonneg hC]
      refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
      have h1 : dist (G x s) (G y s) ≤ K' * dist (detFlow u a b t₀ x s) (detFlow u a b t₀ y s) := by
        rw [dist_eq_norm, dist_eq_norm]
        exact (hu_lip s hs_icc _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
      have h2 := dist_detFlow_self_le ht₀ hu_cont (fun τ hτ a₁ a₂ ↦ (hu_lip τ hτ a₁ a₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))) hs_icc x y
      have h3 : |s - t₀| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [hs_icc.1, hs_icc.2, ht₀.1, ht₀.2]
      calc dist (G x s) (G y s) ≤ K' * (dist x y * Real.exp (K' * |s - t₀|)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hK')
        _ ≤ K' * (dist x y * Real.exp (K' * (b - a))) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h3 hK'))
              dist_nonneg) hK'
        _ = ↑C.toNNReal * dist x y := by rw [Real.coe_toNNReal C hC]; simp only [C]; ring
  have hG_diff : ∀ᵐ s ∂volume, s ∈ Ι t₀ r → HasFDerivAt (fun x ↦ G x s) (G' s) x₀ :=
    Eventually.of_forall fun s hs ↦ by
      have hs_icc := hsub (uIoc_subset_uIcc hs)
      have hd1 : DifferentiableAt ℝ (fun x ↦ detFlow u a b t₀ x s) x₀ :=
        ((contDiff_detFlow ht₀ hs_icc (fun τ hτ ↦ by simpa using hu_smooth τ hτ)
          hF_iter hu_lip).differentiable (by simp)) x₀
      exact (((hu_smooth s hs_icc).differentiable (by simp)) _).hasFDerivAt.comp x₀ hd1.hasFDerivAt
  have hderiv_int := (intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip Filter.univ_mem
    (Eventually.of_forall fun x ↦
      ((hG_meas x).mono (uIoc_subset_uIcc.trans hsub)).aestronglyMeasurable measurableSet_uIoc)
    ((hG_meas x₀).mono hsub).intervalIntegrable
    ((hG'_cont.mono (uIoc_subset_uIcc.trans hsub)).aestronglyMeasurable measurableSet_uIoc)
    hG_lip intervalIntegrable_const hG_diff).2
  have hfderiv_eq : fderiv ℝ (fun x ↦ detFlow u a b t₀ x r) x₀ =
      ContinuousLinearMap.id ℝ E + ∫ s in t₀..r, G' s :=
    (((hasFDerivAt_id x₀).add hderiv_int).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      detFlow_eq_integral ht₀ hu_cont hu_lip x hr)).fderiv
  let TL : (E →L[ℝ] E) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ⟨(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap,
      Matrix.continuous_toEuclideanCLM_symm⟩
  have hcomm : ∫ s in t₀..r, TL (G' s) = TL (∫ s in t₀..r, G' s) :=
    TL.intervalIntegral_comp_comm ((hG'_cont.mono hsub).intervalIntegrable)
  have hTL1 : TL (ContinuousLinearMap.id ℝ E) = 1 :=
    map_one (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
  calc Y r = TL (fderiv ℝ (fun x ↦ detFlow u a b t₀ x r) x₀) := rfl
    _ = TL (ContinuousLinearMap.id ℝ E + ∫ s in t₀..r, G' s) := by rw [hfderiv_eq]
    _ = 1 + ∫ s in t₀..r, TL (G' s) := by rw [map_add, hTL1, hcomm]
    _ = 1 + ∫ s in t₀..r, variationalGen u a b hab t₀ x₀ s * Y s :=
        congrArg (1 + ·) (intervalIntegral.integral_congr fun s hs ↦ by
          have hmul : TL (G' s) = (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
              ((fderiv ℝ (fun y ↦ u y s) (detFlow u a b t₀ x₀ s)) *
                (fderiv ℝ (fun x ↦ detFlow u a b t₀ x s) x₀)) := rfl
          rw [hmul, map_mul, variationalGen_of_mem u hab t₀ x₀ (hsub hs)]; rfl)

/-- **Core variational Jacobian theorem**: `variationalMat ... t t₀` equals
`jacMatrix (fun x ↦ detFlow u a b t₀ x t) x₀` for `C¹` globally Lipschitz velocity fields. -/
theorem variationalMat_eq_jacMatrix_detFlow
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 1 (fun x ↦ u x τ))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t t₀ =
      jacMatrix (fun x ↦ detFlow u a b t₀ x t) x₀ := by
  obtain ⟨hY_cont, hY_int⟩ :=
    jacMatrix_detFlow_eq_one_add_integral ht₀ hu_cont hu_smooth hFu_cont hu_lip x₀
  exact eq_linearPropagator_mul_on_Icc
    (continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀) ht₀ ht hY_cont hY_int

end VariationalMatrix

/-! ### 4. Cauchy–Green Deformation Tensor, Deterministic FTLE, and Symmetrization -/

section CauchyGreenAndFTLE

variable {d : ℕ}

/-- Right Cauchy–Green deformation tensor `Δ = Fᵀ * F`. -/
@[expose]
def cauchyGreenTensor (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Fᵀ * F

/-- Unfolded definition of `cauchyGreenTensor`. -/
theorem cauchyGreenTensor_def (F : Matrix (Fin d) (Fin d) ℝ) :
    cauchyGreenTensor F = Fᵀ * F := rfl

/-- Symmetry of `cauchyGreenTensor`. -/
theorem isSymm_cauchyGreenTensor (F : Matrix (Fin d) (Fin d) ℝ) :
    (cauchyGreenTensor F).IsSymm := by
  rw [cauchyGreenTensor_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Hermitian symmetry of `cauchyGreenTensor`. -/
theorem isHermitian_cauchyGreenTensor (F : Matrix (Fin d) (Fin d) ℝ) :
    (cauchyGreenTensor F).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_cauchyGreenTensor F)

/-- Positive semidefiniteness of `cauchyGreenTensor`. -/
theorem posSemidef_cauchyGreenTensor (F : Matrix (Fin d) (Fin d) ℝ) :
    (cauchyGreenTensor F).PosSemidef := by
  simpa only [cauchyGreenTensor_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self F

/-- `cauchyGreenTensor F` is positive definite if and only if `F` is invertible. -/
theorem posDef_cauchyGreenTensor_iff_isUnit (F : Matrix (Fin d) (Fin d) ℝ) :
    (cauchyGreenTensor F).PosDef ↔ IsUnit F :=
  (Matrix.isUnit_iff_posDef_of_transpose_mul_self (cauchyGreenTensor_def F).symm).symm

/-- Invertibility of `F` implies positive definiteness of `cauchyGreenTensor F`. -/
theorem posDef_cauchyGreenTensor_of_isUnit {F : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F) :
    (cauchyGreenTensor F).PosDef :=
  (posDef_cauchyGreenTensor_iff_isUnit F).mpr hF

/-- For invertible `F`, every sorted eigenvalue of `cauchyGreenTensor F` is strictly positive. -/
theorem eigenvalues₀_cauchyGreenTensor_pos {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : IsUnit F) (k : Fin (Fintype.card (Fin d))) :
    0 < (posSemidef_cauchyGreenTensor F).isHermitian.eigenvalues₀ k := by
  have hpd := posDef_cauchyGreenTensor_of_isUnit hF
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq
    (posSemidef_cauchyGreenTensor F).isHermitian k]
  exact hpd.eigenvalues_pos (e k)

/-- Deterministic FTLE `σ_{t₀}^{t₁}(x₀) = |t₁ - t₀|⁻¹ * log √(λ_max(Δ_{t₀}^{t₁}(x₀)))`. -/
@[expose]
noncomputable def detFTLE [NeZero d]
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (|t₁ - t₀|)⁻¹ * Real.log (Real.sqrt
    ((posSemidef_cauchyGreenTensor
      (jacMatrix (fun x ↦ detFlow u a b t₀ x t₁) x₀)).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩))

/-- Unfolded definition of `detFTLE`. -/
theorem detFTLE_def [NeZero d]
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    detFTLE u a b t₀ t₁ x₀ = (|t₁ - t₀|)⁻¹ * Real.log (Real.sqrt
      ((posSemidef_cauchyGreenTensor
        (jacMatrix (fun x ↦ detFlow u a b t₀ x t₁) x₀)).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩)) := rfl

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- `detFTLE` equals `Matrix.ftle ‖F‖ |t₁ - t₀|` in the `ℓ²` operator norm. -/
theorem detFTLE_eq_ftle_opNorm [NeZero d]
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    detFTLE u a b t₀ t₁ x₀ =
      Matrix.ftle ‖jacMatrix (fun x ↦ detFlow u a b t₀ x t₁) x₀‖ |t₁ - t₀| := by
  let F := jacMatrix (fun x ↦ detFlow u a b t₀ x t₁) x₀
  have hsq : ‖F‖ ^ 2 =
      (posSemidef_cauchyGreenTensor F).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    simpa only [cauchyGreenTensor_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self F
  rw [detFTLE_def, ← hsq, Real.sqrt_sq (norm_nonneg F), Matrix.ftle_def, div_eq_inv_mul]

/-- Characterization of `detFTLE` via `variationalMat`. -/
theorem detFTLE_eq_variationalMat_ftle [NeZero d]
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {a b K t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 1 (fun x ↦ u x τ))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    detFTLE u a b t₀ t₁ x₀ =
      Matrix.ftle ‖variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ t₀‖ |t₁ - t₀| := by
  rw [detFTLE_eq_ftle_opNorm u a b t₀ t₁ x₀,
    variationalMat_eq_jacMatrix_detFlow ht₀ ht₁ hu_cont hu_smooth hFu_cont hu_lip x₀]

end OpNorm

/-- Symmetrization `(1 / 2) • (S + Sᵀ)` of a square real matrix. -/
@[expose]
noncomputable def symPart (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (S + Sᵀ)

/-- Unfolded definition of `symPart`. -/
theorem symPart_def (S : Matrix (Fin d) (Fin d) ℝ) :
    symPart S = (1 / 2 : ℝ) • (S + Sᵀ) := rfl

/-- Entrywise evaluation of `symPart`. -/
@[simp, grind =]
theorem symPart_apply (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    symPart S i j = (1 / 2 : ℝ) * (S i j + S j i) := rfl

/-- `symPart S` is always symmetric (`IsSymm`). -/
theorem isSymm_symPart (S : Matrix (Fin d) (Fin d) ℝ) : (symPart S).IsSymm := by
  rw [Matrix.IsSymm]
  simp only [symPart_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

/-- `symPart S` is always Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_symPart (S : Matrix (Fin d) (Fin d) ℝ) : (symPart S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symPart S)

/-- `symPart` fixes any Hermitian (real symmetric) matrix. -/
theorem symPart_eq_self {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian) :
    symPart S = S := by
  rw [symPart_def, Matrix.isHermitian_iff_isSymm.mp hS, ← two_smul ℝ S, smul_smul]; norm_num

/-- `symPart` fixes any symmetric matrix (`IsSymm`). -/
theorem symPart_eq_self_of_isSymm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    symPart S = S :=
  symPart_eq_self (Matrix.isHermitian_iff_isSymm.mpr hS)

end CauchyGreenAndFTLE

end Papers.arxiv_2606_19681
