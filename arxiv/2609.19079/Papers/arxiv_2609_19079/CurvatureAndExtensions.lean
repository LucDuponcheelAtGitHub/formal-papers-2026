/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Bayer, "Trajectory Manifolds for
   Nonlinear Data-Enabled Predictive Control", arXiv:2609.19079,
   https://arxiv.org/abs/2609.19079. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Papers.arxiv_2609_19079.PredictiveCoordinates
public import Papers.arxiv_2609_19079.SampledSystems
public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Extrinsic Second-Order Geometry, Extensions, and Nonlinear Pendulum Witness

This module formalizes Sections 7 and 8 of Arda Bayer's
*Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I: Existence,
Smoothness, and Intrinsic Dimension* (`arXiv:2609.19079`), together with a concrete nonlinear
inverted-pendulum witness satisfying all joint hypotheses:

1. **Second fundamental form and reparametrization invariance (Section 7)**:
   for `C²` dynamics `f` on open `𝒪 ⊆ ℝ^(n + m)` and `w ∈ 𝔅_N^+` with free coordinates
   `q = freeCoordProj n m N w`, we define `Papers.arxiv_2609_19079.behaviorSecondFundamentalForm`
   via `TauCeti.secondFundamentalForm ℝ (rolloutMap f N) q` and
   `Papers.arxiv_2609_19079.behaviorSecondFundamentalFormAt` on tangent perturbations, proving:
   - identification with the orthogonal projection onto `N_w 𝔅_N^+ = (linearizedBehavior f N w)ᗮ`
     of `D²Φ_N(q)[a₁, a₂]`
     (`Papers.arxiv_2609_19079.behaviorSecondFundamentalForm_eq_starProjection`);
   - symmetry (`Papers.arxiv_2609_19079.behaviorSecondFundamentalForm_symm`) and normal-space
     membership (`Papers.arxiv_2609_19079.behaviorSecondFundamentalForm_mem_orthogonal`);
   - invariance under `C²` reparametrizations `ψ` with surjective derivative
     (`Papers.arxiv_2609_19079.behaviorSecondFundamentalForm_reparametrization_invariance`),
     while the raw Hessian difference `D²(Φ_N ∘ ψ) - D²Φ_N(Dψ, Dψ)` lies in `T_w 𝔅_N^+` and need
     not vanish even when `II_w = 0`
     (`Papers.arxiv_2609_19079.exists_reparametrization_hessian_ne_zero_of_lti`).
2. **Input box constraints, manifold with corners, and process noise (Section 8)**:
   - for box constraints `a_j < b_j`, the interior behavior
     `Papers.arxiv_2609_19079.boxInteriorAugmentedBehavior` is a `C^r` embedded submanifold of
     dimension `n + N * m`
     (`Papers.arxiv_2609_19079.isEmbeddedSubmanifold_boxInteriorAugmentedBehavior`),
     while the closed box behavior `Papers.arxiv_2609_19079.boxAugmentedBehavior` carries a
     genuine `C^r` manifold-with-corners structure modeled on
     `𝓘(ℝ, ℝ^n).prod (ModelWithCorners.pi fun _ ↦ 𝓡∂ 1)`
     (`Papers.arxiv_2609_19079.exists_manifoldWithCorners_boxAugmentedBehavior`);
   - for dynamics with process noise `x_{k+1} = f(x_k, u_k, ξ_k)` (`ξ_k ∈ ℝ^(d_ξ)`), treating
     `(u, ξ)` as joint free coordinates produces an embedded submanifold of dimension
     `n + N * (m + d_ξ)`
     (`Papers.arxiv_2609_19079.isEmbeddedSubmanifold_noisyAugmentedBehavior`),
     whereas `(x₀, u)` alone does not uniquely determine the trajectory
     (`Papers.arxiv_2609_19079.exists_distinct_noisy_trajectories_same_init_input`).
3. **Nonlinear inverted pendulum joint witness**:
   `Papers.arxiv_2609_19079.pendulumField` is globally `C^∞` and uniformly state-Lipschitz, so
   its ZOH sampled transition map `sampledFlow` is globally `C^r` (`1 ≤ r : ℕ∞`) and yields a
   nonempty `(2 + N)`-dimensional `C^r` trajectory manifold for every `Δ : ℝ` and horizon `N : ℕ`.

## Main declarations

- `Papers.arxiv_2609_19079.behaviorSecondFundamentalForm`,
  `Papers.arxiv_2609_19079.behaviorSecondFundamentalFormAt`,
  `Papers.arxiv_2609_19079.range_fderiv_rolloutMap_orthogonal_eq`,
  `Papers.arxiv_2609_19079.behaviorSecondFundamentalForm_eq_starProjection`,
  `Papers.arxiv_2609_19079.behaviorSecondFundamentalForm_symm`,
  `Papers.arxiv_2609_19079.behaviorSecondFundamentalForm_reparametrization_invariance`,
  `Papers.arxiv_2609_19079.fderiv_fderiv_rolloutMap_comp_sub_mem_tangent`,
  `Papers.arxiv_2609_19079.exists_reparametrization_hessian_ne_zero_of_lti`.
- `Papers.arxiv_2609_19079.inputBox`, `Papers.arxiv_2609_19079.inputBoxInterior`,
  `Papers.arxiv_2609_19079.boxAugmentedBehavior`,
  `Papers.arxiv_2609_19079.boxInteriorAugmentedBehavior`,
  `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_boxInteriorAugmentedBehavior`,
  `Papers.arxiv_2609_19079.BoxParam`, `Papers.arxiv_2609_19079.boxToFreeCoord`,
  `Papers.arxiv_2609_19079.exists_manifoldWithCorners_boxAugmentedBehavior`.
- `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_noisyAugmentedBehavior`,
  `Papers.arxiv_2609_19079.exists_distinct_noisy_trajectories_same_init_input`.
- `Papers.arxiv_2609_19079.pendulumField`, `Papers.arxiv_2609_19079.contDiff_pendulumField`,
  `Papers.arxiv_2609_19079.lipschitzWith_pendulumField`,
  `Papers.arxiv_2609_19079.pendulum_sampled_joint_witness`.

## Source correspondence

- `part1.tex` (`arXiv:2609.19079`):
  - Section 7 (second fundamental form `II_w` and decoder Hessian remark):
    `behaviorSecondFundamentalForm`, `behaviorSecondFundamentalForm_eq_starProjection`,
    `behaviorSecondFundamentalForm_symm`,
    `behaviorSecondFundamentalForm_reparametrization_invariance`,
    `exists_reparametrization_hessian_ne_zero_of_lti`.
  - Section 8 (input constraints, process noise):
    `isEmbeddedSubmanifold_boxInteriorAugmentedBehavior`,
    `exists_manifoldWithCorners_boxAugmentedBehavior`,
    `isEmbeddedSubmanifold_noisyAugmentedBehavior`,
    `exists_distinct_noisy_trajectories_same_init_input`.
  - Acknowledgments (inverted pendulum motivating system):
    `pendulumField`, `pendulum_sampled_joint_witness`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Metric Module Set TopologicalSpace Topology WithLp
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2609_19079

/-! ### 1. Extrinsic Second-Order Geometry (`II_w`) and Reparametrization Invariance -/

section SecondFundamentalForm

variable {n m : ℕ}

/-- Identification of the normal space of `rolloutMap f N` at `q = freeCoordProj n m N w` with
`(linearizedBehavior f N w)ᗮ` and `im DΓ_N(w)^⊤`. -/
theorem range_fderiv_rolloutMap_orthogonal_eq
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w)).rangeᗮ =
      (linearizedBehavior f N w)ᗮ ∧
    (linearizedBehavior f N w)ᗮ =
      LinearMap.range
        (ContinuousLinearMap.adjoint (fderiv ℝ (constraintMap f N) w)).toLinearMap := by
  have hrange : (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w)).range =
      linearizedBehavior f N w := by
    rw [← submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap h𝒪 hf hw,
      submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw]
  refine ⟨by rw [hrange], orthogonal_linearizedBehavior_eq_range_adjoint h𝒪 hf
    (mem_constraintDomain_iff.mpr fun k ↦ (mem_augmentedBehavior_iff.mp hw k).1)⟩

/-- Extrinsic second fundamental form `II_w` in free-coordinate directions `(a₁, a₂)` at
`w ∈ ℝ^(Nm + (N + 1)n)`, defined via `TauCeti.secondFundamentalForm ℝ (rolloutMap f N)`. -/
noncomputable def behaviorSecondFundamentalForm
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    EuclideanSpace ℝ (Fin (n + N * m)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + N * m)) →L[ℝ]
      EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
  TauCeti.secondFundamentalForm ℝ (rolloutMap f N) (freeCoordProj n m N w)

/-- Defining formula for `Papers.arxiv_2609_19079.behaviorSecondFundamentalForm`. -/
theorem behaviorSecondFundamentalForm_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    behaviorSecondFundamentalForm f N w =
      TauCeti.secondFundamentalForm ℝ (rolloutMap f N) (freeCoordProj n m N w) := by rfl

/-- Extrinsic second fundamental form `II_w(v₁, v₂)` evaluated directly on trajectory tangent
vectors `v₁, v₂` via their unique free-coordinate representatives `freeCoordProj v_i`. -/
noncomputable def behaviorSecondFundamentalFormAt
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
  behaviorSecondFundamentalForm f N w (freeCoordProj n m N v₁) (freeCoordProj n m N v₂)

/-- Defining formula for `Papers.arxiv_2609_19079.behaviorSecondFundamentalFormAt`. -/
theorem behaviorSecondFundamentalFormAt_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    behaviorSecondFundamentalFormAt f N w = fun v₁ v₂ ↦
      behaviorSecondFundamentalForm f N w (freeCoordProj n m N v₁) (freeCoordProj n m N v₂) := by
  rfl

@[simp]
theorem behaviorSecondFundamentalFormAt_apply
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w v₁ v₂ : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    behaviorSecondFundamentalFormAt f N w v₁ v₂ =
      behaviorSecondFundamentalForm f N w (freeCoordProj n m N v₁) (freeCoordProj n m N v₂) := by
  rfl

/-- Formula `II_w(v₁, v₂) = Π_{N_w 𝔅_N^+}(D²Φ_N(q)[a₁, a₂])` projecting the second derivative of
the rollout map onto the normal space `(linearizedBehavior f N w)ᗮ`. -/
theorem behaviorSecondFundamentalForm_eq_starProjection
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    (a₁ a₂ : EuclideanSpace ℝ (Fin (n + N * m))) :
    behaviorSecondFundamentalForm f N w a₁ a₂ =
      (linearizedBehavior f N w)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (rolloutMap f N)) (freeCoordProj n m N w) a₁ a₂) := by
  have hrange : (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w)).range =
      linearizedBehavior f N w := by
    rw [← submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap h𝒪 hf hw,
      submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw]
  simp only [behaviorSecondFundamentalForm, TauCeti.secondFundamentalForm_apply, hrange]

/-- Evaluating `behaviorSecondFundamentalFormAt` on pushforward tangent vectors
`v_i = DΦ_N(freeCoordProj w) a_i` recovers `behaviorSecondFundamentalForm f N w a₁ a₂`. -/
theorem behaviorSecondFundamentalFormAt_fderiv_rolloutMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    (a₁ a₂ : EuclideanSpace ℝ (Fin (n + N * m))) :
    behaviorSecondFundamentalFormAt f N w
        (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w) a₁)
        (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w) a₂) =
      behaviorSecondFundamentalForm f N w a₁ a₂ := by
  have hΦ_diff : DifferentiableAt ℝ (rolloutMap f N) (freeCoordProj n m N w) :=
    ((contDiffOn_rolloutMap h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds
        (rolloutMap_freeCoordProj_of_mem hw).1)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun x ↦ freeCoordProj n m N (rolloutMap f N x))
      ((freeCoordProj n m N).comp (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w)))
      (freeCoordProj n m N w) :=
    (freeCoordProj n m N).hasFDerivAt.comp _ hΦ_diff.hasFDerivAt
  have hid : (fun x ↦ freeCoordProj n m N (rolloutMap f N x)) = id :=
    funext (freeCoordProj_rolloutMap f N)
  rw [hid] at hcomp
  have huniq := hcomp.unique (hasFDerivAt_id (freeCoordProj n m N w))
  have ha₁ : freeCoordProj n m N (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w) a₁) = a₁ :=
    DFunLike.congr_fun huniq a₁
  have ha₂ : freeCoordProj n m N (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w) a₂) = a₂ :=
    DFunLike.congr_fun huniq a₂
  rw [behaviorSecondFundamentalFormAt_apply, ha₁, ha₂]

/-- On trajectory vectors `v₁, v₂`, `behaviorSecondFundamentalFormAt f N w v₁ v₂` equals the normal
projection onto `(linearizedBehavior f N w)ᗮ` of `D²Φ_N(q)[π v₁, π v₂]`. -/
theorem behaviorSecondFundamentalFormAt_eq_starProjection
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    behaviorSecondFundamentalFormAt f N w v₁ v₂ =
      (linearizedBehavior f N w)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (rolloutMap f N)) (freeCoordProj n m N w)
          (freeCoordProj n m N v₁) (freeCoordProj n m N v₂)) :=
  behaviorSecondFundamentalForm_eq_starProjection h𝒪 hf hw _ _

/-- The second fundamental form takes values in the normal space `(linearizedBehavior f N w)ᗮ`. -/
theorem behaviorSecondFundamentalForm_mem_orthogonal
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    (a₁ a₂ : EuclideanSpace ℝ (Fin (n + N * m))) :
    behaviorSecondFundamentalForm f N w a₁ a₂ ∈ (linearizedBehavior f N w)ᗮ := by
  rw [behaviorSecondFundamentalForm_eq_starProjection h𝒪 hf hw]
  exact Submodule.starProjection_apply_mem _ _

/-- Pairing `II_w` against any normal vector `ν ∈ (linearizedBehavior f N w)ᗮ` recovers the
normal component of `D²Φ_N(q)[a₁, a₂]`. -/
theorem inner_behaviorSecondFundamentalForm_of_mem_orthogonal
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    {ν : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} (hν : ν ∈ (linearizedBehavior f N w)ᗮ)
    (a₁ a₂ : EuclideanSpace ℝ (Fin (n + N * m))) :
    ⟪ν, behaviorSecondFundamentalForm f N w a₁ a₂⟫_ℝ =
      ⟪ν, fderiv ℝ (fderiv ℝ (rolloutMap f N)) (freeCoordProj n m N w) a₁ a₂⟫_ℝ := by
  rw [behaviorSecondFundamentalForm_eq_starProjection h𝒪 hf hw,
    ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hν]

/-- Symmetry of the second fundamental form `II_w(a₁, a₂) = II_w(a₂, a₁)` for `C²` dynamics. -/
theorem behaviorSecondFundamentalForm_symm
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 2 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    (a₁ a₂ : EuclideanSpace ℝ (Fin (n + N * m))) :
    behaviorSecondFundamentalForm f N w a₁ a₂ =
      behaviorSecondFundamentalForm f N w a₂ a₁ := by
  have hΦ_at : ContDiffAt ℝ 2 (rolloutMap f N) (freeCoordProj n m N w) :=
    (contDiffOn_rolloutMap h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds
        (rolloutMap_freeCoordProj_of_mem hw).1)
  exact hΦ_at.secondFundamentalForm_apply_comm a₁ a₂

/-- **Reparametrization invariance of the second fundamental form**: for any `C²` reparametrization
`ψ : W → ℝ^(n + Nm)` sending `z ↦ q = freeCoordProj w` with surjective derivative at `z`, the
second fundamental form of the reparametrized decoder `Φ_N ∘ ψ` equals `II_w(Dψ b₁, Dψ b₂)`. -/
theorem behaviorSecondFundamentalForm_reparametrization_invariance
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 2 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    {ψ : W → EuclideanSpace ℝ (Fin (n + N * m))} {z : W}
    (hz : ψ z = freeCoordProj n m N w) (hψ : ContDiffAt ℝ 2 ψ z)
    (hsurj : Surjective (fderiv ℝ ψ z)) (b₁ b₂ : W) :
    TauCeti.secondFundamentalForm ℝ (rolloutMap f N ∘ ψ) z b₁ b₂ =
      behaviorSecondFundamentalForm f N w (fderiv ℝ ψ z b₁) (fderiv ℝ ψ z b₂) := by
  have hΦ_at : ContDiffAt ℝ 2 (rolloutMap f N) (ψ z) :=
    hz ▸ (contDiffOn_rolloutMap h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds
        (rolloutMap_freeCoordProj_of_mem hw).1)
  simpa only [behaviorSecondFundamentalForm, ← hz] using
    hΦ_at.secondFundamentalForm_comp hψ hsurj b₁ b₂

/-- The discrepancy between the raw unprojected Hessian `D²(Φ_N ∘ ψ)(z)[b₁, b₂]` and the pullback
`D²Φ_N(q)[Dψ(z)b₁, Dψ(z)b₂]` equals `DΦ_N(q)(D²ψ(z)[b₁, b₂])`, which lies strictly in the tangent
space `linearizedBehavior f N w` (and is annihilated by normal projection). -/
theorem fderiv_fderiv_rolloutMap_comp_sub_mem_tangent
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 2 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    {ψ : W → EuclideanSpace ℝ (Fin (n + N * m))} {z : W}
    (hz : ψ z = freeCoordProj n m N w) (hψ : ContDiffAt ℝ 2 ψ z) (b₁ b₂ : W) :
    fderiv ℝ (fderiv ℝ (rolloutMap f N ∘ ψ)) z b₁ b₂ -
        fderiv ℝ (fderiv ℝ (rolloutMap f N)) (ψ z) (fderiv ℝ ψ z b₁) (fderiv ℝ ψ z b₂) ∈
      linearizedBehavior f N w := by
  have hΦ_at : ContDiffAt ℝ 2 (rolloutMap f N) (ψ z) :=
    hz ▸ (contDiffOn_rolloutMap h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds
        (rolloutMap_freeCoordProj_of_mem hw).1)
  have hchain := TauCeti.fderiv_fderiv_comp_apply hΦ_at hψ b₁ b₂
  rw [hchain, add_sub_cancel_left, hz]
  have hf1 : ContDiffOn ℝ 1 f 𝒪 := hf.of_le (by norm_num)
  rw [← submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf1 hw,
    submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap h𝒪 hf1 hw]
  exact ⟨fderiv ℝ (fderiv ℝ ψ) z b₁ b₂, rfl⟩

/-- Concrete witness that an unprojected decoder Hessian need not vanish even when the behavior
manifold is flat (`II_w = 0`): for `n = 1, m = 0, N = 1` and identity LTI dynamics `x_{k+1} = x_k`,
`II_0 = 0`, whereas the reparametrization `ψ(t) = t + t^2` yields a nonzero raw Hessian
`D²(Φ_1 ∘ ψ)(0)[1, 1] ≠ 0` while keeping `II_0 = 0`. -/
theorem exists_reparametrization_hessian_ne_zero_of_lti :
    ∃ (w : EuclideanSpace ℝ (Fin (1 * 0 + (1 + 1) * 1)))
      (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      w ∈ augmentedBehavior
        (ltiTransition (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
          (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 1))) univ 1 ∧
      behaviorSecondFundamentalForm
        (ltiTransition (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
          (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 1))) 1 w = 0 ∧
      ContDiff ℝ ∞ ψ ∧ ψ 0 = freeCoordProj 1 0 1 w ∧ Surjective (fderiv ℝ ψ 0) ∧
      fderiv ℝ (fderiv ℝ
        (rolloutMap (ltiTransition (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
          (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 1))) 1 ∘ ψ)) 0
        (WithLp.toLp 2 ![(1 : ℝ)]) (WithLp.toLp 2 ![(1 : ℝ)]) ≠ 0 := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let B : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
  let f := ltiTransition A B
  let w : EuclideanSpace ℝ (Fin (1 * 0 + (1 + 1) * 1)) := 0
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun q ↦ WithLp.toLp 2 fun _ ↦ q 0 + (q 0) ^ 2
  have hw : w ∈ augmentedBehavior f univ 1 := by
    rw [← image_rolloutMap_eq_augmentedBehavior f univ 1]
    refine ⟨0, mem_rolloutDomain_iff.mpr fun _ ↦ mem_univ _, ?_⟩
    rw [← ltiRolloutLinearMap_apply A B 1]
    exact map_zero _
  have hroll_lin : rolloutMap f 1 = ltiRolloutLinearMap A B 1 := by
    funext q
    exact (ltiRolloutLinearMap_apply A B 1 q).symm
  have hII_zero : behaviorSecondFundamentalForm f 1 w = 0 := by
    ext a₁ a₂ i
    rw [behaviorSecondFundamentalForm, TauCeti.secondFundamentalForm_apply, hroll_lin]
    have hfd1 : fderiv ℝ (ltiRolloutLinearMap A B 1) =
        fun _ ↦ ltiRolloutLinearMap A B 1 := by
      funext q
      exact (ltiRolloutLinearMap A B 1).fderiv
    rw [hfd1, (hasFDerivAt_const (ltiRolloutLinearMap A B 1) _).fderiv]
    simp
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hψ_eq : ψ = fun q ↦ q + (q 0) ^ 2 • e1 := by
    funext q
    ext i
    rw [Subsingleton.elim i 0]
    simp [ψ, e1]
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    have hcoord : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) ↦ q 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
    rw [hψ_eq]
    exact contDiff_id.add ((hcoord.pow 2).smul contDiff_const)
  have hproj (q : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
  have hsq (q : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2)
        ((2 * q 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) q := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * y 0)
        ((2 * q 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) q := by
      refine ((hproj q).fun_mul (hproj q)).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    rwa [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * y 0 from funext fun y ↦ sq (y 0)]
  have hquad (q : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 • e1)
        ((2 * q 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight e1) q := by
    refine ((hsq q).smul_const e1).congr_fderiv ?_
    ext v i
    simp [smul_smul]
  have hψ_at (q : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt ψ
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) +
          (2 * q 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight e1) q := by
    rw [hψ_eq]
    exact (hasFDerivAt_id q).fun_add (hquad q)
  have hψ_fderiv0 : fderiv ℝ ψ 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [(hψ_at 0).fderiv]
    simp
  have hhess : fderiv ℝ (fderiv ℝ (rolloutMap f 1 ∘ ψ)) 0 e1 e1 ≠ 0 := by
    have hΦ_at : ContDiffAt ℝ 2 (rolloutMap f 1) (ψ 0) :=
      (contDiffOn_rolloutMap isOpen_univ
        ((contDiff_ltiTransition A B).contDiffOn.of_le (by norm_num)) 1).contDiffAt
        ((isOpen_rolloutDomain isOpen_univ
          (contDiff_ltiTransition A B).continuous.continuousOn 1).mem_nhds
          (mem_rolloutDomain_iff.mpr fun _ ↦ mem_univ _))
    have hchain := TauCeti.fderiv_fderiv_comp_apply hΦ_at
      (hψ_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) e1 e1
    have hΦ2 : fderiv ℝ (fderiv ℝ (rolloutMap f 1)) (ψ 0) = 0 := by
      rw [hroll_lin]
      have hfd1 : fderiv ℝ (ltiRolloutLinearMap A B 1) = fun _ ↦ ltiRolloutLinearMap A B 1 := by
        funext q; exact (ltiRolloutLinearMap A B 1).fderiv
      rw [hfd1, (hasFDerivAt_const (ltiRolloutLinearMap A B 1) _).fderiv]
    have hψ2 : fderiv ℝ (fderiv ℝ ψ) 0 e1 e1 = (2 : ℝ) • e1 := by
      have hfd_ψ : fderiv ℝ ψ = fun q ↦
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) +
            (2 * q 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight e1 :=
        funext fun q ↦ (hψ_at q).fderiv
      have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ 2 * q 0)
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) 0 :=
        (hproj 0).const_mul 2
      have hfd2 : HasFDerivAt (fderiv ℝ ψ)
          (ContinuousLinearMap.smulRight
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight e1)) 0 := by
        rw [hfd_ψ]
        have hzero := hasFDerivAt_const (𝕜 := ℝ)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
          (0 : EuclideanSpace ℝ (Fin 1))
        have hterm := hlin.smul_const
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight e1)
        refine (hzero.fun_add hterm).congr_fderiv ?_
        ext v u i
        simp
      rw [hfd2.fderiv]
      simp [e1, PiLp.proj_apply]
    rw [hchain, hΦ2, zero_apply, zero_apply, zero_add, hψ2, hroll_lin,
      (ltiRolloutLinearMap A B 1).fderiv]
    intro hzero
    have hproj0 := congrArg (freeCoordProj 1 0 1) hzero
    have hfree : freeCoordProj 1 0 1 (ltiRolloutLinearMap A B 1 ((2 : ℝ) • e1)) =
        (2 : ℝ) • e1 := by
      rw [ltiRolloutLinearMap_apply]
      exact freeCoordProj_rolloutMap f 1 ((2 : ℝ) • e1)
    rw [hfree, map_zero] at hproj0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hproj0
    simp [e1] at h0
  refine ⟨w, ψ, hw, hII_zero, hψ_cd, ?_, ?_, hhess⟩
  · ext i
    simp [ψ, w]
  · rw [hψ_fderiv0]
    exact surjective_id

end SecondFundamentalForm

/-! ### 2. Input Box Constraints: Interior Manifold and Manifold with Corners -/

section InputBoxConstraints

variable {n m : ℕ}

/-- Closed input box `∏_{j} [a_j, b_j] ⊆ ℝ^(N * m)`. -/
def inputBox {N : ℕ} (a b : Fin (N * m) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (N * m))) :=
  {u | ∀ j : Fin (N * m), u j ∈ Icc (a j) (b j)}

/-- Open interior `∏_{j} (a_j, b_j) ⊆ ℝ^(N * m)` of the input box. -/
def inputBoxInterior {N : ℕ} (a b : Fin (N * m) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (N * m))) :=
  {u | ∀ j : Fin (N * m), u j ∈ Ioo (a j) (b j)}

@[simp, grind =]
theorem mem_inputBox_iff {N : ℕ} {a b : Fin (N * m) → ℝ}
    {u : EuclideanSpace ℝ (Fin (N * m))} :
    u ∈ inputBox a b ↔ ∀ j : Fin (N * m), u j ∈ Icc (a j) (b j) :=
  Iff.rfl

@[simp, grind =]
theorem mem_inputBoxInterior_iff {N : ℕ} {a b : Fin (N * m) → ℝ}
    {u : EuclideanSpace ℝ (Fin (N * m))} :
    u ∈ inputBoxInterior a b ↔ ∀ j : Fin (N * m), u j ∈ Ioo (a j) (b j) :=
  Iff.rfl

/-- `inputBoxInterior a b` is open in `ℝ^(N * m)`. -/
theorem isOpen_inputBoxInterior {N : ℕ} (a b : Fin (N * m) → ℝ) :
    IsOpen (inputBoxInterior a b) := by
  have heq : inputBoxInterior a b =
      ⋂ j : Fin (N * m), (fun u : EuclideanSpace ℝ (Fin (N * m)) ↦ u j) ⁻¹' Ioo (a j) (b j) := by
    ext u
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (N * m)) j).continuous

/-- Box-constrained finite-horizon behavior `{w ∈ 𝔅_N^+ | u ∈ ∏ [a_j, b_j]}`. -/
def boxAugmentedBehavior
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) (a b : Fin (N * m) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :=
  {w ∈ augmentedBehavior f 𝒪 N | trajectoryInputs w ∈ inputBox a b}

/-- Defining equality for `Papers.arxiv_2609_19079.boxAugmentedBehavior`. -/
theorem boxAugmentedBehavior_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) (a b : Fin (N * m) → ℝ) :
    boxAugmentedBehavior f 𝒪 N a b =
      {w ∈ augmentedBehavior f 𝒪 N | trajectoryInputs w ∈ inputBox a b} := by rfl

@[simp, grind =]
theorem mem_boxAugmentedBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ} {a b : Fin (N * m) → ℝ}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} :
    w ∈ boxAugmentedBehavior f 𝒪 N a b ↔
      w ∈ augmentedBehavior f 𝒪 N ∧ trajectoryInputs w ∈ inputBox a b :=
  Iff.rfl

/-- Interior of the box-constrained finite-horizon behavior `{w ∈ 𝔅_N^+ | u ∈ ∏ (a_j, b_j)}`. -/
def boxInteriorAugmentedBehavior
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) (a b : Fin (N * m) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :=
  {w ∈ augmentedBehavior f 𝒪 N | trajectoryInputs w ∈ inputBoxInterior a b}

/-- Defining equality for `Papers.arxiv_2609_19079.boxInteriorAugmentedBehavior`. -/
theorem boxInteriorAugmentedBehavior_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) (a b : Fin (N * m) → ℝ) :
    boxInteriorAugmentedBehavior f 𝒪 N a b =
      {w ∈ augmentedBehavior f 𝒪 N | trajectoryInputs w ∈ inputBoxInterior a b} := by rfl

@[simp, grind =]
theorem mem_boxInteriorAugmentedBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ} {a b : Fin (N * m) → ℝ}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} :
    w ∈ boxInteriorAugmentedBehavior f 𝒪 N a b ↔
      w ∈ augmentedBehavior f 𝒪 N ∧ trajectoryInputs w ∈ inputBoxInterior a b :=
  Iff.rfl

/-- Interior of the box-constrained trajectory behavior is a `C^r` embedded submanifold of
dimension `n + N * m`. -/
theorem isEmbeddedSubmanifold_boxInteriorAugmentedBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) (a b : Fin (N * m) → ℝ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (n + N * m)
      (boxInteriorAugmentedBehavior f 𝒪 N a b) := by
  have heq : boxInteriorAugmentedBehavior f 𝒪 N a b =
      augmentedBehavior f 𝒪 N ∩
        (trajectoryInputs (m := m) (n := n) (N := N) ⁻¹' inputBoxInterior a b) := rfl
  rw [heq]
  exact Manifold.isEmbeddedSubmanifold_inter_isOpen
    (isEmbeddedSubmanifold_augmentedBehavior h𝒪 hf N)
    ((isOpen_inputBoxInterior a b).preimage (trajectoryInputs).continuous)

/-- Box-constrained free-coordinate manifold-with-corners carrier
`ℝ^n × ∏_{j : Fin (N * m)} [a_j, b_j]`. -/
abbrev BoxParam (n m N : ℕ) (a b : Fin (N * m) → ℝ) :=
  EuclideanSpace ℝ (Fin n) × (∀ j : Fin (N * m), Icc (a j) (b j))

/-- Canonical embedding of `BoxParam n m N a b` into `ℝ^(n + N * m)`. -/
noncomputable def boxToFreeCoord {N : ℕ} {a b : Fin (N * m) → ℝ}
    (p : BoxParam n m N a b) : EuclideanSpace ℝ (Fin (n + N * m)) :=
  (freeCoordEquiv n m N).symm (p.1, WithLp.toLp 2 fun j ↦ (p.2 j).1)

/-- Defining equality for `Papers.arxiv_2609_19079.boxToFreeCoord`. -/
theorem boxToFreeCoord_def {N : ℕ} (a b : Fin (N * m) → ℝ) :
    (boxToFreeCoord (n := n) (m := m) (N := N) (a := a) (b := b)) =
      fun p ↦ (freeCoordEquiv n m N).symm (p.1, WithLp.toLp 2 fun j ↦ (p.2 j).1) := by rfl

@[simp]
theorem freeInitState_boxToFreeCoord {N : ℕ} {a b : Fin (N * m) → ℝ}
    (p : BoxParam n m N a b) :
    freeInitState (boxToFreeCoord p) = p.1 := by
  simp [boxToFreeCoord]

@[simp]
theorem freeInputSeq_boxToFreeCoord {N : ℕ} {a b : Fin (N * m) → ℝ}
    (p : BoxParam n m N a b) :
    freeInputSeq (boxToFreeCoord p) = WithLp.toLp 2 fun j ↦ (p.2 j).1 := by
  simp [boxToFreeCoord]

/-- Continuity of `boxToFreeCoord`. -/
theorem continuous_boxToFreeCoord {N : ℕ} {a b : Fin (N * m) → ℝ} :
    Continuous (boxToFreeCoord (n := n) (m := m) (N := N) (a := a) (b := b)) := by
  refine (freeCoordEquiv n m N).symm.continuous.comp (continuous_fst.prodMk ?_)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (N * m) ↦ ℝ)).comp
    (continuous_pi fun j ↦ continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))

/-- `C^r` smoothness of `boxToFreeCoord` from the manifold-with-corners model
`𝓘(ℝ, ℝ^n).prod (ModelWithCorners.pi fun _ ↦ 𝓡∂ 1)` into `ℝ^(n + N * m)`. -/
theorem contMDiff_boxToFreeCoord {N : ℕ} {a b : Fin (N * m) → ℝ}
    [∀ j : Fin (N * m), Fact (a j < b j)] (r : ℕ∞ω) :
    ContMDiff
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod (ModelWithCorners.pi fun _ : Fin (N * m) ↦ 𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m))) r
      (boxToFreeCoord (n := n) (m := m) (N := N) (a := a) (b := b)) := by
  let Ibox := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod
    (ModelWithCorners.pi fun _ : Fin (N * m) ↦ 𝓡∂ 1)
  have hfst : ContMDiff Ibox 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
      (Prod.fst : BoxParam n m N a b → EuclideanSpace ℝ (Fin n)) :=
    contMDiff_fst (M := EuclideanSpace ℝ (Fin n)) (N := ∀ j : Fin (N * m), Icc (a j) (b j))
  have hsnd_box : ContMDiff Ibox (ModelWithCorners.pi fun _ : Fin (N * m) ↦ 𝓡∂ 1) r
      (Prod.snd : BoxParam n m N a b → ∀ j : Fin (N * m), Icc (a j) (b j)) :=
    contMDiff_snd (M := EuclideanSpace ℝ (Fin n)) (N := ∀ j : Fin (N * m), Icc (a j) (b j))
  have hpi : ContMDiff Ibox 𝓘(ℝ, Fin (N * m) → ℝ) r
      (fun p : BoxParam n m N a b ↦ fun j : Fin (N * m) ↦ (p.2 j).1) := by
    rw [contMDiff_pi_module_iff]
    intro j
    exact (contMDiff_subtypeVal_Icc (x := a j) (y := b j) (n := r)).comp
      ((contMDiff_apply (i := j)).comp hsnd_box)
  have hsnd : ContMDiff Ibox 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m))) r
      (fun p : BoxParam n m N a b ↦ WithLp.toLp 2 fun j : Fin (N * m) ↦ (p.2 j).1) := by
    have hE := (EuclideanSpace.equiv (Fin (N * m)) ℝ).symm.toContinuousLinearMap.contDiff (n := r)
    exact hE.contMDiff.comp hpi
  exact ((freeCoordEquiv n m N).symm.toContinuousLinearMap.contDiff (n := r)).contMDiff.comp
    (hfst.prodMk_space hsnd)

/-- Open admissible domain inside `BoxParam n m N a b` where the `N`-step rollout remains in `𝒪`. -/
noncomputable def boxAdmissibleDomain
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) (a b : Fin (N * m) → ℝ) :
    Set (BoxParam n m N a b) :=
  boxToFreeCoord ⁻¹' rolloutDomain f 𝒪 N

/-- Defining equality for `Papers.arxiv_2609_19079.boxAdmissibleDomain`. -/
theorem boxAdmissibleDomain_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) (a b : Fin (N * m) → ℝ) :
    boxAdmissibleDomain f 𝒪 N a b = boxToFreeCoord ⁻¹' rolloutDomain f 𝒪 N := by rfl

@[simp, grind =]
theorem mem_boxAdmissibleDomain_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ} {a b : Fin (N * m) → ℝ}
    {p : BoxParam n m N a b} :
    p ∈ boxAdmissibleDomain f 𝒪 N a b ↔ boxToFreeCoord p ∈ rolloutDomain f 𝒪 N :=
  Iff.rfl

/-- **Manifold-with-corners structure on the box-constrained trajectory set**:
under `a_j < b_j` (`∀ j`), open `𝒪`, and `C^r` dynamics `f`, the open subset
`boxAdmissibleDomain f 𝒪 N a b ⊆ BoxParam n m N a b` is homeomorphic via the rollout map to
`boxAugmentedBehavior f 𝒪 N a b`, inducing a `C^r` manifold-with-corners structure modeled on
`𝓘(ℝ, ℝ^n).prod (ModelWithCorners.pi fun _ ↦ 𝓡∂ 1)` for which the rollout map is a `C^r`
diffeomorphism and the ambient inclusion into `ℝ^(Nm + (N + 1)n)` is `C^r`. -/
theorem exists_manifoldWithCorners_boxAugmentedBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ)
    (a b : Fin (N * m) → ℝ) [∀ j : Fin (N * m), Fact (a j < b j)] :
    let Ibox := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod
      (ModelWithCorners.pi fun _ : Fin (N * m) ↦ 𝓡∂ 1)
    let Hbox := ModelProd (EuclideanSpace ℝ (Fin n))
      (ModelPi fun _ : Fin (N * m) ↦ EuclideanHalfSpace 1)
    let hOpen : IsOpen (boxAdmissibleDomain f 𝒪 N a b) :=
      (boxAdmissibleDomain_def f 𝒪 N a b).symm ▸
        (isOpen_rolloutDomain h𝒪 hf.continuousOn N).preimage continuous_boxToFreeCoord
    ∃ C : ChartedSpace Hbox (boxAugmentedBehavior f 𝒪 N a b),
      let _ := C
      IsManifold Ibox r (boxAugmentedBehavior f 𝒪 N a b) ∧
      ContMDiff Ibox 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
        (Subtype.val : boxAugmentedBehavior f 𝒪 N a b → _) ∧
      ∃ Φ : Opens.mk (boxAdmissibleDomain f 𝒪 N a b) hOpen ≃ₘ^r⟮Ibox, Ibox⟯
          (boxAugmentedBehavior f 𝒪 N a b),
        (∀ p : Opens.mk (boxAdmissibleDomain f 𝒪 N a b) hOpen,
          (Φ p).1 = rolloutMap f N (boxToFreeCoord p.1)) := by
  intro Ibox Hbox hOpen
  let D := Opens.mk (boxAdmissibleDomain f 𝒪 N a b) hOpen
  have hmanPi : ∀ j : Fin (N * m), IsManifold (𝓡∂ 1) r (Icc (a j) (b j)) :=
    fun j ↦ inferInstance
  have hmanBox : IsManifold Ibox r (BoxParam n m N a b) := inferInstance
  have hmanD : IsManifold Ibox r D := inferInstance
  let toFun : D → boxAugmentedBehavior f 𝒪 N a b := fun p ↦
    ⟨rolloutMap f N (boxToFreeCoord p.1), rolloutMap_mem_augmentedBehavior_iff.mpr p.2, by
      intro j
      rw [trajectoryInputs_rolloutMap]
      have hfree : freeInputSeq (boxToFreeCoord p.1) =
          WithLp.toLp 2 (fun j ↦ (p.1.2 j).1) := by
        simp [boxToFreeCoord]
      rw [hfree]
      exact (p.1.2 j).2⟩
  let invFun : boxAugmentedBehavior f 𝒪 N a b → D := fun w ↦
    ⟨(trajectoryStateAt 0 w.1, fun j ↦ ⟨(trajectoryInputs w.1) j, w.2.2 j⟩), by
      have hmem := (rolloutMap_freeCoordProj_of_mem w.2.1).1
      have hq : boxToFreeCoord
          (trajectoryStateAt 0 w.1, fun j ↦ ⟨(trajectoryInputs w.1) j, w.2.2 j⟩) =
          freeCoordProj n m N w.1 := by
        apply (freeCoordEquiv n m N).injective
        rw [boxToFreeCoord, ContinuousLinearEquiv.apply_symm_apply, freeCoordProj_apply]
        ext1
        · rw [← freeInitState_apply]
          exact (freeInitState_behaviorSplitEquiv w.1).symm
        · ext j
          change (WithLp.toLp 2 (fun j ↦ (trajectoryInputs w.1) j)) j = _
          rw [← freeInputSeq_apply]
          exact (congrArg (fun u : EuclideanSpace ℝ (Fin (N * m)) ↦ u j)
            (freeInputSeq_behaviorSplitEquiv w.1)).symm
      change ((trajectoryStateAt 0 w.1, fun j ↦ ⟨(trajectoryInputs w.1) j, w.2.2 j⟩)) ∈
        boxAdmissibleDomain f 𝒪 N a b
      rw [mem_boxAdmissibleDomain_iff, hq]
      exact hmem⟩
  let eBox : D ≃ₜ boxAugmentedBehavior f 𝒪 N a b :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun p ↦ by
        apply Subtype.ext
        ext1
        · simp [invFun, toFun, boxToFreeCoord]
        · funext j
          apply Subtype.ext
          simp [invFun, toFun, boxToFreeCoord]
      right_inv := fun w ↦ by
        apply Subtype.ext
        change rolloutMap f N (boxToFreeCoord _) = w.1
        have hq : boxToFreeCoord
            (trajectoryStateAt 0 w.1, fun j ↦ ⟨(trajectoryInputs w.1) j, w.2.2 j⟩) =
            freeCoordProj n m N w.1 := by
          apply (freeCoordEquiv n m N).injective
          rw [boxToFreeCoord, ContinuousLinearEquiv.apply_symm_apply, freeCoordProj_apply]
          ext1
          · rw [← freeInitState_apply]
            exact (freeInitState_behaviorSplitEquiv w.1).symm
          · ext j
            change (WithLp.toLp 2 (fun j ↦ (trajectoryInputs w.1) j)) j = _
            rw [← freeInputSeq_apply]
            exact (congrArg (fun u : EuclideanSpace ℝ (Fin (N * m)) ↦ u j)
              (freeInputSeq_behaviorSplitEquiv w.1)).symm
        rw [hq]
        exact (rolloutMap_freeCoordProj_of_mem w.2.1).2
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hf0 : ContDiffOn ℝ 0 f 𝒪 := contDiffOn_zero.mpr hf.continuousOn
        exact (contDiffOn_rolloutMap h𝒪 hf0 N).continuousOn.comp_continuous
          (continuous_boxToFreeCoord.comp continuous_subtype_val) fun p ↦ p.2
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine ((trajectoryStateAt 0).continuous.comp continuous_subtype_val).prodMk ?_
        refine continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (N * m)) j).continuous.comp
          ((trajectoryInputs).continuous.comp continuous_subtype_val)) }
  let C : ChartedSpace Hbox (boxAugmentedBehavior f 𝒪 N a b) := eBox.symm.pullbackChartedSpace
  let _ := C
  have hman : IsManifold Ibox r (boxAugmentedBehavior f 𝒪 N a b) :=
    eBox.symm.pullback_isManifold Ibox r
  let Φ : D ≃ₘ^r⟮Ibox, Ibox⟯ (boxAugmentedBehavior f 𝒪 N a b) :=
    (eBox.symm.pullbackDiffeomorph Ibox r).symm
  have hΦ_coe : ∀ p : D, Φ p = eBox p := fun p ↦ by
    change (eBox.symm.pullbackDiffeomorph Ibox r).symm p = eBox p
    rw [Homeomorph.coe_pullbackDiffeomorph_symm]
    rfl
  have hval : ContMDiff Ibox 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
      (Subtype.val : boxAugmentedBehavior f 𝒪 N a b → _) := by
    have hcomp : (Subtype.val : boxAugmentedBehavior f 𝒪 N a b → _) =
        (fun p : D ↦ rolloutMap f N (boxToFreeCoord p.1)) ∘ Φ.symm := by
      funext w
      have hsymm : Φ.symm w = eBox.symm w := by
        change (eBox.symm.pullbackDiffeomorph Ibox r) w = eBox.symm w
        rw [Homeomorph.coe_pullbackDiffeomorph]
      rw [Function.comp_apply, hsymm]
      exact congrArg (fun z : boxAugmentedBehavior f 𝒪 N a b ↦ z.1)
        (eBox.apply_symm_apply w).symm
    rw [hcomp]
    have hroll : ContMDiff Ibox 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
        (fun p : D ↦ rolloutMap f N (boxToFreeCoord p.1)) :=
      (contDiffOn_rolloutMap h𝒪 hf N).contMDiffOn.comp_contMDiff
        ((contMDiff_boxToFreeCoord r).comp contMDiff_subtype_val) fun p ↦ p.2
    exact hroll.comp Φ.symm.contMDiff
  exact ⟨C, hman, hval, Φ, fun p ↦ by rw [hΦ_coe]; rfl⟩

end InputBoxConstraints

/-! ### 3. Process Noise Extension -/

section ProcessNoise

variable {n m dξ : ℕ}

/-- When process noise `ξ_k ∈ ℝ^(d_ξ)` enters `x_{k+1} = f(x_k, u_k, ξ_k)` and is treated as an
additional free coordinate alongside `(x₀, u)`, the joint finite-horizon behavior is a `C^r`
embedded submanifold of dimension `n + N * (m + d_ξ) = (n + N * m) + N * d_ξ`. -/
theorem isEmbeddedSubmanifold_noisyAugmentedBehavior
    {fNoise : EuclideanSpace ℝ (Fin (n + (m + dξ))) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + (m + dξ))))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r fNoise 𝒪) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * (m + dξ) + (N + 1) * n))) r ((n + N * m) + N * dξ)
      (augmentedBehavior fNoise 𝒪 N) := by
  have hdim : n + N * (m + dξ) = (n + N * m) + N * dξ := by ring
  rw [← hdim]
  exact isEmbeddedSubmanifold_augmentedBehavior h𝒪 hf N

/-- Without including process noise `ξ` as a free coordinate, `(x₀, u)` alone no longer uniquely
determines a trajectory: for `x_{k+1} = x_k + u_k + ξ_k` (`n = m = d_ξ = N = 1`), distinct noise
realizations produce distinct trajectories in `𝔅_1^+` sharing the same `(x₀, u₀)`. -/
theorem exists_distinct_noisy_trajectories_same_init_input :
    let fNoise : EuclideanSpace ℝ (Fin (1 + (1 + 1))) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 ![z 0 + z 1 + z 2]
    ∃ w₁ ∈ augmentedBehavior fNoise univ 1, ∃ w₂ ∈ augmentedBehavior fNoise univ 1,
      trajectoryStateAt 0 w₁ = trajectoryStateAt 0 w₂ ∧
      (stateInputEquiv 1 1 (trajectoryInputAt 0 w₁)).1 =
        (stateInputEquiv 1 1 (trajectoryInputAt 0 w₂)).1 ∧
      w₁ ≠ w₂ := by
  intro fNoise
  let ξ₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let q₁ : EuclideanSpace ℝ (Fin (1 + 1 * (1 + 1))) :=
    (freeCoordEquiv 1 (1 + 1) 1).symm
      (0, (blockSeqEquiv 1 (1 + 1)).symm fun _ ↦ (stateInputEquiv 1 1).symm (0, 0))
  let q₂ : EuclideanSpace ℝ (Fin (1 + 1 * (1 + 1))) :=
    (freeCoordEquiv 1 (1 + 1) 1).symm
      (0, (blockSeqEquiv 1 (1 + 1)).symm fun _ ↦ (stateInputEquiv 1 1).symm (0, ξ₂))
  refine ⟨rolloutMap fNoise 1 q₁,
    rolloutMap_mem_augmentedBehavior_iff.mpr (mem_rolloutDomain_iff.mpr fun _ ↦ mem_univ _),
    rolloutMap fNoise 1 q₂,
    rolloutMap_mem_augmentedBehavior_iff.mpr (mem_rolloutDomain_iff.mpr fun _ ↦ mem_univ _),
    ?_, ?_, ?_⟩
  · simp only [q₁, q₂, trajectoryStateAt_zero_rolloutMap, freeInitState_symm]
  · simp only [q₁, q₂, trajectoryInputAt_rolloutMap, freeInputAt_symm, blockAt_symm_blockSeqEquiv,
      ContinuousLinearEquiv.apply_symm_apply]
  · intro h
    have hq := rolloutMap_injective fNoise 1 h
    have h2 := congrArg
      (fun q : EuclideanSpace ℝ (Fin (1 + 1 * (1 + 1))) ↦
        (stateInputEquiv 1 1 (freeInputAt 0 q)).2 0) hq
    simp only [q₁, q₂, freeInputAt_symm, blockAt_symm_blockSeqEquiv,
      ContinuousLinearEquiv.apply_symm_apply] at h2
    change (0 : ℝ) = ξ₂ 0 at h2
    have hξ : ξ₂ 0 = 1 := rfl
    linarith

end ProcessNoise

/-! ### 4. Concrete Nonlinear Inverted Pendulum Joint Witness -/

section PendulumWitness

/-- Continuous-time nonlinear inverted pendulum vector field
`F(θ, ω, u) = (ω, c₀ * sin θ - c₁ * ω + c₂ * u)` on `ℝ^(2 + 1)`. -/
noncomputable def pendulumField (c₀ c₁ c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 + 1))) : EuclideanSpace ℝ (Fin 2) :=
  let x := (stateInputEquiv 2 1 z).1
  let u := (stateInputEquiv 2 1 z).2
  WithLp.toLp 2 (Fin.cases (x 1) (fun _ ↦ c₀ * Real.sin (x 0) - c₁ * x 1 + c₂ * u 0))

/-- Evaluation of `pendulumField c₀ c₁ c₂` at coordinate `0` (angular velocity `ω`). -/
@[simp]
theorem pendulumField_apply_zero (c₀ c₁ c₂ : ℝ) (z : EuclideanSpace ℝ (Fin (2 + 1))) :
    pendulumField c₀ c₁ c₂ z 0 = (stateInputEquiv 2 1 z).1 1 := by rfl

/-- Evaluation of `pendulumField c₀ c₁ c₂` at coordinate `1` (angular acceleration). -/
@[simp]
theorem pendulumField_apply_one (c₀ c₁ c₂ : ℝ) (z : EuclideanSpace ℝ (Fin (2 + 1))) :
    pendulumField c₀ c₁ c₂ z 1 =
      c₀ * Real.sin ((stateInputEquiv 2 1 z).1 0) -
        c₁ * (stateInputEquiv 2 1 z).1 1 + c₂ * (stateInputEquiv 2 1 z).2 0 := by rfl

/-- The nonlinear inverted pendulum vector field is globally `C^∞`. -/
theorem contDiff_pendulumField (c₀ c₁ c₂ : ℝ) :
    ContDiff ℝ ∞ (pendulumField c₀ c₁ c₂) := by
  have hx0 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (2 + 1)) ↦
      (stateInputEquiv 2 1 z).1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (stateInputEquiv 2 1).toContinuousLinearMap)).contDiff
  have hx1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (2 + 1)) ↦
      (stateInputEquiv 2 1 z).1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (stateInputEquiv 2 1).toContinuousLinearMap)).contDiff
  have hu0 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (2 + 1)) ↦
      (stateInputEquiv 2 1 z).2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (stateInputEquiv 2 1).toContinuousLinearMap)).contDiff
  have hcoord : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (2 + 1)) ↦
      fun i : Fin 2 ↦ pendulumField c₀ c₁ c₂ z i) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hx1
    · exact ((contDiff_const.mul (hx0.sin)).sub (contDiff_const.mul hx1)).add
        (contDiff_const.mul hu0)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp hcoord

/-- For each constant input `u`, the nonlinear inverted pendulum vector field is globally Lipschitz
in the state `x = (θ, ω) ∈ ℝ²`. -/
theorem lipschitzWith_pendulumField (c₀ c₁ c₂ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (x, u))) := by
  let K : ℝ≥0 := 1 + ‖c₀‖₊ + ‖c₁‖₊
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
  have hx0 : |x 0 - y 0| ≤ dist x y := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using
      (PiLp.norm_apply_le (x - y) 0 : ‖(x - y) 0‖ ≤ ‖x - y‖)
  have hx1 : |x 1 - y 1| ≤ dist x y := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using
      (PiLp.norm_apply_le (x - y) 1 : ‖(x - y) 1‖ ≤ ‖x - y‖)
  have hcomp0 : |pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (x, u)) 0 -
      pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (y, u)) 0| ≤
      (1 : ℝ) * dist x y := by
    simpa [pendulumField_apply_zero, one_mul] using hx1
  have hcomp1 : |pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (x, u)) 1 -
      pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (y, u)) 1| ≤
      (‖c₀‖ + ‖c₁‖) * dist x y := by
    have hdiff :
        pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (x, u)) 1 -
          pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (y, u)) 1 =
          c₀ * (Real.sin (x 0) - Real.sin (y 0)) - c₁ * (x 1 - y 1) := by
      simp only [pendulumField_apply_one, ContinuousLinearEquiv.apply_symm_apply]
      ring
    rw [hdiff]
    calc
      |c₀ * (Real.sin (x 0) - Real.sin (y 0)) - c₁ * (x 1 - y 1)|
          ≤ |c₀ * (Real.sin (x 0) - Real.sin (y 0))| + |c₁ * (x 1 - y 1)| := abs_sub _ _
      _ = ‖c₀‖ * |Real.sin (x 0) - Real.sin (y 0)| + ‖c₁‖ * |x 1 - y 1| := by
        simp [abs_mul, Real.norm_eq_abs]
      _ ≤ ‖c₀‖ * dist x y + ‖c₁‖ * dist x y := by
        gcongr
        exact hsin.trans hx0
      _ = (‖c₀‖ + ‖c₁‖) * dist x y := by ring
  rw [PiLp.dist_eq_of_L2]
  calc
    Real.sqrt (∑ i : Fin 2, dist
        (pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (x, u)) i)
        (pendulumField c₀ c₁ c₂ ((stateInputEquiv 2 1).symm (y, u)) i) ^ 2)
        ≤ Real.sqrt ((1 * dist x y) ^ 2 + ((‖c₀‖ + ‖c₁‖) * dist x y) ^ 2) := by
          rw [Fin.sum_univ_two]
          apply Real.sqrt_le_sqrt
          apply add_le_add
          · simpa only [Real.dist_eq] using pow_le_pow_left₀ (abs_nonneg _) hcomp0 2
          · simpa only [Real.dist_eq] using pow_le_pow_left₀ (abs_nonneg _) hcomp1 2
    _ ≤ (1 + (‖c₀‖ + ‖c₁‖)) * dist x y := by
      have h0 : 0 ≤ (1 : ℝ) * dist x y := mul_nonneg zero_le_one dist_nonneg
      have h1 : 0 ≤ (‖c₀‖ + ‖c₁‖) * dist x y :=
        mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) dist_nonneg
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    _ = ((K : ℝ≥0) : ℝ) * dist x y := by
      push_cast [K]
      ring

/-- **Joint intended-domain sanity check on the ZOH sampled nonlinear inverted pendulum**:
for every parameter triple `(c₀, c₁, c₂)`, sampling time `Δ : ℝ`, horizon `N : ℕ`, and regularity
`r : ℕ∞` with `1 ≤ r`, the ZOH sampled behavior `𝔅_N^+(S_Δ)` of the inverted pendulum is a
nonempty `(2 + N)`-dimensional `C^r` embedded submanifold of `ℝ^(N + 2(N + 1))` globally
diffeomorphic to `ℝ^(2 + N)`, and any continuous exact reconstruction `D ∘ E = id` requires
latent dimension `p ≥ 2 + N`. -/
theorem pendulum_sampled_joint_witness (c₀ c₁ c₂ Δ : ℝ) (N : ℕ) {r : ℕ∞} (hr : 1 ≤ r) :
    let F := pendulumField c₀ c₁ c₂
    let f := sampledFlow F isOpen_univ Δ
    sampledDomain F isOpen_univ Δ = univ ∧
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * 1 + (N + 1) * 2))) r (2 + N * 1)
      (augmentedBehavior f univ N) ∧
    (augmentedBehavior f univ N).Nonempty ∧
    (∀ (p : ℕ) (𝒜 : Set (EuclideanSpace ℝ (Fin p)))
      (E : EuclideanSpace ℝ (Fin (N * 1 + (N + 1) * 2)) → EuclideanSpace ℝ (Fin p))
      (D : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (N * 1 + (N + 1) * 2))),
      ContinuousOn E (augmentedBehavior f univ N) → ContinuousOn D 𝒜 →
      E '' augmentedBehavior f univ N ⊆ 𝒜 →
      (∀ w ∈ augmentedBehavior f univ N, D (E w) = w) → 2 + N * 1 ≤ p) := by
  intro F f
  have hdom : sampledDomain F isOpen_univ Δ = univ :=
    sampledDomain_eq_univ_of_lipschitz (lipschitzWith_pendulumField c₀ c₁ c₂) Δ
  have hf_cd : ContDiff ℝ r f :=
    contDiff_sampledFlow_of_lipschitz hr
      ((contDiff_pendulumField c₀ c₁ c₂).of_le (WithTop.coe_le_coe.mpr le_top))
      (lipschitzWith_pendulumField c₀ c₁ c₂) Δ
  have hsub : Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * 1 + (N + 1) * 2))) r (2 + N * 1)
      (augmentedBehavior f univ N) :=
    isEmbeddedSubmanifold_augmentedBehavior_sampledFlow_of_lipschitz hr
      ((contDiff_pendulumField c₀ c₁ c₂).of_le (WithTop.coe_le_coe.mpr le_top))
      (lipschitzWith_pendulumField c₀ c₁ c₂) Δ N
  have hne : (augmentedBehavior f univ N).Nonempty :=
    ⟨rolloutMap f N 0,
      rolloutMap_mem_augmentedBehavior_iff.mpr (mem_rolloutDomain_iff.mpr fun _ ↦ mem_univ _)⟩
  refine ⟨hdom, hsub, hne, fun p 𝒜 E D hE hD hEA hDE ↦ ?_⟩
  exact latent_dim_le_of_continuous_reconstruction isOpen_univ hf_cd.continuous.continuousOn hne
    hE hD hEA hDE

end PendulumWitness

end Papers.arxiv_2609_19079
