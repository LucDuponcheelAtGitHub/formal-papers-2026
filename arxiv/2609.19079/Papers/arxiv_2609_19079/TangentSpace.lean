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

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Graph
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2609_19079.TrajectoryManifold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tangent Space, Linearized Behavior, and Normal Space of the Trajectory Manifold

This module formalizes Section 3.5 of Arda Bayer's
*Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I: Existence,
Smoothness, and Intrinsic Dimension* (`arXiv:2609.19079`):

1. **Linearized dynamics along a trajectory**: given `w ∈ ℝ^(N * m + (N + 1) * n)` and dynamics
   `f : ℝ^(n + m) → ℝ^n`, we define the step-wise Jacobians
   `A_k := D_x f(x_k, u_k)` (`Papers.arxiv_2609_19079.linStateMat`) and
   `B_k := D_u f(x_k, u_k)` (`Papers.arxiv_2609_19079.linInputMat`), and the linearized
   finite-horizon behavior `Papers.arxiv_2609_19079.linearizedBehavior` consisting of all
   trajectory perturbations `δw = col(δu, δx)` satisfying `δx_{k+1} = A_k δx_k + B_k δu_k` for
   all `k = 0, ..., N - 1`.
2. **Tangent space characterizations**: for open `𝒪 ⊆ ℝ^(n + m)`,
   `f` of class `C^1` on `𝒪`, and any feasible trajectory `w ∈ 𝔅_N^+` with free coordinates
   `q = freeCoordProj n m N w`:
   - `T_w 𝔅_N^+ = im DΦ_N(q)` (`Papers.arxiv_2609_19079.` +
     `submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap`);
   - `T_w 𝔅_N^+ = linearizedBehavior f N w` (`Papers.arxiv_2609_19079.` +
     `submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior`);
   - `T_w 𝔅_N^+ = ker DΓ_N(w)` (`Papers.arxiv_2609_19079.` +
     `submanifoldTangentSubspace_augmentedBehavior_eq_ker_fderiv_constraintMap`).
3. **Normal space (`N_w 𝔅_N^+ = im DΓ_N(w)^⊤`)**:
   with the Euclidean inner product on `ℝ^(N * m + (N + 1) * n)`, the orthogonal complement
   `(T_w 𝔅_N^+)ᗮ = (ker DΓ_N(w))ᗮ` equals
   `LinearMap.range (ContinuousLinearMap.adjoint (fderiv ℝ (constraintMap f N) w)).toLinearMap`
   and has dimension `N * n`.

## Main declarations

- `Papers.arxiv_2609_19079.linStateMat`, `Papers.arxiv_2609_19079.linInputMat`.
- `Papers.arxiv_2609_19079.linearizedBehavior`,
  `Papers.arxiv_2609_19079.mem_linearizedBehavior_iff`,
  `Papers.arxiv_2609_19079.linearizedBehavior_eq_ker_fderiv_constraintMap`,
  `Papers.arxiv_2609_19079.finrank_linearizedBehavior`,
  `Papers.arxiv_2609_19079.existsUnique_mem_linearizedBehavior`.
- `Papers.arxiv_2609_19079.` +
  `submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap`,
  `Papers.arxiv_2609_19079.submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior`,
  `Papers.arxiv_2609_19079.mem_submanifoldTangentSubspace_augmentedBehavior_iff`,
- `Papers.arxiv_2609_19079.` +
  `submanifoldTangentSubspace_augmentedBehavior_eq_ker_fderiv_constraintMap`.
- `Papers.arxiv_2609_19079.orthogonal_linearizedBehavior_eq_range_adjoint`,
- `Papers.arxiv_2609_19079.` +
  `orthogonal_submanifoldTangentSubspace_augmentedBehavior_eq_range_adjoint`,
  `Papers.arxiv_2609_19079.finrank_orthogonal_submanifoldTangentSubspace_augmentedBehavior`.

## Source correspondence

- `part1.tex` (`arXiv:2609.19079`):
  - Section 3.5 (Corollary 3.6, `part1.tex:521-539`, and normal-space discussion):
    `linStateMat`, `linInputMat`, `linearizedBehavior`,
    `submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap`,
    `submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior`,
    `submanifoldTangentSubspace_augmentedBehavior_eq_ker_fderiv_constraintMap`,
    `orthogonal_submanifoldTangentSubspace_augmentedBehavior_eq_range_adjoint`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2609_19079

section TangentAndNormal

variable {n m : ℕ}

/-- State Jacobian `A_k := D_x f(x_k, u_k) : ℝ^n →L[ℝ] ℝ^n` at step `k : Fin N` along a
trajectory `w ∈ ℝ^(N * m + (N + 1) * n)`. -/
noncomputable def linStateMat
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ f (trajectoryStepPair k w)).comp
    ((stateInputEquiv n m).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))))

/-- Defining formula for `Papers.arxiv_2609_19079.linStateMat`. -/
theorem linStateMat_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N) :
    linStateMat f w k =
      (fderiv ℝ f (trajectoryStepPair k w)).comp
        ((stateInputEquiv n m).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))) := by
  rfl

@[simp]
theorem linStateMat_apply
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N)
    (δx : EuclideanSpace ℝ (Fin n)) :
    linStateMat f w k δx =
      fderiv ℝ f (trajectoryStepPair k w) ((stateInputEquiv n m).symm (δx, 0)) := by rfl

/-- Input Jacobian `B_k := D_u f(x_k, u_k) : ℝ^m →L[ℝ] ℝ^n` at step `k : Fin N` along a
trajectory `w ∈ ℝ^(N * m + (N + 1) * n)`. -/
noncomputable def linInputMat
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ f (trajectoryStepPair k w)).comp
    ((stateInputEquiv n m).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))))

/-- Defining formula for `Papers.arxiv_2609_19079.linInputMat`. -/
theorem linInputMat_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N) :
    linInputMat f w k =
      (fderiv ℝ f (trajectoryStepPair k w)).comp
        ((stateInputEquiv n m).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))) := by
  rfl

@[simp]
theorem linInputMat_apply
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N)
    (δu : EuclideanSpace ℝ (Fin m)) :
    linInputMat f w k δu =
      fderiv ℝ f (trajectoryStepPair k w) ((stateInputEquiv n m).symm (0, δu)) := by rfl

/-- Splitting the derivative `Df(x_k, u_k)(δx, δu)` into `A_k δx + B_k δu`. -/
theorem fderiv_stateInputEquiv_symm
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N)
    (δx : EuclideanSpace ℝ (Fin n)) (δu : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ f (trajectoryStepPair k w) ((stateInputEquiv n m).symm (δx, δu)) =
      linStateMat f w k δx + linInputMat f w k δu := by
  have hsplit : (δx, δu) = (δx, (0 : EuclideanSpace ℝ (Fin m))) +
      ((0 : EuclideanSpace ℝ (Fin n)), δu) := by
    ext <;> simp
  rw [hsplit, map_add, map_add]
  rfl

/-- Linearized finite-horizon behavior along `w`: the subspace of perturbations
`δw = col(δu, δx) ∈ ℝ^(N * m + (N + 1) * n)` solving `δx_{k+1} = A_k δx_k + B_k δu_k` for
all `k : Fin N`. -/
noncomputable def linearizedBehavior
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) where
  carrier := {v | ∀ k : Fin N, trajectoryStateAt k.succ v =
    linStateMat f w k (trajectoryStateAt k.castSucc v) +
      linInputMat f w k (trajectoryInputAt k v)}
  add_mem' ha hb k := by
    simp only [mem_ofPred_eq, map_add] at ha hb ⊢
    rw [ha k, hb k]
    abel
  zero_mem' k := by simp only [map_zero, add_zero]
  smul_mem' c a ha k := by
    simp only [mem_ofPred_eq, map_smul] at ha ⊢
    rw [ha k, smul_add]

/-- Defining equality for `Papers.arxiv_2609_19079.linearizedBehavior`. -/
theorem linearizedBehavior_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    (linearizedBehavior f N w : Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))) =
      {v | ∀ k : Fin N, trajectoryStateAt k.succ v =
        linStateMat f w k (trajectoryStateAt k.castSucc v) +
          linInputMat f w k (trajectoryInputAt k v)} := by rfl

@[simp, grind =]
theorem mem_linearizedBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {w v : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} :
    v ∈ linearizedBehavior f N w ↔
      ∀ k : Fin N, trajectoryStateAt k.succ v =
        linStateMat f w k (trajectoryStateAt k.castSucc v) +
          linInputMat f w k (trajectoryInputAt k v) :=
  Iff.rfl

/-- At any `w ∈ constraintDomain 𝒪 N`, the linearized behavior equals `ker DΓ_N(w)`. -/
theorem linearizedBehavior_eq_ker_fderiv_constraintMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} (hw : w ∈ constraintDomain 𝒪 N) :
    linearizedBehavior f N w = LinearMap.ker (fderiv ℝ (constraintMap f N) w).toLinearMap := by
  ext v
  rw [mem_linearizedBehavior_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    apply (blockSeqEquiv N n).injective
    ext k j
    have hblk : blockAt N n k (fderiv ℝ (constraintMap f N) w v) = 0 := by
      rw [blockAt_fderiv_constraintMap h𝒪 hf hw, trajectoryStepPair_apply k v,
        fderiv_stateInputEquiv_symm, hv k, sub_self]
    rw [blockAt_apply] at hblk
    simp [hblk]
  · intro hker k
    have hblk := congrArg (blockAt N n k) hker
    rw [blockAt_fderiv_constraintMap h𝒪 hf hw, map_zero, trajectoryStepPair_apply k v,
      fderiv_stateInputEquiv_symm, sub_eq_zero] at hblk
    exact hblk

/-- The linearized behavior along any `w ∈ constraintDomain 𝒪 N` has dimension `n + N * m`. -/
theorem finrank_linearizedBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} (hw : w ∈ constraintDomain 𝒪 N) :
    Module.finrank ℝ (linearizedBehavior f N w) = n + N * m := by
  rw [linearizedBehavior_eq_ker_fderiv_constraintMap h𝒪 hf hw]
  have hsurj := surjective_fderiv_constraintMap h𝒪 hf hw
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (constraintMap f N) w).toLinearMap
  have hrange : Module.finrank ℝ (LinearMap.range (fderiv ℝ (constraintMap f N) w).toLinearMap) =
      N * n := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin]
  rw [hrange, finrank_euclideanSpace_fin] at hrank
  have hmul : (N + 1) * n = N * n + n := Nat.succ_mul N n
  omega

/-- Range characterization of the intrinsic tangent space (`T_w 𝔅_N^+ = im DΦ_N(q)`):
at any feasible trajectory `w ∈ 𝔅_N^+` with `q = freeCoordProj n m N w`, the intrinsic tangent
subspace equals `LinearMap.range (fderiv ℝ (rolloutMap f N) q).toLinearMap`. -/
theorem submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        (augmentedBehavior f 𝒪 N) w =
      LinearMap.range (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w)).toLinearMap := by
  obtain ⟨hq_dom, hΦq⟩ := rolloutMap_freeCoordProj_of_mem hw
  let q := freeCoordProj n m N w
  have hw_eq : (behaviorSplitEquiv n m N).symm (q, futureRollout f N q) = w := by
    simpa only [rolloutMap_def] using hΦq
  have htan := Manifold.submanifoldTangentSubspace_image_continuousLinearEquiv
    (behaviorSplitEquiv n m N).symm
    (Manifold.graphOn (futureRollout f N) (rolloutDomain f 𝒪 N))
    (q, futureRollout f N q)
  rw [← augmentedBehavior_eq_image_graphOn, hw_eq] at htan
  rw [htan, Manifold.submanifoldTangentSubspace_graphOn (isOpen_rolloutDomain h𝒪 hf.continuousOn N)
    le_rfl (contDiffOn_futureRollout h𝒪 hf N) hq_dom, ← LinearMap.range_comp]
  have hG_diff : DifferentiableAt ℝ (futureRollout f N) q :=
    ((contDiffOn_futureRollout h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds hq_dom)).differentiableAt one_ne_zero
  have hfd : HasFDerivAt (rolloutMap f N)
      ((behaviorSplitEquiv n m N).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + N * m)))).prod
          (fderiv ℝ (futureRollout f N) q))) q := by
    rw [rolloutMap_def]
    exact (behaviorSplitEquiv n m N).symm.toContinuousLinearMap.hasFDerivAt.comp q
      ((hasFDerivAt_id q).prodMk hG_diff.hasFDerivAt)
  rw [hfd.fderiv]
  rfl

/-- Under open domain `𝒪` and `C¹` dynamics `f`, at every feasible trajectory `w ∈ 𝔅_N^+`, the
intrinsic tangent subspace `T_w 𝔅_N^+` equals the linearized finite-horizon behavior
`linearizedBehavior f N w`. -/
theorem submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        (augmentedBehavior f 𝒪 N) w =
      linearizedBehavior f N w := by
  rw [submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap h𝒪 hf hw]
  obtain ⟨hq_dom, hΦq⟩ := rolloutMap_freeCoordProj_of_mem hw
  let q := freeCoordProj n m N w
  have hw_dom : w ∈ constraintDomain 𝒪 N :=
    mem_constraintDomain_iff.mpr fun k ↦ (mem_augmentedBehavior_iff.mp hw k).1
  have hzero : (constraintMap f N ∘ rolloutMap f N) =ᶠ[𝓝 q] 0 := by
    filter_upwards [(isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds hq_dom] with q' hq'
    have hmem : rolloutMap f N q' ∈ augmentedBehavior f 𝒪 N :=
      rolloutMap_mem_augmentedBehavior_iff.mpr hq'
    rw [augmentedBehavior_eq_constraintPreimage] at hmem
    exact hmem.2
  have hΓ_diff : DifferentiableAt ℝ (constraintMap f N) w :=
    ((contDiffOn_constraintMap hf N).contDiffAt
      ((isOpen_constraintDomain h𝒪 N).mem_nhds hw_dom)).differentiableAt one_ne_zero
  have hΦ_diff : DifferentiableAt ℝ (rolloutMap f N) q :=
    ((contDiffOn_rolloutMap h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds hq_dom)).differentiableAt one_ne_zero
  have hΓ_at : HasFDerivAt (constraintMap f N) (fderiv ℝ (constraintMap f N) w)
      (rolloutMap f N q) := by
    convert hΓ_diff.hasFDerivAt
  have hcomp_fd : HasFDerivAt (constraintMap f N ∘ rolloutMap f N)
      ((fderiv ℝ (constraintMap f N) w).comp (fderiv ℝ (rolloutMap f N) q)) q :=
    hΓ_at.comp q hΦ_diff.hasFDerivAt
  have hcomp_zero : ((fderiv ℝ (constraintMap f N) w).comp (fderiv ℝ (rolloutMap f N) q)) = 0 :=
    hcomp_fd.unique
      ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin (N * n))) q).congr_of_eventuallyEq hzero)
  have hle : LinearMap.range (fderiv ℝ (rolloutMap f N) q).toLinearMap ≤
      linearizedBehavior f N w := by
    rw [linearizedBehavior_eq_ker_fderiv_constraintMap h𝒪 hf hw_dom]
    rintro _ ⟨δq, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact DFunLike.congr_fun hcomp_zero δq
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearMap.finrank_range_of_inj (injective_fderiv_rolloutMap h𝒪 le_rfl hf N hq_dom),
    finrank_euclideanSpace_fin, finrank_linearizedBehavior h𝒪 hf hw_dom]

/-- Elementwise characterization of `T_w 𝔅_N^+` as solutions of the linearized dynamics
`δx_{k+1} = A_k δx_k + B_k δu_k`. -/
@[simp, grind =]
theorem mem_submanifoldTangentSubspace_augmentedBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) w) :
    v ∈ submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        (augmentedBehavior f 𝒪 N) w ↔
      ∀ k : Fin N, trajectoryStateAt k.succ v =
        linStateMat f w k (trajectoryStateAt k.castSucc v) +
          linInputMat f w k (trajectoryInputAt k v) := by
  rw [submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw]
  exact mem_linearizedBehavior_iff

/-- Every choice of free-coordinate perturbation `δq = col(δx₀, δu)` uniquely determines a
tangent vector `δw ∈ linearizedBehavior f N w` satisfying `freeCoordProj δw = δq`, namely
`δw = DΦ_N(freeCoordProj w) δq`. -/
theorem existsUnique_mem_linearizedBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N)
    (δq : EuclideanSpace ℝ (Fin (n + N * m))) :
    ∃! δw ∈ linearizedBehavior f N w, freeCoordProj n m N δw = δq := by
  obtain ⟨hq_dom, _⟩ := rolloutMap_freeCoordProj_of_mem hw
  have hΦ_diff : DifferentiableAt ℝ (rolloutMap f N) (freeCoordProj n m N w) :=
    ((contDiffOn_rolloutMap h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds hq_dom)).differentiableAt
      one_ne_zero
  have hcomp : HasFDerivAt (fun x ↦ freeCoordProj n m N (rolloutMap f N x))
      ((freeCoordProj n m N).comp (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w)))
      (freeCoordProj n m N w) :=
    (freeCoordProj n m N).hasFDerivAt.comp _ hΦ_diff.hasFDerivAt
  have hid : (fun x ↦ freeCoordProj n m N (rolloutMap f N x)) = id :=
    funext (freeCoordProj_rolloutMap f N)
  rw [hid] at hcomp
  have huniq := hcomp.unique (hasFDerivAt_id (freeCoordProj n m N w))
  have hrange_eq : LinearMap.range (fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w)).toLinearMap =
      linearizedBehavior f N w := by
    rw [← submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap h𝒪 hf hw,
      submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw]
  refine ⟨fderiv ℝ (rolloutMap f N) (freeCoordProj n m N w) δq, ⟨?_, ?_⟩, ?_⟩
  · rw [← hrange_eq]
    exact ⟨δq, rfl⟩
  · exact DFunLike.congr_fun huniq δq
  · rintro δw' ⟨hmem, hproj⟩
    rw [← hrange_eq] at hmem
    obtain ⟨δq', rfl⟩ := hmem
    have hq_eq : δq' = δq := (DFunLike.congr_fun huniq δq').symm.trans hproj
    rw [hq_eq]
    rfl

/-- Regular-level-set tangent space characterization: `T_w 𝔅_N^+ = ker DΓ_N(w)` at every
`w ∈ 𝔅_N^+`. -/
theorem submanifoldTangentSubspace_augmentedBehavior_eq_ker_fderiv_constraintMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        (augmentedBehavior f 𝒪 N) w =
      LinearMap.ker (fderiv ℝ (constraintMap f N) w).toLinearMap := by
  rw [submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw]
  exact linearizedBehavior_eq_ker_fderiv_constraintMap h𝒪 hf
    (mem_constraintDomain_iff.mpr fun k ↦ (mem_augmentedBehavior_iff.mp hw k).1)

/-- Orthogonal complement of the linearized behavior:
`(linearizedBehavior f N w)ᗮ = im DΓ_N(w)^⊤`. -/
theorem orthogonal_linearizedBehavior_eq_range_adjoint
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} (hw : w ∈ constraintDomain 𝒪 N) :
    (linearizedBehavior f N w)ᗮ =
      LinearMap.range
        (ContinuousLinearMap.adjoint (fderiv ℝ (constraintMap f N) w)).toLinearMap := by
  rw [linearizedBehavior_eq_ker_fderiv_constraintMap h𝒪 hf hw]
  have h := (fderiv ℝ (constraintMap f N) w).orthogonal_ker
  have hcl := ((LinearMap.range (ContinuousLinearMap.adjoint
    (fderiv ℝ (constraintMap f N) w)).toLinearMap).isClosed_of_finiteDimensional)
  rw [hcl.submodule_topologicalClosure_eq] at h
  exact h

private theorem map_fromTangentSpace_submanifoldTangentSubspace_eq
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    (submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        (augmentedBehavior f 𝒪 N) w).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).toLinearMap =
      linearizedBehavior f N w := by
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ linearizedBehavior f N w := by
      rwa [← submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw]
    exact hu'
  · intro hv
    refine ⟨v, ?_, rfl⟩
    rwa [submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw]

/-- **Normal space characterization**: identifying the tangent subspace inside the ambient
Euclidean inner-product space via `NormedSpace.fromTangentSpace`, the normal space
`N_w 𝔅_N^+ = (T_w 𝔅_N^+)ᗮ = (ker DΓ_N(w))ᗮ` equals
`LinearMap.range (ContinuousLinearMap.adjoint (fderiv ℝ (constraintMap f N) w)).toLinearMap`. -/
theorem orthogonal_submanifoldTangentSubspace_augmentedBehavior_eq_range_adjoint
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    ((submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        (augmentedBehavior f 𝒪 N) w).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).toLinearMap)ᗮ =
      LinearMap.range
        (ContinuousLinearMap.adjoint (fderiv ℝ (constraintMap f N) w)).toLinearMap := by
  rw [map_fromTangentSpace_submanifoldTangentSubspace_eq h𝒪 hf hw]
  exact orthogonal_linearizedBehavior_eq_range_adjoint h𝒪 hf
    (mem_constraintDomain_iff.mpr fun k ↦ (mem_augmentedBehavior_iff.mp hw k).1)

/-- Dimension of the normal space `N_w 𝔅_N^+ = (T_w 𝔅_N^+)ᗮ` is `N * n`. -/
theorem finrank_orthogonal_submanifoldTangentSubspace_augmentedBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    Module.finrank ℝ
        ↥((submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
          (augmentedBehavior f 𝒪 N) w).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).toLinearMap)ᗮ =
      N * n := by
  rw [map_fromTangentSpace_submanifoldTangentSubspace_eq h𝒪 hf hw]
  have hsum := (linearizedBehavior f N w).finrank_add_finrank_orthogonal
  rw [finrank_linearizedBehavior h𝒪 hf
    (mem_constraintDomain_iff.mpr fun k ↦ (mem_augmentedBehavior_iff.mp hw k).1),
    finrank_euclideanSpace_fin] at hsum
  have hmul : (N + 1) * n = N * n + n := Nat.succ_mul N n
  omega

end TangentAndNormal

end Papers.arxiv_2609_19079
