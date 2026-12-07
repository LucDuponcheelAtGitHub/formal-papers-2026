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

public import Papers.arxiv_2609_19079.TangentSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Predictive Control Coordinates, Latent Lower Bound, and LTI Behavior

This module formalizes Sections 4 and 5 of Arda Bayer's
*Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I: Existence,
Smoothness, and Intrinsic Dimension* (`arXiv:2609.19079`):

1. **Behavior conditioned on a fixed initial state (Section 4.1)**:
   for `xBar ∈ ℝ^n`, we define `Papers.arxiv_2609_19079.fixedStateBehavior f 𝒪 N xBar`
   (`𝔅_N^+(x̄)`) and the admissible future-input domain
   `Papers.arxiv_2609_19079.fixedStateInputDomain f 𝒪 N xBar` (`𝒰_N(x̄)`), proving openness of
   `𝒰_N(x̄)`, the `N * m`-dimensional `C^r` embedded submanifold structure of `𝔅_N^+(x̄)` and
   global `C^r` diffeomorphism `𝒰_N(x̄) ≃ₘ^r 𝔅_N^+(x̄)` (even without nonemptiness of `𝒰_N(x̄)`),
   and the tangent space characterization `{δw ∈ T_w 𝔅_N^+ | δx₀ = 0}`.
2. **Canonical exact encoder and decoder (Section 4.2)**:
   `freeCoordProj` (`E_⋆`) and `rolloutMap` (`D_⋆`) satisfy `E_⋆ ∘ D_⋆ = id` on `𝒟_N` and
   `D_⋆ ∘ E_⋆ = id` on `𝔅_N^+`, forming an exact `C^r` coordinate pair.
3. **Latent-dimension lower bound and nonemptiness adjustment (Section 4.3)**:
   the compiled statement of Corollary 4.4 (`part1.tex:694-711`) omits nonemptiness of
   `𝔅_N^+`; we construct an explicit counterexample (`𝒪` open and nonempty, `N = 2 > 0`,
   `p = 1 > 0`, `n = 2`, `m = 1`, `C^∞` dynamics, `E` and `D` globally `C^∞`, yet `𝔅_N^+ = ∅` and
   `p < n + N * m`), and prove sharp repaired theorems assuming
   `(augmentedBehavior f 𝒪 N).Nonempty`:
   - a general topological invariance-of-domain theorem valid for continuous `E, D` and arbitrary
     latent domain `𝒜 ⊆ ℝ^p`;
   - the differential chain-rule theorem on the manifold `𝔅_N^+` when `E, D` are `C^1` on `𝔅_N^+`
     and an arbitrary latent subset `𝒜 ⊆ ℝ^p` (without requiring `𝒜` to be open).
4. **Consistency with the LTI behavior used in DeePC (Section 5)**:
   for linear dynamics `x_{k+1} = A x_k + B u_k` (`Papers.arxiv_2609_19079.ltiTransition A B`),
   the rollout map is an injective continuous linear map
   `Papers.arxiv_2609_19079.ltiRolloutLinearMap A B N`, and `𝔅_N^+` is an
   `(n + N * m)`-dimensional linear subspace of `ℝ^(Nm + (N + 1)n)`.

## Main declarations

- `Papers.arxiv_2609_19079.fixedStateBehavior`,
  `Papers.arxiv_2609_19079.fixedStateInputDomain`,
  `Papers.arxiv_2609_19079.isOpen_fixedStateInputDomain`,
  `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_fixedStateBehavior`,
  `Papers.arxiv_2609_19079.exists_inducedManifold_fixedStateDiffeo`,
  `Papers.arxiv_2609_19079.mem_submanifoldTangentSubspace_fixedStateBehavior_iff`.
- `Papers.arxiv_2609_19079.canonicalEncoder_canonicalDecoder`,
  `Papers.arxiv_2609_19079.canonicalDecoder_canonicalEncoder`.
- `Papers.arxiv_2609_19079.exists_counterexample_latent_lower_bound_empty`,
  `Papers.arxiv_2609_19079.latent_dim_le_of_continuous_reconstruction`,
  `Papers.arxiv_2609_19079.latent_dim_le_of_contMDiff_reconstruction`,
  `Papers.arxiv_2609_19079.latent_dim_le_of_contDiffOn_reconstruction`.
- `Papers.arxiv_2609_19079.ltiTransition`, `Papers.arxiv_2609_19079.ltiRolloutStateLinear`,
  `Papers.arxiv_2609_19079.ltiRolloutLinearMap`,
  `Papers.arxiv_2609_19079.ltiRolloutLinearMap_injective`,
  `Papers.arxiv_2609_19079.augmentedBehavior_ltiTransition_eq_range`,
  `Papers.arxiv_2609_19079.finrank_range_ltiRolloutLinearMap`,
  `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior_lti`.

## Source correspondence

- `part1.tex` (`arXiv:2609.19079`):
  - Section 4.1: `fixedStateBehavior`, `fixedStateInputDomain`,
    `isEmbeddedSubmanifold_fixedStateBehavior`, `exists_inducedManifold_fixedStateDiffeo`,
    `mem_submanifoldTangentSubspace_fixedStateBehavior_iff`.
  - Section 4.2: `canonicalEncoder_canonicalDecoder`,
    `canonicalDecoder_canonicalEncoder`.
  - Section 4.3:
    `exists_counterexample_latent_lower_bound_empty`,
    `latent_dim_le_of_continuous_reconstruction`, `latent_dim_le_of_contMDiff_reconstruction`.
  - Section 5: `ltiTransition`, `ltiRolloutLinearMap`,
    `augmentedBehavior_ltiTransition_eq_range`, `finrank_range_ltiRolloutLinearMap`.

## Formalization Notes

- In `part1.tex` (`arXiv:2609.19079`), Corollary 4.4 (`part1.tex:694-729`) omits the
  hypothesis that `𝔅_N^+` is nonempty. Even with `𝒪` nonempty and open, `N > 0`, and `p > 0`,
  `𝔅_N^+` can be empty when `N ≥ 2` (witnessed by
  `Papers.arxiv_2609_19079.exists_counterexample_latent_lower_bound_empty`), making
  `D ∘ E = id_{𝔅_N^+}` vacuously true for `p = 1 < n + N * m`. Adding
  `(augmentedBehavior f 𝒪 N).Nonempty` restores the inequality `n + N * m ≤ p`.
-/

public section

open Filter Function Manifold Metric Module Set TopologicalSpace Topology WithLp
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_19079

/-! ### 1. Fixed-Initial-State Behavior -/

section FixedInitialState

variable {n m : ℕ}

/-- Fixed-initial-state trajectory behavior `𝔅_N^+(x̄) := {w ∈ 𝔅_N^+ | x₀ = x̄}`. -/
def fixedStateBehavior
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :=
  {w ∈ augmentedBehavior f 𝒪 N | trajectoryStateAt 0 w = xBar}

/-- Defining equality for `Papers.arxiv_2609_19079.fixedStateBehavior`. -/
theorem fixedStateBehavior_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    fixedStateBehavior f 𝒪 N xBar =
      {w ∈ augmentedBehavior f 𝒪 N | trajectoryStateAt 0 w = xBar} := by rfl

@[simp, grind =]
theorem mem_fixedStateBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} :
    w ∈ fixedStateBehavior f 𝒪 N xBar ↔
      w ∈ augmentedBehavior f 𝒪 N ∧ trajectoryStateAt 0 w = xBar :=
  Iff.rfl

/-- Admissible future-input domain `𝒰_N(x̄) := {u ∈ ℝ^(Nm) | col(x̄, u) ∈ 𝒟_N}`. -/
def fixedStateInputDomain
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin (N * m))) :=
  {u | (freeCoordEquiv n m N).symm (xBar, u) ∈ rolloutDomain f 𝒪 N}

/-- Defining equality for `Papers.arxiv_2609_19079.fixedStateInputDomain`. -/
theorem fixedStateInputDomain_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    fixedStateInputDomain f 𝒪 N xBar =
      {u | (freeCoordEquiv n m N).symm (xBar, u) ∈ rolloutDomain f 𝒪 N} := by rfl

@[simp, grind =]
theorem mem_fixedStateInputDomain_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin (N * m))} :
    u ∈ fixedStateInputDomain f 𝒪 N xBar ↔
      (freeCoordEquiv n m N).symm (xBar, u) ∈ rolloutDomain f 𝒪 N :=
  Iff.rfl

/-- Openness of the admissible future-input domain `𝒰_N(x̄)` when `𝒪` is open and `f` is
continuous on `𝒪`. -/
theorem isOpen_fixedStateInputDomain
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    (hf : ContinuousOn f 𝒪) (N : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsOpen (fixedStateInputDomain f 𝒪 N xBar) := by
  have heq : fixedStateInputDomain f 𝒪 N xBar =
      (fun u ↦ (freeCoordEquiv n m N).symm (xBar, u)) ⁻¹' rolloutDomain f 𝒪 N := rfl
  rw [heq]
  exact (isOpen_rolloutDomain h𝒪 hf N).preimage
    ((freeCoordEquiv n m N).symm.continuous.comp (continuous_const.prodMk continuous_id))

/-- State-sequence graph map `u ↦ col(x̄, x₁(x̄, u), ..., x_N(x̄, u))` from `ℝ^(Nm)` into
`ℝ^((N + 1)n)`. -/
noncomputable def fixedStateSliceMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin (N * m))) :
    EuclideanSpace ℝ (Fin ((N + 1) * n)) :=
  (stateSeqSplitEquiv n N).symm
    (xBar, futureRollout f N ((freeCoordEquiv n m N).symm (xBar, u)))

/-- Defining formula for `Papers.arxiv_2609_19079.fixedStateSliceMap`. -/
theorem fixedStateSliceMap_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    fixedStateSliceMap f N xBar = fun u ↦ (stateSeqSplitEquiv n N).symm
      (xBar, futureRollout f N ((freeCoordEquiv n m N).symm (xBar, u))) := by rfl

/-- `C^r` smoothness of `fixedStateSliceMap f N xBar` on `fixedStateInputDomain f 𝒪 N xBar`. -/
theorem contDiffOn_fixedStateSliceMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ r (fixedStateSliceMap f N xBar) (fixedStateInputDomain f 𝒪 N xBar) := by
  have hcoord : ContDiff ℝ r (fun u : EuclideanSpace ℝ (Fin (N * m)) ↦
      (freeCoordEquiv n m N).symm (xBar, u)) :=
    (freeCoordEquiv n m N).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  have hfut : ContDiffOn ℝ r (fun u ↦ futureRollout f N ((freeCoordEquiv n m N).symm (xBar, u)))
      (fixedStateInputDomain f 𝒪 N xBar) :=
    (contDiffOn_futureRollout h𝒪 hf N).comp hcoord.contDiffOn fun _ hu ↦ hu
  exact (stateSeqSplitEquiv n N).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk hfut)

/-- Graph identification for `fixedStateBehavior`: under `(trajectorySplitEquiv m n N).symm`,
`fixedStateBehavior f 𝒪 N xBar` is the image of
`Manifold.graphOn (fixedStateSliceMap f N xBar) (fixedStateInputDomain f 𝒪 N xBar)`. -/
theorem fixedStateBehavior_eq_image_graphOn
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) :
    fixedStateBehavior f 𝒪 N xBar =
      (trajectorySplitEquiv m n N).symm ''
        Manifold.graphOn (fixedStateSliceMap f N xBar) (fixedStateInputDomain f 𝒪 N xBar) := by
  ext w
  constructor
  · rintro ⟨hw, hx0⟩
    let u := trajectoryInputs w
    let q := freeCoordProj n m N w
    have hq_eq : q = (freeCoordEquiv n m N).symm (xBar, u) := by
      apply (freeCoordEquiv n m N).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      ext1
      · dsimp only [q]
        rw [← freeInitState_apply, freeCoordProj_apply]
        exact (freeInitState_behaviorSplitEquiv w).trans hx0
      · dsimp only [q, u]
        rw [← freeInputSeq_apply, freeCoordProj_apply]
        exact freeInputSeq_behaviorSplitEquiv w
    obtain ⟨hq_dom, hΦq⟩ := rolloutMap_freeCoordProj_of_mem hw
    have hu_dom : u ∈ fixedStateInputDomain f 𝒪 N xBar := by
      rwa [mem_fixedStateInputDomain_iff, ← hq_eq]
    have hx_eq : trajectoryStates w = fixedStateSliceMap f N xBar u := by
      rw [← hΦq, rolloutMap_def]
      dsimp only
      rw [behaviorSplitEquiv_symm_apply, trajectoryStates_symm_split, fixedStateSliceMap_def]
      dsimp only
      change (stateSeqSplitEquiv n N).symm (freeInitState q, futureRollout f N q) = _
      rw [hq_eq, freeInitState_symm]
    refine ⟨(u, trajectoryStates w), ?_, ?_⟩
    · rw [Manifold.mem_graphOn]
      exact ⟨hu_dom, hx_eq⟩
    · dsimp only [u]
      rw [trajectoryInputs_apply, trajectoryStates_apply]
      exact (trajectorySplitEquiv m n N).symm_apply_apply w
  · rintro ⟨⟨u, x⟩, hmem, rfl⟩
    rw [Manifold.mem_graphOn] at hmem
    obtain ⟨hu_dom, hx⟩ := hmem
    dsimp only at hx
    subst x
    let q := (freeCoordEquiv n m N).symm (xBar, u)
    have hroll : (trajectorySplitEquiv m n N).symm (u, fixedStateSliceMap f N xBar u) =
        rolloutMap f N q := by
      rw [rolloutMap_def]
      dsimp only [q]
      rw [behaviorSplitEquiv_symm_apply]
      simp [fixedStateSliceMap_def]
    rw [hroll]
    exact ⟨rolloutMap_mem_augmentedBehavior_iff.mpr hu_dom, by simp [q]⟩

/-- **Fixed-initial-state trajectory manifold**: under open domain `𝒪` and `C^r` dynamics `f`,
`fixedStateBehavior f 𝒪 N xBar` is a `C^r` embedded submanifold of `ℝ^(Nm + (N + 1)n)` of
dimension `N * m`. -/
theorem isEmbeddedSubmanifold_fixedStateBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (N * m)
      (fixedStateBehavior f 𝒪 N xBar) := by
  have hgraph := Manifold.isEmbeddedSubmanifold_graphOn
    (isOpen_fixedStateInputDomain h𝒪 hf.continuousOn N xBar)
    (contDiffOn_fixedStateSliceMap h𝒪 hf N xBar)
  rw [finrank_euclideanSpace_fin] at hgraph
  rw [fixedStateBehavior_eq_image_graphOn]
  exact hgraph.image_continuousLinearEquiv (trajectorySplitEquiv m n N).symm

/-- Global `C^r` diffeomorphism `𝒰_N(x̄) ≃ₘ^r 𝔅_N^+(x̄)` parameterizing the fixed-initial-state
trajectory manifold by the future input sequence `u ∈ 𝒰_N(x̄)`. -/
theorem exists_inducedManifold_fixedStateDiffeo
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) :
    let hOpen := isOpen_fixedStateInputDomain h𝒪 hf.continuousOn N xBar
    ∃ C : ChartedSpace (Fin (N * m) → ℝ) (fixedStateBehavior f 𝒪 N xBar),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (N * m) → ℝ) r (fixedStateBehavior f 𝒪 N xBar) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (N * m) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
        (Subtype.val : fixedStateBehavior f 𝒪 N xBar → _) ∧
      ∃ Φ : Opens.mk (fixedStateInputDomain f 𝒪 N xBar) hOpen ≃ₘ^r⟮
          𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m))), 𝓘(ℝ, Fin (N * m) → ℝ)⟯
          (fixedStateBehavior f 𝒪 N xBar),
        (∀ u : Opens.mk (fixedStateInputDomain f 𝒪 N xBar) hOpen,
          (Φ u).1 = rolloutMap f N ((freeCoordEquiv n m N).symm (xBar, u.1))) ∧
        (∀ w : fixedStateBehavior f 𝒪 N xBar, (Φ.symm w).1 = trajectoryInputs w.1) := by
  classical
  intro hOpen
  let D := Opens.mk (fixedStateInputDomain f 𝒪 N xBar) hOpen
  obtain ⟨C, hman, hEmb⟩ :=
    (isEmbeddedSubmanifold_fixedStateBehavior h𝒪 hf N xBar).exists_inducedManifold_smoothEmbedding
  refine ⟨C, hman, hEmb, ?_⟩
  by_cases hne : Nonempty D
  · obtain ⟨u₀⟩ := hne
    let Φ_fun : D → EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
      fun u ↦ rolloutMap f N ((freeCoordEquiv n m N).symm (xBar, u.1))
    have hcoord_cd : ContDiff ℝ r (fun u : EuclideanSpace ℝ (Fin (N * m)) ↦
        (freeCoordEquiv n m N).symm (xBar, u)) :=
      (freeCoordEquiv n m N).symm.toContinuousLinearMap.contDiff.comp
        (contDiff_const.prodMk contDiff_id)
    have hΦ_cont : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r Φ_fun := by
      have hcd : ContDiffOn ℝ r (fun u ↦ rolloutMap f N ((freeCoordEquiv n m N).symm (xBar, u)))
          (fixedStateInputDomain f 𝒪 N xBar) :=
        (contDiffOn_rolloutMap h𝒪 hf N).comp hcoord_cd.contDiffOn fun _ hu ↦ hu
      exact hcd.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun u ↦ u.2
    have hΦ_range : Set.range Φ_fun = fixedStateBehavior f 𝒪 N xBar := by
      ext w
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨rolloutMap_mem_augmentedBehavior_iff.mpr u.2, by
          rw [trajectoryStateAt_zero_rolloutMap, freeInitState_symm]⟩
      · rintro ⟨hw, hx0⟩
        obtain ⟨hq_dom, hΦq⟩ := rolloutMap_freeCoordProj_of_mem hw
        have hq_eq : freeCoordProj n m N w =
            (freeCoordEquiv n m N).symm (xBar, trajectoryInputs w) := by
          apply (freeCoordEquiv n m N).injective
          rw [ContinuousLinearEquiv.apply_symm_apply, freeCoordProj_apply]
          ext1
          · rw [← freeInitState_apply]
            exact (freeInitState_behaviorSplitEquiv w).trans hx0
          · rw [← freeInputSeq_apply]
            exact freeInputSeq_behaviorSplitEquiv w
        have hu_mem : trajectoryInputs w ∈ fixedStateInputDomain f 𝒪 N xBar := by
          rwa [mem_fixedStateInputDomain_iff, ← hq_eq]
        refine ⟨⟨trajectoryInputs w, hu_mem⟩, ?_⟩
        dsimp only [Φ_fun]
        rw [← hq_eq, hΦq]
    let W : Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :=
      trajectoryInputs ⁻¹' fixedStateInputDomain f 𝒪 N xBar
    have hZW : fixedStateBehavior f 𝒪 N xBar ⊆ W := by
      rintro w ⟨hw, hx0⟩
      obtain ⟨hq_dom, _⟩ := rolloutMap_freeCoordProj_of_mem hw
      have hq_eq : freeCoordProj n m N w =
          (freeCoordEquiv n m N).symm (xBar, trajectoryInputs w) := by
        apply (freeCoordEquiv n m N).injective
        rw [ContinuousLinearEquiv.apply_symm_apply, freeCoordProj_apply]
        ext1
        · rw [← freeInitState_apply]
          exact (freeInitState_behaviorSplitEquiv w).trans hx0
        · rw [← freeInputSeq_apply]
          exact freeInputSeq_behaviorSplitEquiv w
      change trajectoryInputs w ∈ fixedStateInputDomain f 𝒪 N xBar
      rwa [mem_fixedStateInputDomain_iff, ← hq_eq]
    let Ψ : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) → D := fun w ↦
      if h : trajectoryInputs w ∈ fixedStateInputDomain f 𝒪 N xBar then ⟨trajectoryInputs w, h⟩
      else u₀
    have hΨ_cont : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m))) r Ψ W := by
      rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff D Ψ W]
      have hcongr : EqOn (Subtype.val ∘ Ψ) trajectoryInputs W := fun w hw ↦ by
        dsimp only [Function.comp_apply, Ψ]
        have hw' : trajectoryInputs w ∈ fixedStateInputDomain f 𝒪 N xBar := hw
        rw [dite_eq_left hw']
      exact (trajectoryInputs (m := m) (n := n) (N := N)).contDiff.contMDiff.contMDiffOn.congr
        hcongr
    let Φ := Manifold.diffeomorphOfIsSmoothEmbeddingLeftInverse hEmb Φ_fun hΦ_cont hΦ_range
      Ψ hZW hΨ_cont fun u ↦ by
        apply Subtype.ext
        dsimp only [Ψ, Φ_fun]
        have hleft : trajectoryInputs (rolloutMap f N ((freeCoordEquiv n m N).symm (xBar, u.1))) =
            u.1 := by
          simp
        have hmem : trajectoryInputs (rolloutMap f N ((freeCoordEquiv n m N).symm (xBar, u.1))) ∈
            fixedStateInputDomain f 𝒪 N xBar := by
          rw [hleft]
          exact u.2
        rw [dite_eq_left hmem]
        exact hleft
    refine ⟨Φ, fun u ↦ rfl, fun w ↦ ?_⟩
    change (Ψ w.1).1 = trajectoryInputs w.1
    dsimp only [Ψ]
    have hw' : trajectoryInputs w.1 ∈ fixedStateInputDomain f 𝒪 N xBar := hZW w.2
    rw [dite_eq_left hw']
  · have : IsEmpty D := not_nonempty_iff.1 hne
    have : IsEmpty (fixedStateBehavior f 𝒪 N xBar) := by
      refine ⟨fun ⟨w, hw, hx0⟩ ↦ hne ?_⟩
      obtain ⟨hq_dom, _⟩ := rolloutMap_freeCoordProj_of_mem hw
      have hq_eq : freeCoordProj n m N w =
          (freeCoordEquiv n m N).symm (xBar, trajectoryInputs w) := by
        apply (freeCoordEquiv n m N).injective
        rw [ContinuousLinearEquiv.apply_symm_apply, freeCoordProj_apply]
        ext1
        · rw [← freeInitState_apply]
          exact (freeInitState_behaviorSplitEquiv w).trans hx0
        · rw [← freeInputSeq_apply]
          exact freeInputSeq_behaviorSplitEquiv w
      have hu_mem : trajectoryInputs w ∈ fixedStateInputDomain f 𝒪 N xBar := by
        rwa [mem_fixedStateInputDomain_iff, ← hq_eq]
      exact ⟨⟨trajectoryInputs w, hu_mem⟩⟩
    exact
      ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
         contMDiff_toFun := isEmptyElim
         contMDiff_invFun := isEmptyElim }, isEmptyElim, isEmptyElim⟩

/-- Tangent space of the fixed-initial-state behavior `𝔅_N^+(x̄)` at `w ∈ 𝔅_N^+(x̄)` consists
precisely of linearized trajectories satisfying `δx₀ = 0`. -/
@[simp, grind =]
theorem mem_submanifoldTangentSubspace_fixedStateBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {xBar : EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} (hw : w ∈ fixedStateBehavior f 𝒪 N xBar)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) w) :
    v ∈ submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        (fixedStateBehavior f 𝒪 N xBar) w ↔
      v ∈ linearizedBehavior f N w ∧ trajectoryStateAt 0 v = 0 := by
  let u := trajectoryInputs w
  have hmem_graph_w : (trajectorySplitEquiv m n N) w ∈
      Manifold.graphOn (fixedStateSliceMap f N xBar) (fixedStateInputDomain f 𝒪 N xBar) := by
    have h := hw
    rw [fixedStateBehavior_eq_image_graphOn] at h
    obtain ⟨p, hp, hpw⟩ := h
    rwa [← hpw, ContinuousLinearEquiv.apply_symm_apply]
  have hu_eq : fixedStateSliceMap f N xBar u = trajectoryStates w := by
    dsimp only [u]
    rw [trajectoryInputs_apply, trajectoryStates_apply]
    exact (Manifold.mem_graphOn.1 hmem_graph_w).2.symm
  have hu_dom : u ∈ fixedStateInputDomain f 𝒪 N xBar := by
    dsimp only [u]
    rw [trajectoryInputs_apply]
    exact (Manifold.mem_graphOn.1 hmem_graph_w).1
  have hw_eq : (trajectorySplitEquiv m n N).symm (u, fixedStateSliceMap f N xBar u) = w := by
    rw [hu_eq]
    dsimp only [u]
    rw [trajectoryInputs_apply, trajectoryStates_apply]
    exact (trajectorySplitEquiv m n N).symm_apply_apply w
  have htan := Manifold.submanifoldTangentSubspace_image_continuousLinearEquiv
    (trajectorySplitEquiv m n N).symm
    (Manifold.graphOn (fixedStateSliceMap f N xBar) (fixedStateInputDomain f 𝒪 N xBar))
    (u, fixedStateSliceMap f N xBar u)
  rw [← fixedStateBehavior_eq_image_graphOn, hw_eq] at htan
  let v' : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) := v
  have hmem_graph :
      v ∈ submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
          (fixedStateBehavior f 𝒪 N xBar) w ↔
        trajectoryStates v' = fderiv ℝ (fixedStateSliceMap f N xBar) u (trajectoryInputs v') := by
    have hv_iff :
        v ∈ submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
            (fixedStateBehavior f 𝒪 N xBar) w ↔
          (trajectorySplitEquiv m n N v') ∈
            submanifoldTangentSubspace
              𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m)) × EuclideanSpace ℝ (Fin ((N + 1) * n)))
              (Manifold.graphOn (fixedStateSliceMap f N xBar) (fixedStateInputDomain f 𝒪 N xBar))
              (u, fixedStateSliceMap f N xBar u) := by
      rw [htan]
      constructor
      · rintro ⟨p, hp, hpv⟩
        have hpv' : (trajectorySplitEquiv m n N).symm p = v' := hpv
        rwa [← hpv', ContinuousLinearEquiv.apply_symm_apply]
      · intro hp
        exact ⟨trajectorySplitEquiv m n N v', hp,
          (trajectorySplitEquiv m n N).symm_apply_apply v'⟩
    rw [hv_iff, Manifold.mem_submanifoldTangentSubspace_graphOn_iff
      (isOpen_fixedStateInputDomain h𝒪 hf.continuousOn N xBar)
      (contDiffOn_fixedStateSliceMap h𝒪 hf N xBar) hu_dom]
    rw [trajectoryInputs_apply v', trajectoryStates_apply v']
  let q := freeCoordProj n m N w
  have hq_eq : q = (freeCoordEquiv n m N).symm (xBar, u) := by
    apply (freeCoordEquiv n m N).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [q, u]
    rw [freeCoordProj_apply]
    ext1
    · rw [← freeInitState_apply]
      exact (freeInitState_behaviorSplitEquiv w).trans hw.2
    · rw [← freeInputSeq_apply]
      exact freeInputSeq_behaviorSplitEquiv w
  have hG_diff : DifferentiableAt ℝ (futureRollout f N) q :=
    ((contDiffOn_futureRollout h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds
        (rolloutMap_freeCoordProj_of_mem hw.1).1)).differentiableAt one_ne_zero
  let ι : EuclideanSpace ℝ (Fin (N * m)) →L[ℝ] EuclideanSpace ℝ (Fin (n + N * m)) :=
    (freeCoordEquiv n m N).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (N * m))))
  have hcoord_fd : HasFDerivAt (fun u' ↦ (freeCoordEquiv n m N).symm (xBar, u')) ι u := by
    have hpair : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin (N * m)) ↦ (xBar, u'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (N * m)))) u :=
      (hasFDerivAt_const xBar u).prodMk (hasFDerivAt_id u)
    exact (freeCoordEquiv n m N).symm.toContinuousLinearMap.hasFDerivAt.comp u hpair
  have hslice_fderiv (δu : EuclideanSpace ℝ (Fin (N * m))) :
      fderiv ℝ (fixedStateSliceMap f N xBar) u δu =
        (stateSeqSplitEquiv n N).symm (0, fderiv ℝ (futureRollout f N) q (ι δu)) := by
    have hG_at : HasFDerivAt (futureRollout f N) (fderiv ℝ (futureRollout f N) q)
        ((freeCoordEquiv n m N).symm (xBar, u)) := by
      convert hG_diff.hasFDerivAt
      exact hq_eq.symm
    have hfut : HasFDerivAt (fun u' ↦ futureRollout f N ((freeCoordEquiv n m N).symm (xBar, u')))
        ((fderiv ℝ (futureRollout f N) q).comp ι) u :=
      HasFDerivAt.comp (g := futureRollout f N) u hG_at hcoord_fd
    have hfd : HasFDerivAt (fixedStateSliceMap f N xBar)
        ((stateSeqSplitEquiv n N).symm.toContinuousLinearMap.comp
          ((0 : EuclideanSpace ℝ (Fin (N * m)) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
            ((fderiv ℝ (futureRollout f N) q).comp ι))) u :=
      (stateSeqSplitEquiv n N).symm.toContinuousLinearMap.hasFDerivAt.comp u
        ((hasFDerivAt_const xBar u).prodMk hfut)
    rw [hfd.fderiv]
    rfl
  rw [hmem_graph, hslice_fderiv]
  have hΦ_fd : HasFDerivAt (rolloutMap f N)
      ((behaviorSplitEquiv n m N).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + N * m)))).prod
          (fderiv ℝ (futureRollout f N) q))) q := by
    rw [rolloutMap_def]
    exact (behaviorSplitEquiv n m N).symm.toContinuousLinearMap.hasFDerivAt.comp q
      ((hasFDerivAt_id q).prodMk hG_diff.hasFDerivAt)
  have hι_init : freeInitState (ι (trajectoryInputs v')) = 0 := by
    simp only [ι, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, freeInitState_symm]
  have hι_in : freeInputSeq (ι (trajectoryInputs v')) = trajectoryInputs v' := by
    simp only [ι, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, freeInputSeq_symm]
  have hΦ_eval :
      fderiv ℝ (rolloutMap f N) q (ι (trajectoryInputs v')) =
        (trajectorySplitEquiv m n N).symm
          (trajectoryInputs v',
            (stateSeqSplitEquiv n N).symm (0, fderiv ℝ (futureRollout f N) q
              (ι (trajectoryInputs v')))) := by
    rw [hΦ_fd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, behaviorSplitEquiv_symm_apply,
      hι_in, hι_init]
  constructor
  · intro hv
    have hv_eq : v' =
        (trajectorySplitEquiv m n N).symm
          (trajectoryInputs v',
            (stateSeqSplitEquiv n N).symm (0, fderiv ℝ (futureRollout f N) q
              (ι (trajectoryInputs v')))) := by
      apply (trajectorySplitEquiv m n N).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      ext1
      · exact (trajectoryInputs_apply v').symm
      · exact (trajectoryStates_apply v').symm.trans hv
    have hv_roll : v' = fderiv ℝ (rolloutMap f N) q (ι (trajectoryInputs v')) :=
      hv_eq.trans hΦ_eval.symm
    refine ⟨?_, ?_⟩
    · rw [← submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw.1,
        submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap h𝒪 hf hw.1]
      exact ⟨ι (trajectoryInputs v'), hv_roll.symm⟩
    · change trajectoryStateAt 0 v' = 0
      rw [trajectoryStateAt_apply, hv, stateSeqSplitEquiv_symm_blockAt_zero]
  · rintro ⟨hvlin, hv0⟩
    have hvlin' : v' ∈ linearizedBehavior f N w := hvlin
    have hq_proj : freeCoordProj n m N v' = ι (trajectoryInputs v') := by
      apply (freeCoordEquiv n m N).injective
      rw [freeCoordProj_apply]
      ext1
      · rw [← freeInitState_apply, ← freeInitState_apply]
        exact (freeInitState_behaviorSplitEquiv v').trans (hv0.trans hι_init.symm)
      · rw [← freeInputSeq_apply, ← freeInputSeq_apply]
        exact (freeInputSeq_behaviorSplitEquiv v').trans hι_in.symm
    have hv_roll := existsUnique_mem_linearizedBehavior h𝒪 hf hw.1 (ι (trajectoryInputs v'))
    have hdiff_v : (fderiv ℝ (rolloutMap f N) q) (ι (trajectoryInputs v')) ∈
        linearizedBehavior f N w ∧
        freeCoordProj n m N ((fderiv ℝ (rolloutMap f N) q) (ι (trajectoryInputs v'))) =
          ι (trajectoryInputs v') := by
      refine ⟨?_, ?_⟩
      · rw [← submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior h𝒪 hf hw.1,
          submanifoldTangentSubspace_augmentedBehavior_eq_range_fderiv_rolloutMap h𝒪 hf hw.1]
        exact ⟨ι (trajectoryInputs v'), rfl⟩
      · rw [hΦ_fd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, freeCoordProj_apply,
          ContinuousLinearEquiv.apply_symm_apply]
    have hv_is : v' = fderiv ℝ (rolloutMap f N) q (ι (trajectoryInputs v')) :=
      hv_roll.unique ⟨hvlin', hq_proj⟩ hdiff_v
    conv_lhs => rw [show trajectoryStates v = trajectoryStates v' from rfl, hv_is, hΦ_eval,
      trajectoryStates_symm_split]

end FixedInitialState

/-! ### 2. Canonical Exact Encoder and Decoder -/

section CanonicalCoordinates

variable {n m : ℕ}

/-- Left inverse identity `E_⋆ ∘ D_⋆ = id_{𝒟_N}` for the canonical encoder `freeCoordProj` and
decoder `rolloutMap`. -/
theorem canonicalEncoder_canonicalDecoder
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    {q : EuclideanSpace ℝ (Fin (n + N * m))} :
    freeCoordProj n m N (rolloutMap f N q) = q :=
  freeCoordProj_rolloutMap f N q

/-- Right inverse identity `D_⋆ ∘ E_⋆ = id_{𝔅_N^+}` on `augmentedBehavior f 𝒪 N`. -/
theorem canonicalDecoder_canonicalEncoder
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    rolloutMap f N (freeCoordProj n m N w) = w :=
  (rolloutMap_freeCoordProj_of_mem hw).2

end CanonicalCoordinates

/-! ### 3. Lower Bound on Exact Latent Dimension and Nonemptiness Adjustment -/

section LatentDimensionLowerBound

/-- Counterexample witnessing that the lower bound `n + N * m ≤ p` fails without assuming that
`augmentedBehavior f 𝒪 N` is nonempty, even when `𝒪` is open and nonempty, `N > 0`, `p > 0`,
`f` is `C^∞`, `𝒜 = Set.univ` is open, and `E, D` are globally `C^∞`. Here `n = 2`, `m = 1`,
`N = 2`, `p = 1`. -/
theorem exists_counterexample_latent_lower_bound_empty :
    ∃ (n m N p : ℕ)
      (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
      (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m))))
      (𝒜 : Set (EuclideanSpace ℝ (Fin p)))
      (E : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) → EuclideanSpace ℝ (Fin p))
      (D : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))),
      0 < N ∧ 0 < p ∧ IsOpen 𝒪 ∧ 𝒪.Nonempty ∧ ContDiffOn ℝ ∞ f 𝒪 ∧
      IsOpen 𝒜 ∧ ContDiff ℝ ∞ E ∧ ContDiffOn ℝ ∞ D 𝒜 ∧
      E '' augmentedBehavior f 𝒪 N ⊆ 𝒜 ∧
      (∀ w ∈ augmentedBehavior f 𝒪 N, D (E w) = w) ∧ ¬ (n + N * m ≤ p) := by
  let 𝒪 : Set (EuclideanSpace ℝ (Fin (2 + 1))) := Metric.ball 0 1
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let f : EuclideanSpace ℝ (Fin (2 + 1)) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ c
  let 𝒜 : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let E : EuclideanSpace ℝ (Fin (2 * 1 + (2 + 1) * 2)) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (2 * 1 + (2 + 1) * 2)) := fun _ ↦ 0
  have hB_empty : augmentedBehavior f 𝒪 2 = ∅ := by
    ext w
    simp only [mem_empty_iff_false, iff_false]
    intro hw
    have hstep0 := (mem_augmentedBehavior_iff.mp hw ⟨0, by norm_num⟩).2
    have hstep1 := (mem_augmentedBehavior_iff.mp hw ⟨1, by norm_num⟩).1
    have hx1_eq : trajectoryStateAt ⟨1, by norm_num⟩ w = c := hstep0
    have hball : dist (trajectoryStepPair ⟨1, by norm_num⟩ w) 0 < 1 :=
      Metric.mem_ball.mp hstep1
    rw [dist_zero_right] at hball
    have hcoord0 : trajectoryStepPair ⟨1, by norm_num⟩ w (Fin.castAdd 1 (0 : Fin 2)) = 2 := by
      rw [trajectoryStepPair_apply, stateInputEquiv_symm_fst_castAdd]
      change trajectoryStateAt ⟨1, by norm_num⟩ w 0 = 2
      rw [hx1_eq]
      rfl
    have hle : |trajectoryStepPair ⟨1, by norm_num⟩ w (Fin.castAdd 1 0)| ≤
        ‖trajectoryStepPair ⟨1, by norm_num⟩ w‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (trajectoryStepPair ⟨1, by norm_num⟩ w) (Fin.castAdd 1 0)
    rw [hcoord0, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
    linarith
  refine ⟨2, 1, 2, 1, f, 𝒪, 𝒜, E, D, Nat.two_pos, Nat.one_pos, Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self one_pos⟩, contDiffOn_const, isOpen_univ, contDiff_const,
    contDiffOn_const, ?_, ?_, by decide⟩
  · rw [hB_empty, image_empty]
    exact empty_subset _
  · intro w hw
    rw [hB_empty] at hw
    exact hw.elim

/-- **Repaired latent-dimension lower bound (topological / arbitrary latent domain version)**:
if `𝒪` is open, `f` is continuous on `𝒪`, `augmentedBehavior f 𝒪 N` is nonempty, and there exist
continuous maps `E` on `augmentedBehavior f 𝒪 N` and `D` on an arbitrary subset `𝒜 ⊆ ℝ^p` with
`E '' 𝔅_N^+ ⊆ 𝒜` and `D (E w) = w` for all `w ∈ 𝔅_N^+`, then `n + N * m ≤ p`. -/
theorem latent_dim_le_of_continuous_reconstruction
    {n m N p : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContinuousOn f 𝒪)
    (hne : (augmentedBehavior f 𝒪 N).Nonempty)
    {𝒜 : Set (EuclideanSpace ℝ (Fin p))}
    {E : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) → EuclideanSpace ℝ (Fin p)}
    {D : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hE : ContinuousOn E (augmentedBehavior f 𝒪 N)) (hD : ContinuousOn D 𝒜)
    (hEA : E '' augmentedBehavior f 𝒪 N ⊆ 𝒜)
    (hDE : ∀ w ∈ augmentedBehavior f 𝒪 N, D (E w) = w) :
    n + N * m ≤ p := by
  obtain ⟨w₀, hw₀⟩ := hne
  have hOpen : IsOpen (rolloutDomain f 𝒪 N) := isOpen_rolloutDomain h𝒪 hf N
  have : Nonempty (rolloutDomain f 𝒪 N) := ⟨⟨freeCoordProj n m N w₀,
    (rolloutMap_freeCoordProj_of_mem hw₀).1⟩⟩
  let Φ : rolloutDomain f 𝒪 N → EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
    fun q ↦ rolloutMap f N q.1
  have hΦ_cont : Continuous Φ := by
    have hf0 : ContDiffOn ℝ 0 f 𝒪 := contDiffOn_zero.mpr hf
    exact (contDiffOn_rolloutMap h𝒪 hf0 N).continuousOn.comp_continuous continuous_subtype_val
      fun q ↦ q.2
  have hΦ_mem (q : rolloutDomain f 𝒪 N) : Φ q ∈ augmentedBehavior f 𝒪 N :=
    rolloutMap_mem_augmentedBehavior_iff.mpr q.2
  let gA : rolloutDomain f 𝒪 N → 𝒜 := fun q ↦
    ⟨E (Φ q), hEA ⟨Φ q, hΦ_mem q, rfl⟩⟩
  have hgA_cont : Continuous gA :=
    (hE.comp_continuous hΦ_cont hΦ_mem).subtype_mk _
  let hA : 𝒜 → EuclideanSpace ℝ (Fin (n + N * m)) := fun z ↦ freeCoordProj n m N (D z.1)
  have hhA_cont : Continuous hA :=
    (freeCoordProj n m N).continuous.comp (continuousOn_iff_continuous_domRestrict.mp hD)
  have hcomp : hA ∘ gA = Subtype.val := by
    funext q
    change freeCoordProj n m N (D (E (rolloutMap f N q.1))) = q.1
    rw [hDE _ (hΦ_mem q), freeCoordProj_rolloutMap]
  have hgA_emb : Topology.IsEmbedding gA :=
    Topology.IsEmbedding.of_comp hgA_cont hhA_cont (hcomp ▸ Topology.IsEmbedding.subtypeVal)
  have hg_emb : Topology.IsEmbedding (fun q : rolloutDomain f 𝒪 N ↦ E (Φ q)) :=
    Topology.IsEmbedding.subtypeVal.comp hgA_emb
  have hle := hOpen.isOpenEmbedding_subtypeVal.finrank_le_of_isEmbedding hg_emb
  simpa only [finrank_euclideanSpace_fin] using hle

/-- **Repaired latent-dimension lower bound (smooth manifold chain-rule version)**:
for a nonempty finite-horizon behavior `𝔅_N^+` endowed with an `r`-smooth (`1 ≤ r`) embedding
manifold structure modeled on `Fin (n + N * m) → ℝ`, any `C^1` map `E : 𝔅_N^+ → ℝ^p` admitting
a `C^1` left inverse `D : 𝒜 → ℝ^(Nm + (N + 1)n)` on an arbitrary subset `𝒜 ⊇ Set.range E`
satisfies `n + N * m ≤ p` by differentiating `D ∘ E = Subtype.val`. -/
theorem latent_dim_le_of_contMDiff_reconstruction
    {n m N p : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (C : ChartedSpace (Fin (n + N * m) → ℝ) (augmentedBehavior f 𝒪 N))
    (hEmb : let _ := C
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n + N * m) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) 1
        (Subtype.val : augmentedBehavior f 𝒪 N → _))
    (hne : (augmentedBehavior f 𝒪 N).Nonempty)
    {𝒜 : Set (EuclideanSpace ℝ (Fin p))}
    {E : augmentedBehavior f 𝒪 N → EuclideanSpace ℝ (Fin p)}
    {D : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hE : let _ := C
      ContMDiff 𝓘(ℝ, Fin (n + N * m) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 E)
    (hD : ContDiffOn ℝ 1 D 𝒜)
    (hEA : Set.range E ⊆ 𝒜)
    (hDE : ∀ w : augmentedBehavior f 𝒪 N, D (E w) = w.1) :
    n + N * m ≤ p := by
  let _ := C
  obtain ⟨w₀, hw₀⟩ := hne
  let w : augmentedBehavior f 𝒪 N := ⟨w₀, hw₀⟩
  let I := 𝓘(ℝ, Fin (n + N * m) → ℝ)
  let Jp := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))
  let Ja := 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
  let y₀ : Fin (n + N * m) → ℝ := extChartAt I w w
  have hE_mdiff : MDifferentiableAt I Jp E w := (hE w).mdifferentiableAt one_ne_zero
  have hval_mdiff : MDifferentiableAt I Ja (Subtype.val : augmentedBehavior f 𝒪 N → _) w :=
    (hEmb.contMDiff w).mdifferentiableAt one_ne_zero
  have hE_diff := (mdifferentiableWithinAt_iff.mp hE_mdiff).2
  simp only [preimage_univ, univ_inter, I.range_eq_univ, differentiableWithinAt_univ,
    Jp, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at hE_diff
  have hval_diff := (mdifferentiableWithinAt_iff.mp hval_mdiff).2
  simp only [preimage_univ, univ_inter, I.range_eq_univ, differentiableWithinAt_univ,
    Ja, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at hval_diff
  have hE_fderiv : fderiv ℝ (E ∘ (extChartAt I w).symm) y₀ = mfderiv I Jp E w := by
    rw [hE_mdiff.mfderiv_abuse, I.range_eq_univ, fderivWithin_univ]
    rfl
  have hval_fderiv :
      fderiv ℝ ((Subtype.val : augmentedBehavior f 𝒪 N → _) ∘ (extChartAt I w).symm) y₀ =
        mfderiv I Ja (Subtype.val : augmentedBehavior f 𝒪 N → _) w := by
    rw [hval_mdiff.mfderiv_abuse, I.range_eq_univ, fderivWithin_univ]
    rfl
  have hE_has := hE_fderiv ▸ hE_diff.hasFDerivAt
  have hval_has := hval_fderiv ▸ hval_diff.hasFDerivAt
  have hD_has : HasFDerivWithinAt D (fderivWithin ℝ D 𝒜 (E w)) 𝒜 (E w) :=
    ((hD.contDiffWithinAt (hEA ⟨w, rfl⟩)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hcomp_has :=
    hD_has.comp_hasFDerivAt_of_eq y₀ hE_has
      (Filter.Eventually.of_forall fun y ↦ hEA ⟨(extChartAt I w).symm y, rfl⟩)
      (by simp only [Function.comp_apply, y₀, (extChartAt I w).left_inv (mem_extChartAt_source w)])
  have hcomp_eq :
      D ∘ (E ∘ (extChartAt I w).symm) =
        (Subtype.val : augmentedBehavior f 𝒪 N → _) ∘ (extChartAt I w).symm := by
    funext y
    exact hDE _
  have hderiv_comp :
      mfderiv I Ja (Subtype.val : augmentedBehavior f 𝒪 N → _) w =
        (fderivWithin ℝ D 𝒜 (E w)).comp (mfderiv I Jp E w) :=
    hval_has.unique (hcomp_eq ▸ hcomp_has)
  have hinj_val : Injective (mfderiv I Ja (Subtype.val : augmentedBehavior f 𝒪 N → _) w) :=
    hEmb.isImmersion.mfderiv_injective one_ne_zero w
  have hinj_E : Injective (mfderiv I Jp E w) := by
    rw [hderiv_comp] at hinj_val
    change Injective ((fderivWithin ℝ D 𝒜 (E w)) ∘ (mfderiv I Jp E w)) at hinj_val
    exact hinj_val.of_comp
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv I Jp E w).toLinearMap) hinj_E
  have hle' : Module.finrank ℝ (Fin (n + N * m) → ℝ) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := hle
  simpa only [finrank_euclideanSpace_fin, Module.finrank_fin_fun] using hle'

/-- Specialization of `latent_dim_le_of_contMDiff_reconstruction` to ambient maps `E` and `D`
satisfying `ContDiffOn` on subsets `W ⊇ 𝔅_N^+` and `𝒜 ⊇ E '' 𝔅_N^+`. -/
theorem latent_dim_le_of_contDiffOn_reconstruction
    {n m N p : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    (hf : ContDiffOn ℝ 1 f 𝒪)
    (hne : (augmentedBehavior f 𝒪 N).Nonempty)
    {W : Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))}
    (hBW : augmentedBehavior f 𝒪 N ⊆ W)
    {𝒜 : Set (EuclideanSpace ℝ (Fin p))}
    {E : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) → EuclideanSpace ℝ (Fin p)}
    {D : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hE : ContDiffOn ℝ 1 E W) (hD : ContDiffOn ℝ 1 D 𝒜)
    (hEA : E '' augmentedBehavior f 𝒪 N ⊆ 𝒜)
    (hDE : ∀ w ∈ augmentedBehavior f 𝒪 N, D (E w) = w) :
    n + N * m ≤ p := by
  obtain ⟨C, _, hEmb, _⟩ := exists_inducedManifold_rolloutDiffeo h𝒪 hf N
  have hE_mdiff : ContMDiff 𝓘(ℝ, Fin (n + N * m) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1
      (E ∘ (Subtype.val : augmentedBehavior f 𝒪 N → _)) :=
    hE.contMDiffOn.comp_contMDiff hEmb.contMDiff fun w ↦ hBW w.2
  exact latent_dim_le_of_contMDiff_reconstruction C hEmb hne hE_mdiff hD
    (by rintro _ ⟨w, rfl⟩; exact hEA ⟨w.1, w.2, rfl⟩) fun w ↦ hDE w.1 w.2

end LatentDimensionLowerBound

/-! ### 4. Consistency with the LTI Behavior used in DeePC -/

section LTIConsistency

variable {n m : ℕ}

/-- Linear discrete-time transition map `(x, u) ↦ A x + B u` for `A : ℝ^n →L[ℝ] ℝ^n` and
`B : ℝ^m →L[ℝ] ℝ^n`. -/
noncomputable def ltiTransition
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  A.comp ((ContinuousLinearMap.fst ℝ _ _).comp (stateInputEquiv n m).toContinuousLinearMap) +
    B.comp ((ContinuousLinearMap.snd ℝ _ _).comp (stateInputEquiv n m).toContinuousLinearMap)

/-- Defining formula for `Papers.arxiv_2609_19079.ltiTransition`. -/
theorem ltiTransition_def
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ltiTransition A B =
      A.comp ((ContinuousLinearMap.fst ℝ _ _).comp (stateInputEquiv n m).toContinuousLinearMap) +
        B.comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (stateInputEquiv n m).toContinuousLinearMap) := by rfl

@[simp]
theorem ltiTransition_apply
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + m))) :
    ltiTransition A B z =
      A (stateInputEquiv n m z).1 + B (stateInputEquiv n m z).2 := by rfl

/-- Evaluation of `ltiTransition A B` on a packed state-input pair `(x, u)`. -/
theorem ltiTransition_symm
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ltiTransition A B ((stateInputEquiv n m).symm (x, u)) = A x + B u := by
  simp [ltiTransition_apply]

/-- `ltiTransition A B` is globally `C^∞`. -/
theorem contDiff_ltiTransition
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (ltiTransition A B) :=
  (ltiTransition A B).contDiff

/-- Linear `k`-step rollout operator `q ↦ x_k(q)` for `x_{k+1} = A x_k + B u_k` (`k ≤ N`). -/
noncomputable def ltiRolloutStateLinear
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    ℕ → (EuclideanSpace ℝ (Fin (n + N * m)) →L[ℝ] EuclideanSpace ℝ (Fin n))
  | 0 => freeInitState
  | k + 1 =>
      if h : k < N then
        A.comp (ltiRolloutStateLinear A B N k) + B.comp (freeInputAt ⟨k, h⟩)
      else
        0

@[simp]
theorem ltiRolloutStateLinear_zero
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    ltiRolloutStateLinear A B N 0 = freeInitState := by rfl

@[simp]
theorem ltiRolloutStateLinear_succ_of_lt
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ)
    {k : ℕ} (hk : k < N) :
    ltiRolloutStateLinear A B N (k + 1) =
      A.comp (ltiRolloutStateLinear A B N k) + B.comp (freeInputAt ⟨k, hk⟩) := by
  conv_lhs => unfold ltiRolloutStateLinear
  rw [dite_eq_left hk]

/-- `ltiRolloutStateLinear A B N k q` agrees with `rolloutState (ltiTransition A B) N k q`
for all `k ≤ N`. -/
theorem ltiRolloutStateLinear_apply
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ)
    {k : ℕ} (hk : k ≤ N) (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    ltiRolloutStateLinear A B N k q = rolloutState (ltiTransition A B) N k q := by
  induction k with
  | zero => rw [ltiRolloutStateLinear_zero, rolloutState_zero]
  | succ k ih =>
    have hkN : k < N := hk
    rw [ltiRolloutStateLinear_succ_of_lt A B N hkN, rolloutState_succ_of_lt _ N hkN]
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ltiTransition_symm, ih hkN.le]

/-- Full LTI rollout continuous linear operator
`q ↦ Φ_N(q) : ℝ^(n + Nm) →L[ℝ] ℝ^(Nm + (N + 1)n)`. -/
noncomputable def ltiRolloutLinearMap
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    EuclideanSpace ℝ (Fin (n + N * m)) →L[ℝ]
      EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
  (behaviorSplitEquiv n m N).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + N * m)))).prod
      ((blockSeqEquiv N n).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k : Fin N ↦ ltiRolloutStateLinear A B N (k.1 + 1))))

/-- `ltiRolloutLinearMap A B N` agrees everywhere with `rolloutMap (ltiTransition A B) N`. -/
theorem ltiRolloutLinearMap_apply
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    ltiRolloutLinearMap A B N q = rolloutMap (ltiTransition A B) N q := by
  rw [rolloutMap_def]
  change (behaviorSplitEquiv n m N).symm
      (q, (blockSeqEquiv N n).symm fun k ↦ ltiRolloutStateLinear A B N (k.1 + 1) q) =
    (behaviorSplitEquiv n m N).symm (q, futureRollout (ltiTransition A B) N q)
  congr 2
  apply (blockSeqEquiv N n).injective
  ext k j
  change ((blockSeqEquiv N n) ((blockSeqEquiv N n).symm _)) k j =
    (blockSeqEquiv N n (futureRollout (ltiTransition A B) N q)) k j
  rw [ContinuousLinearEquiv.apply_symm_apply, ← blockAt_apply, blockAt_futureRollout]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j)
    (ltiRolloutStateLinear_apply A B N k.2 q)

/-- Injectivity of `ltiRolloutLinearMap A B N`. -/
theorem ltiRolloutLinearMap_injective
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    Injective (ltiRolloutLinearMap A B N) := by
  intro q₁ q₂ h
  rw [ltiRolloutLinearMap_apply, ltiRolloutLinearMap_apply] at h
  exact rolloutMap_injective _ N h

/-- For an LTI system `x_{k+1} = A x_k + B u_k`, the finite-horizon behavior
`𝔅_N^+` equals the linear subspace `im (ltiRolloutLinearMap A B N)`. -/
theorem augmentedBehavior_ltiTransition_eq_range
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    augmentedBehavior (ltiTransition A B) univ N =
      (LinearMap.range (ltiRolloutLinearMap A B N).toLinearMap :
        Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))) := by
  rw [← image_rolloutMap_eq_augmentedBehavior (ltiTransition A B) univ N]
  have hdom : rolloutDomain (ltiTransition A B) univ N = univ := by
    ext q
    simp [mem_rolloutDomain_iff]
  rw [hdom, image_univ]
  ext w
  simp [ltiRolloutLinearMap_apply]

/-- Dimension of the LTI finite-horizon behavior subspace is `n + N * m`. -/
theorem finrank_range_ltiRolloutLinearMap
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    Module.finrank ℝ (LinearMap.range (ltiRolloutLinearMap A B N).toLinearMap) = n + N * m := by
  rw [LinearMap.finrank_range_of_inj (ltiRolloutLinearMap_injective A B N),
    finrank_euclideanSpace_fin]

/-- The LTI finite-horizon behavior is an `(n + N * m)`-dimensional `C^∞` embedded submanifold of
`ℝ^(Nm + (N + 1)n)`. -/
theorem isEmbeddedSubmanifold_augmentedBehavior_lti
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) ∞ (n + N * m)
      (augmentedBehavior (ltiTransition A B) univ N) :=
  isEmbeddedSubmanifold_augmentedBehavior isOpen_univ (contDiff_ltiTransition A B).contDiffOn N

end LTIConsistency

end Papers.arxiv_2609_19079
