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

public import PaperLib.Analysis.ODE.ParametricFlow
public import Papers.arxiv_2609_19079.TrajectoryManifold

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Zero-Order-Hold Sampled Continuous-Time Systems and Numerical One-Step Maps

This module formalizes Section 6 of Arda Bayer's
*Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I: Existence,
Smoothness, and Intrinsic Dimension* (`arXiv:2609.19079`):

1. **Zero-order-hold (ZOH) sampled flow**:
   given a continuous-time vector field `F : ℝ^(n + m) → ℝ^n` on an open state-input domain
   `Ω ⊆ ℝ^(n + m)` and sampling step `Δ`, `Papers.arxiv_2609_19079.sampledDomain F hΩ Δ` is the
   maximal open set of pairs `(x, u)` whose ODE trajectory `x'(s) = F(x(s), u)` exists on `[0, Δ]`
   within `Ω`, and `Papers.arxiv_2609_19079.sampledFlow F hΩ Δ` is the time-`Δ` transition map
   `S_Δ(x, u) = x(Δ; x, u)`, built via `ODE.parametricFlow`.
   We prove openness of `sampledDomain`, `C^r` smoothness of `sampledFlow` (`1 ≤ r`), uniqueness
   against `HasDerivWithinAt` solutions on `[0, Δ]`, and the global state-Lipschitz specialization
   where `sampledDomain = Set.univ`.
2. **Sampled-system trajectory manifold**:
   `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior_sampledFlow` and
   `Papers.arxiv_2609_19079.exists_inducedManifold_rolloutDiffeo_sampledFlow` establish that the
   `N`-step ZOH sampled behavior is an `(n + N * m)`-dimensional `C^r` embedded submanifold
   globally diffeomorphic to its rollout domain.
3. **Numerical one-step integrators (Remark on numerical one-step maps)**:
   `Papers.arxiv_2609_19079.eulerTransition` and `Papers.arxiv_2609_19079.rk4Transition`
   (with domain `Papers.arxiv_2609_19079.rk4TransitionDomain`) formalize explicit Euler and
   classical 4-stage Runge–Kutta discretizations and verify that their `N`-step behaviors are `C^r`
   embedded submanifolds of dimension `n + N * m`.

## Main declarations

- `Papers.arxiv_2609_19079.sampledDomain`, `Papers.arxiv_2609_19079.sampledFlow`,
  `Papers.arxiv_2609_19079.sampledDomain_def`, `Papers.arxiv_2609_19079.sampledFlow_def`,
  `Papers.arxiv_2609_19079.mem_sampledDomain_iff`,
  `Papers.arxiv_2609_19079.sampledFlow_zero`,
  `Papers.arxiv_2609_19079.mem_sampledDomain_iff_exists_sol`,
  `Papers.arxiv_2609_19079.sampledFlow_eq_of_hasDerivWithinAt`.
- `Papers.arxiv_2609_19079.isOpen_sampledDomain`,
  `Papers.arxiv_2609_19079.contDiffOn_sampledFlow`,
  `Papers.arxiv_2609_19079.contDiffOn_sampledFlow_subset`.
- `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior_sampledFlow`,
  `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior_sampledFlow_domain`,
  `Papers.arxiv_2609_19079.exists_inducedManifold_rolloutDiffeo_sampledFlow`.
- `Papers.arxiv_2609_19079.sampledDomain_eq_univ_of_lipschitz`,
  `Papers.arxiv_2609_19079.contDiff_sampledFlow_of_lipschitz`,
  `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior_sampledFlow_of_lipschitz`.
- `Papers.arxiv_2609_19079.eulerTransition`,
  `Papers.arxiv_2609_19079.rk4TransitionDomain`,
  `Papers.arxiv_2609_19079.rk4Transition`,
  `Papers.arxiv_2609_19079.isOpen_rk4TransitionDomain`,
  `Papers.arxiv_2609_19079.contDiffOn_rk4Transition`,
  `Papers.arxiv_2609_19079.contDiffOn_eulerTransition`,
  `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior_rk4Transition`,
  `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior_eulerTransition`.

## Source correspondence

- `part1.tex` (`arXiv:2609.19079`):
  - Section 6:
    `sampledDomain`, `sampledFlow`, `mem_sampledDomain_iff_exists_sol`, `isOpen_sampledDomain`,
    `contDiffOn_sampledFlow`.
  - Section 6:
    `isEmbeddedSubmanifold_augmentedBehavior_sampledFlow`,
    `exists_inducedManifold_rolloutDiffeo_sampledFlow`.
  - Section 6 (Remark on numerical one-step maps): `eulerTransition`, `rk4TransitionDomain`,
    `rk4Transition`, `isEmbeddedSubmanifold_augmentedBehavior_rk4Transition`,
    `isEmbeddedSubmanifold_augmentedBehavior_eulerTransition`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold NNReal

namespace Papers.arxiv_2609_19079

section SampledContinuousTime

variable {n m : ℕ}

/-- Maximal domain of the zero-order-hold time-`Δ` flow map `S_Δ` inside `Ω ⊆ ℝ^(n + m)` for the
continuous-time vector field `x'(t) = F(x(t), u)`. -/
noncomputable def sampledDomain
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (Δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + m))) :=
  (stateInputEquiv n m) ⁻¹'
    ODE.parametricTimeDomain (F ∘ (stateInputEquiv n m).symm)
      (hΩ.preimage (stateInputEquiv n m).symm.continuous) Δ

/-- Defining formula for `Papers.arxiv_2609_19079.sampledDomain`. -/
theorem sampledDomain_def
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (Δ : ℝ) :
    sampledDomain F hΩ Δ =
      (stateInputEquiv n m) ⁻¹'
        ODE.parametricTimeDomain (F ∘ (stateInputEquiv n m).symm)
          (hΩ.preimage (stateInputEquiv n m).symm.continuous) Δ := by rfl

@[simp, grind =]
theorem mem_sampledDomain_iff
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} {hΩ : IsOpen Ω} {Δ : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + m))} :
    z ∈ sampledDomain F hΩ Δ ↔
      stateInputEquiv n m z ∈
        ODE.parametricTimeDomain (F ∘ (stateInputEquiv n m).symm)
          (hΩ.preimage (stateInputEquiv n m).symm.continuous) Δ :=
  Iff.rfl

/-- Every point `z ∈ sampledDomain F hΩ Δ` belongs to the vector-field domain `Ω`. -/
theorem sampledDomain_subset
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (Δ : ℝ) :
    sampledDomain F hΩ Δ ⊆ Ω := by
  intro z hz
  have hmem := (ODE.mem_of_mem_parametricFlowDomain (ODE.mem_parametricTimeDomain_iff.mp hz))
  simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hmem

/-- Zero-order-hold sampled transition map `S_Δ(x, u) := x(Δ; x, u)` for the ODE
`x'(t) = F(x(t), u)`. -/
noncomputable def sampledFlow
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin n) :=
  ODE.parametricFlow (F ∘ (stateInputEquiv n m).symm)
    (hΩ.preimage (stateInputEquiv n m).symm.continuous) Δ
    (stateInputEquiv n m z).1 (stateInputEquiv n m z).2

/-- Defining formula for `Papers.arxiv_2609_19079.sampledFlow`. -/
theorem sampledFlow_def
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (Δ : ℝ) :
    sampledFlow F hΩ Δ = fun z ↦
      ODE.parametricFlow (F ∘ (stateInputEquiv n m).symm)
        (hΩ.preimage (stateInputEquiv n m).symm.continuous) Δ
        (stateInputEquiv n m z).1 (stateInputEquiv n m z).2 := by rfl

@[simp, grind =]
theorem sampledFlow_zero
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω)
    (z : EuclideanSpace ℝ (Fin (n + m))) :
    sampledFlow F hΩ 0 z = (stateInputEquiv n m z).1 :=
  ODE.parametricFlow_zero _ _ _ _

/-- ODE solution characterization of `sampledDomain`: for `0 ≤ Δ` and a `C¹` vector field `F` on
`Ω`, `z ∈ sampledDomain F hΩ Δ` if and only if there exists a solution curve `γ : ℝ → ℝ^n`
starting at `(stateInputEquiv n m z).1`, remaining in `Ω`, and solving `γ'(s) = F(γ(s), u)` on
`[0, Δ]`. -/
theorem mem_sampledDomain_iff_exists_sol
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {z : EuclideanSpace ℝ (Fin (n + m))} :
    z ∈ sampledDomain F hΩ Δ ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        γ 0 = (stateInputEquiv n m z).1 ∧
        ∀ s ∈ Icc 0 Δ,
          (stateInputEquiv n m).symm (γ s, (stateInputEquiv n m z).2) ∈ Ω ∧
            HasDerivWithinAt γ
              (F ((stateInputEquiv n m).symm (γ s, (stateInputEquiv n m z).2))) (Icc 0 Δ) s := by
  have hFpair : ContDiffOn ℝ 1 (F ∘ (stateInputEquiv n m).symm)
      ((stateInputEquiv n m).symm ⁻¹' Ω) :=
    hF.comp (stateInputEquiv n m).symm.toContinuousLinearMap.contDiff.contDiffOn
      fun _ hp ↦ hp
  have h := @ODE.mem_parametricTimeDomain_iff_exists_sol
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    _ _ _ _ _ _
    (F ∘ (stateInputEquiv n m).symm) ((stateInputEquiv n m).symm ⁻¹' Ω)
    (hΩ.preimage (stateInputEquiv n m).symm.continuous) hFpair Δ hΔ
    (stateInputEquiv n m z).1 (stateInputEquiv n m z).2
  exact Iff.trans (by rfl) h

/-- Any solution curve `γ` on `[0, Δ]` puts its initial state-input pair inside
`sampledDomain F hΩ Δ` and satisfies `γ s = sampledFlow F hΩ s z` for all `s ∈ [0, Δ]`. -/
theorem sampledFlow_eq_of_hasDerivWithinAt
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {z : EuclideanSpace ℝ (Fin (n + m))}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ0 : γ 0 = (stateInputEquiv n m z).1)
    (hγ : ∀ s ∈ Icc 0 Δ,
      (stateInputEquiv n m).symm (γ s, (stateInputEquiv n m z).2) ∈ Ω ∧
        HasDerivWithinAt γ
          (F ((stateInputEquiv n m).symm (γ s, (stateInputEquiv n m z).2))) (Icc 0 Δ) s) :
    z ∈ sampledDomain F hΩ Δ ∧ ∀ s ∈ Icc 0 Δ, γ s = sampledFlow F hΩ s z := by
  have hFpair : ContDiffOn ℝ 1 (F ∘ (stateInputEquiv n m).symm)
      ((stateInputEquiv n m).symm ⁻¹' Ω) :=
    hF.comp (stateInputEquiv n m).symm.toContinuousLinearMap.contDiff.contDiffOn
      fun _ hp ↦ hp
  obtain ⟨hmem, heq⟩ := ODE.eq_parametricFlow_of_hasDerivWithinAt hFpair hΔ hγ0 hγ
  exact ⟨ODE.mem_parametricTimeDomain_iff.mpr hmem, heq⟩

/-- At every `z ∈ sampledDomain F hΩ t` (`t : ℝ`), `s ↦ sampledFlow F hΩ s z` satisfies the
continuous-time ODE `F` at time `t`. -/
theorem hasDerivAt_sampledFlow
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {t : ℝ} {z : EuclideanSpace ℝ (Fin (n + m))} (ht : z ∈ sampledDomain F hΩ t) :
    HasDerivAt (fun s ↦ sampledFlow F hΩ s z)
      (F ((stateInputEquiv n m).symm (sampledFlow F hΩ t z, (stateInputEquiv n m z).2))) t := by
  have hFpair : ContDiffOn ℝ 1 (F ∘ (stateInputEquiv n m).symm)
      ((stateInputEquiv n m).symm ⁻¹' Ω) :=
    hF.comp (stateInputEquiv n m).symm.toContinuousLinearMap.contDiff.contDiffOn
      fun _ hp ↦ hp
  exact ODE.hasDerivAt_parametricFlow hFpair (ODE.mem_parametricTimeDomain_iff.mp ht)

/-- Openness of `sampledDomain`: for a `C¹` vector field `F` on open `Ω ⊆ ℝ^(n + m)`,
`sampledDomain F hΩ Δ` is open. -/
theorem isOpen_sampledDomain
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (Δ : ℝ) :
    IsOpen (sampledDomain F hΩ Δ) := by
  have hFpair : ContDiffOn ℝ 1 (F ∘ (stateInputEquiv n m).symm)
      ((stateInputEquiv n m).symm ⁻¹' Ω) :=
    hF.comp (stateInputEquiv n m).symm.toContinuousLinearMap.contDiff.contDiffOn
      fun _ hp ↦ hp
  exact (ODE.isOpen_parametricTimeDomain hFpair Δ).preimage (stateInputEquiv n m).continuous

/-- Smoothness of the zero-order-hold sampled transition map: for a `C^r` vector field `F`
(`1 ≤ r : ℕ∞`) on open `Ω ⊆ ℝ^(n + m)`, `sampledFlow F hΩ Δ` is `C^r` on
`sampledDomain F hΩ Δ`. -/
theorem contDiffOn_sampledFlow
    {r : ℕ∞} (hr : 1 ≤ r)
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ r F Ω)
    (Δ : ℝ) :
    ContDiffOn ℝ r (sampledFlow F hΩ Δ) (sampledDomain F hΩ Δ) := by
  have hFpair : ContDiffOn ℝ r (F ∘ (stateInputEquiv n m).symm)
      ((stateInputEquiv n m).symm ⁻¹' Ω) :=
    hF.comp (stateInputEquiv n m).symm.toContinuousLinearMap.contDiff.contDiffOn
      fun _ hp ↦ hp
  exact (ODE.contDiffOn_parametricFlow_eval hr hFpair Δ).comp
    (stateInputEquiv n m).toContinuousLinearMap.contDiff.contDiffOn fun _ hz ↦ hz

/-- `C^r` smoothness of `sampledFlow F hΩ Δ` on any subset `𝒪 ⊆ sampledDomain F hΩ Δ`. -/
theorem contDiffOn_sampledFlow_subset
    {r : ℕ∞} (hr : 1 ≤ r)
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ r F Ω)
    {Δ : ℝ} {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪_sub : 𝒪 ⊆ sampledDomain F hΩ Δ) :
    ContDiffOn ℝ r (sampledFlow F hΩ Δ) 𝒪 :=
  (contDiffOn_sampledFlow hr hΩ hF Δ).mono h𝒪_sub

/-- Sampled continuous-time trajectory manifold: for any open domain
`𝒪 ⊆ sampledDomain F hΩ Δ` of admissible initial-state/input pairs (`1 ≤ r`), the
finite-horizon ZOH sampled behavior `𝔅_N^+(S_Δ)` is a `C^r` embedded submanifold of
`ℝ^(Nm + (N + 1)n)` of dimension `n + N * m`. -/
theorem isEmbeddedSubmanifold_augmentedBehavior_sampledFlow
    {r : ℕ∞} (hr : 1 ≤ r)
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ r F Ω)
    {Δ : ℝ} {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    (h𝒪_sub : 𝒪 ⊆ sampledDomain F hΩ Δ) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (n + N * m)
      (augmentedBehavior (sampledFlow F hΩ Δ) 𝒪 N) :=
  isEmbeddedSubmanifold_augmentedBehavior h𝒪
    (contDiffOn_sampledFlow_subset hr hΩ hF h𝒪_sub) N

/-- Trajectory manifold theorem on the maximal ZOH existence domain `sampledDomain F hΩ Δ`. -/
theorem isEmbeddedSubmanifold_augmentedBehavior_sampledFlow_domain
    {r : ℕ∞} (hr : 1 ≤ r)
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ r F Ω)
    (Δ : ℝ) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (n + N * m)
      (augmentedBehavior (sampledFlow F hΩ Δ) (sampledDomain F hΩ Δ) N) :=
  isEmbeddedSubmanifold_augmentedBehavior_sampledFlow hr hΩ hF
    (isOpen_sampledDomain hΩ (hF.of_le (by exact_mod_cast hr)) Δ) Subset.rfl N

/-- Global `C^r` rollout diffeomorphism onto the ZOH sampled trajectory manifold. -/
theorem exists_inducedManifold_rolloutDiffeo_sampledFlow
    {r : ℕ∞} (hr : 1 ≤ r)
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ r F Ω)
    {Δ : ℝ} {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    (h𝒪_sub : 𝒪 ⊆ sampledDomain F hΩ Δ) (N : ℕ) :
    let hOpen := isOpen_rolloutDomain h𝒪
      (contDiffOn_sampledFlow_subset hr hΩ hF h𝒪_sub).continuousOn N
    ∃ C : ChartedSpace (Fin (n + N * m) → ℝ) (augmentedBehavior (sampledFlow F hΩ Δ) 𝒪 N),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (n + N * m) → ℝ) r (augmentedBehavior (sampledFlow F hΩ Δ) 𝒪 N) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n + N * m) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
        (Subtype.val : augmentedBehavior (sampledFlow F hΩ Δ) 𝒪 N → _) ∧
      ∃ Φ : Opens.mk (rolloutDomain (sampledFlow F hΩ Δ) 𝒪 N) hOpen ≃ₘ^r⟮
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m))), 𝓘(ℝ, Fin (n + N * m) → ℝ)⟯
          (augmentedBehavior (sampledFlow F hΩ Δ) 𝒪 N),
        (∀ q : Opens.mk (rolloutDomain (sampledFlow F hΩ Δ) 𝒪 N) hOpen,
          (Φ q).1 = rolloutMap (sampledFlow F hΩ Δ) N q.1) ∧
        (∀ w : augmentedBehavior (sampledFlow F hΩ Δ) 𝒪 N,
          (Φ.symm w).1 = freeCoordProj n m N w.1) :=
  exists_inducedManifold_rolloutDiffeo h𝒪 (contDiffOn_sampledFlow_subset hr hΩ hF h𝒪_sub) N

/-- When `F` is globally state-Lipschitz for every input `u`, `sampledDomain F isOpen_univ Δ`
is all of `ℝ^(n + m)`. -/
theorem sampledDomain_eq_univ_of_lipschitz
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ u : EuclideanSpace ℝ (Fin m),
      ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ F ((stateInputEquiv n m).symm (x, u))))
    (Δ : ℝ) :
    sampledDomain F isOpen_univ Δ = univ := by
  have heq : ODE.parametricTimeDomain (F ∘ (stateInputEquiv n m).symm)
      (isOpen_univ.preimage (stateInputEquiv n m).symm.continuous) Δ = univ := by
    convert ODE.parametricTimeDomain_eq_univ_of_lipschitz
      (F := F ∘ (stateInputEquiv n m).symm) hlip Δ
    simp
  ext z
  rw [mem_sampledDomain_iff, heq]
  exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- Global `C^r` smoothness of `sampledFlow F isOpen_univ Δ` for globally state-Lipschitz `C^r`
vector fields. -/
theorem contDiff_sampledFlow_of_lipschitz
    {r : ℕ∞} (hr : 1 ≤ r)
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ r F)
    (hlip : ∀ u : EuclideanSpace ℝ (Fin m),
      ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ F ((stateInputEquiv n m).symm (x, u))))
    (Δ : ℝ) :
    ContDiff ℝ r (sampledFlow F isOpen_univ Δ) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_sampledFlow_subset hr isOpen_univ hF.contDiffOn
    (by rw [sampledDomain_eq_univ_of_lipschitz hlip Δ])

/-- Trajectory manifold theorem on the entire ambient behavior for globally state-Lipschitz `C^r`
continuous-time vector fields. -/
theorem isEmbeddedSubmanifold_augmentedBehavior_sampledFlow_of_lipschitz
    {r : ℕ∞} (hr : 1 ≤ r)
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ r F)
    (hlip : ∀ u : EuclideanSpace ℝ (Fin m),
      ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ F ((stateInputEquiv n m).symm (x, u))))
    (Δ : ℝ) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (n + N * m)
      (augmentedBehavior (sampledFlow F isOpen_univ Δ) univ N) :=
  isEmbeddedSubmanifold_augmentedBehavior isOpen_univ
    (contDiff_sampledFlow_of_lipschitz hr hF hlip Δ).contDiffOn N

end SampledContinuousTime

section NumericalOneStepMaps

variable {n m : ℕ}

/-- Explicit Euler one-step transition map `x + Δ * F(x, u)` on `ℝ^(n + m)`. -/
noncomputable def eulerTransition
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin n) :=
  ODE.eulerStep (F ∘ (stateInputEquiv n m).symm) Δ (stateInputEquiv n m z)

/-- Defining formula for `Papers.arxiv_2609_19079.eulerTransition`. -/
theorem eulerTransition_def
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    eulerTransition F Δ = fun z ↦
      ODE.eulerStep (F ∘ (stateInputEquiv n m).symm) Δ (stateInputEquiv n m z) := by rfl

@[simp, grind =]
theorem eulerTransition_apply
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + m))) :
    eulerTransition F Δ z = (stateInputEquiv n m z).1 + Δ • F z := by
  simp [eulerTransition]

/-- Open domain on which all four stage evaluations of classical RK4 remain in `Ω`. -/
noncomputable def rk4TransitionDomain
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin (n + m)))) (Δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + m))) :=
  (stateInputEquiv n m) ⁻¹'
    ODE.rk4Domain (F ∘ (stateInputEquiv n m).symm) ((stateInputEquiv n m).symm ⁻¹' Ω) Δ

/-- Defining formula for `Papers.arxiv_2609_19079.rk4TransitionDomain`. -/
theorem rk4TransitionDomain_def
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin (n + m)))) (Δ : ℝ) :
    rk4TransitionDomain F Ω Δ =
      (stateInputEquiv n m) ⁻¹'
        ODE.rk4Domain (F ∘ (stateInputEquiv n m).symm) ((stateInputEquiv n m).symm ⁻¹' Ω) Δ := by
  rfl

theorem mem_rk4TransitionDomain_iff
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} {Δ : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + m))} :
    z ∈ rk4TransitionDomain F Ω Δ ↔
      stateInputEquiv n m z ∈
        ODE.rk4Domain (F ∘ (stateInputEquiv n m).symm) ((stateInputEquiv n m).symm ⁻¹' Ω) Δ :=
  Iff.rfl

/-- Classical 4-stage Runge–Kutta one-step transition map for `x'(t) = F(x(t), u)`. -/
noncomputable def rk4Transition
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin n) :=
  ODE.rk4Step (F ∘ (stateInputEquiv n m).symm) Δ (stateInputEquiv n m z)

/-- Defining formula for `Papers.arxiv_2609_19079.rk4Transition`. -/
theorem rk4Transition_def
    (F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    rk4Transition F Δ = fun z ↦
      ODE.rk4Step (F ∘ (stateInputEquiv n m).symm) Δ (stateInputEquiv n m z) := by rfl

/-- Openness of the RK4 domain `rk4TransitionDomain F Ω Δ` for continuous `F` on open `Ω`. -/
theorem isOpen_rk4TransitionDomain
    {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContinuousOn F Ω)
    (Δ : ℝ) :
    IsOpen (rk4TransitionDomain F Ω Δ) := by
  have hFpair : ContinuousOn (F ∘ (stateInputEquiv n m).symm)
      ((stateInputEquiv n m).symm ⁻¹' Ω) :=
    hF.comp (stateInputEquiv n m).symm.continuous.continuousOn fun _ hp ↦ hp
  exact (ODE.isOpen_rk4Domain (hΩ.preimage (stateInputEquiv n m).symm.continuous)
    hFpair Δ).preimage (stateInputEquiv n m).continuous

/-- `C^r` smoothness of `rk4Transition F Δ` on `rk4TransitionDomain F Ω Δ` for any `r : ℕ∞ω`. -/
theorem contDiffOn_rk4Transition
    {r : ℕ∞ω} {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hF : ContDiffOn ℝ r F Ω) (Δ : ℝ) :
    ContDiffOn ℝ r (rk4Transition F Δ) (rk4TransitionDomain F Ω Δ) := by
  have hFpair : ContDiffOn ℝ r (F ∘ (stateInputEquiv n m).symm)
      ((stateInputEquiv n m).symm ⁻¹' Ω) :=
    hF.comp (stateInputEquiv n m).symm.toContinuousLinearMap.contDiff.contDiffOn
      fun _ hp ↦ hp
  have hstep := ODE.contDiffOn_rk4Step hFpair Δ
  have hcle : ContDiffOn ℝ r (stateInputEquiv n m).toContinuousLinearMap
      (rk4TransitionDomain F Ω Δ) :=
    ((stateInputEquiv n m).toContinuousLinearMap.contDiff (n := r)).contDiffOn
  have hmaps : Set.MapsTo (stateInputEquiv n m).toContinuousLinearMap
      (rk4TransitionDomain F Ω Δ)
      (ODE.rk4Domain (F ∘ (stateInputEquiv n m).symm)
        ((stateInputEquiv n m).symm ⁻¹' Ω) Δ) := by
    intro z hz
    simpa only [ContinuousLinearEquiv.coe_coe] using mem_rk4TransitionDomain_iff.mp hz
  have hrk : rk4Transition F Δ =
      ODE.rk4Step (F ∘ (stateInputEquiv n m).symm) Δ ∘
        (stateInputEquiv n m).toContinuousLinearMap := by
    funext z
    simp only [rk4Transition, Function.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hrk]
  exact hstep.comp hcle hmaps

/-- `C^r` smoothness of `eulerTransition F Δ` on `Ω` for any `r : ℕ∞ω`. -/
theorem contDiffOn_eulerTransition
    {r : ℕ∞ω} {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hF : ContDiffOn ℝ r F Ω) (Δ : ℝ) :
    ContDiffOn ℝ r (eulerTransition F Δ) Ω := by
  have hfst : ContDiffOn ℝ r
      (fun z : EuclideanSpace ℝ (Fin (n + m)) ↦ (stateInputEquiv n m z).1) Ω :=
    ((ContinuousLinearMap.fst ℝ _ _).comp
      (stateInputEquiv n m).toContinuousLinearMap).contDiff.contDiffOn
  have heq : eulerTransition F Δ =
      fun z ↦ (stateInputEquiv n m z).1 + Δ • F z :=
    funext (eulerTransition_apply F Δ)
  rw [heq]
  exact hfst.add (hF.const_smul Δ)

/-- RK4 trajectory manifold: the `N`-step behavior generated by classical 4-stage Runge–Kutta
on `rk4TransitionDomain F Ω Δ` is a `C^r` embedded submanifold of dimension `n + N * m`. -/
theorem isEmbeddedSubmanifold_augmentedBehavior_rk4Transition
    {r : ℕ∞ω} {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ r F Ω)
    (Δ : ℝ) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (n + N * m)
      (augmentedBehavior (rk4Transition F Δ) (rk4TransitionDomain F Ω Δ) N) :=
  isEmbeddedSubmanifold_augmentedBehavior (isOpen_rk4TransitionDomain hΩ hF.continuousOn Δ)
    (contDiffOn_rk4Transition hF Δ) N

/-- Explicit Euler trajectory manifold: the `N`-step behavior generated by explicit Euler on `Ω`
is a `C^r` embedded submanifold of dimension `n + N * m`. -/
theorem isEmbeddedSubmanifold_augmentedBehavior_eulerTransition
    {r : ℕ∞ω} {F : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + m)))} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ r F Ω)
    (Δ : ℝ) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (n + N * m)
      (augmentedBehavior (eulerTransition F Δ) Ω N) :=
  isEmbeddedSubmanifold_augmentedBehavior hΩ (contDiffOn_eulerTransition hF Δ) N

end NumericalOneStepMaps

end Papers.arxiv_2609_19079
