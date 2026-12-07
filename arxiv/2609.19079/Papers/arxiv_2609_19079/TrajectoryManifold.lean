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
public import PaperLib.Geometry.Manifold.Transversality.Basic
public import Papers.arxiv_2609_19079.Behavior
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Existence, Smoothness, and Dimension of the Finite-Horizon Trajectory Manifold

This module formalizes Sections 3.3 and 3.4 of Arda Bayer's
*Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I: Existence,
Smoothness, and Intrinsic Dimension* (`arXiv:2609.19079`):

1. **Main manifold theorem**:
   - `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior`: for open `𝒪` and `C^r`
     dynamics `f`, the terminal-state-augmented `N`-step behavior `𝔅_N^+` is a
     `(n + N * m)`-dimensional `C^r` embedded submanifold of `ℝ^(N * m + (N + 1) * n)`.
   - `Papers.arxiv_2609_19079.isSmoothEmbedding_rolloutMap`: for `1 ≤ r`, the rollout map `Φ_N`
     restricted to `Opens.mk (rolloutDomain f 𝒪 N) ...` is a `C^r` smooth embedding into
     `ℝ^(N * m + (N + 1) * n)`.
   - `Papers.arxiv_2609_19079.exists_inducedManifold_rolloutDiffeo`: `𝔅_N^+` carries an induced
     `C^r` manifold structure modeled on `Fin (n + N * m) → ℝ` for which `Subtype.val` is a `C^r`
     smooth embedding and `Φ_N` restricts to a `C^r` diffeomorphism `𝒟_N ≃ₘ^r 𝔅_N^+` with inverse
     given by the coordinate projection `freeCoordProj`.
2. **Equivalent regular-level-set viewpoint (Section 3.4)**:
   - `Papers.arxiv_2609_19079.constraintDomain` and `Papers.arxiv_2609_19079.constraintMap`:
     the dynamic defect map `Γ_N(w) = col(x₁ - f(x₀, u₀), ..., x_N - f(x_{N-1}, u_{N-1}))` on
     the open set `Ω_N` where all evaluations of `f` are valid, with `𝔅_N^+ = Ω_N ∩ Γ_N⁻¹({0})`.
   - `Papers.arxiv_2609_19079.futureStateJacobian_bijective`: the
     block lower-bidiagonal Jacobian `∂Γ_N / ∂(x₁, ..., x_N)` is bijective at every `w ∈ Ω_N`,
     hence `0` is a regular value of `Γ_N` on `Ω_N`
     (`Papers.arxiv_2609_19079.isRegularValue_constraintMap_zero`), providing an independent
     regular-level derivation of `isEmbeddedSubmanifold_augmentedBehavior` of dimension
     `(N * m + (N + 1) * n) - N * n = n + N * m`.

## Main declarations

- `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior`: embedded submanifold
  structure on `𝔅_N^+` of dimension `n + N * m`.
- `Papers.arxiv_2609_19079.isSmoothEmbedding_rolloutMap`: `Φ_N : 𝒟_N → ℝ^(Nm + (N + 1)n)` is a
  smooth embedding (`1 ≤ r`).
- `Papers.arxiv_2609_19079.exists_inducedManifold_rolloutDiffeo`: global `C^r` rollout
  diffeomorphism `𝒟_N ≃ₘ^r 𝔅_N^+`.
- `Papers.arxiv_2609_19079.constraintDomain`, `Papers.arxiv_2609_19079.constraintMap`,
  `Papers.arxiv_2609_19079.isOpen_constraintDomain`,
  `Papers.arxiv_2609_19079.contDiffOn_constraintMap`,
  `Papers.arxiv_2609_19079.augmentedBehavior_eq_constraintPreimage`.
- `Papers.arxiv_2609_19079.futureStateEmbed`, `Papers.arxiv_2609_19079.futureStateJacobian`,
  `Papers.arxiv_2609_19079.futureStateJacobian_bijective`,
  `Papers.arxiv_2609_19079.surjective_fderiv_constraintMap`,
  `Papers.arxiv_2609_19079.isRegularValue_constraintMap_zero`,
  `Papers.arxiv_2609_19079.isEmbeddedSubmanifold_augmentedBehavior_of_regularValue`.

## Source correspondence

- `part1.tex` (`arXiv:2609.19079`):
  - Section 3.3:
    `isEmbeddedSubmanifold_augmentedBehavior`, `isSmoothEmbedding_rolloutMap`,
    `exists_inducedManifold_rolloutDiffeo`.
  - Section 3.4:
    `constraintDomain`, `constraintMap`, `augmentedBehavior_eq_constraintPreimage`,
    `futureStateJacobian_bijective`, `isRegularValue_constraintMap_zero`,
    `isEmbeddedSubmanifold_augmentedBehavior_of_regularValue`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_19079

/-! ### 1. Main Trajectory Manifold Theorem -/

section MainTheorem

variable {n m : ℕ}

/-- Graph identification for `augmentedBehavior`: under `(behaviorSplitEquiv n m N).symm`,
`augmentedBehavior f 𝒪 N` is the image of
`Manifold.graphOn (futureRollout f N) (rolloutDomain f 𝒪 N)`. -/
theorem augmentedBehavior_eq_image_graphOn
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    augmentedBehavior f 𝒪 N =
      (behaviorSplitEquiv n m N).symm ''
        Manifold.graphOn (futureRollout f N) (rolloutDomain f 𝒪 N) := by
  have h : Manifold.graphOn (futureRollout f N) (rolloutDomain f 𝒪 N) =
      behaviorSplitEquiv n m N '' augmentedBehavior f 𝒪 N := by
    rw [image_behaviorSplitEquiv_augmentedBehavior]
    ext p
    simp [Manifold.mem_graphOn]
  rw [h, Set.image_image]
  ext w
  simp

/-- **Embedded submanifold and intrinsic dimension**:
for open `𝒪 ⊆ ℝ^(n + m)` and `f` of class `C^r` on `𝒪`, the terminal-state-augmented `N`-step
behavior `𝔅_N^+` is a `C^r` embedded submanifold of `ℝ^(Nm + (N + 1)n)` of dimension
`n + N * m`. -/
theorem isEmbeddedSubmanifold_augmentedBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (n + N * m)
      (augmentedBehavior f 𝒪 N) := by
  have hgraph :
      Manifold.IsEmbeddedSubmanifold
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m)) × EuclideanSpace ℝ (Fin (N * n))) r
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + N * m))))
        (Manifold.graphOn (futureRollout f N) (rolloutDomain f 𝒪 N)) :=
    Manifold.isEmbeddedSubmanifold_graphOn (isOpen_rolloutDomain h𝒪 hf.continuousOn N)
      (contDiffOn_futureRollout h𝒪 hf N)
  rw [finrank_euclideanSpace_fin] at hgraph
  rw [augmentedBehavior_eq_image_graphOn]
  exact hgraph.image_continuousLinearEquiv (behaviorSplitEquiv n m N).symm

/-- For open `𝒪` and `f` of class `C^r` (`1 ≤ r`), the Fréchet derivative of `rolloutMap f N`
at any point of `rolloutDomain f 𝒪 N` is injective (and admits left inverse `freeCoordProj`). -/
theorem injective_fderiv_rolloutMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hr : 1 ≤ r) (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ)
    {q : EuclideanSpace ℝ (Fin (n + N * m))} (hq : q ∈ rolloutDomain f 𝒪 N) :
    Injective (fderiv ℝ (rolloutMap f N) q) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hdiff : DifferentiableAt ℝ (rolloutMap f N) q :=
    ((contDiffOn_rolloutMap h𝒪 hf N).contDiffAt
      ((isOpen_rolloutDomain h𝒪 hf.continuousOn N).mem_nhds hq)).differentiableAt hr0
  have hcomp : ((freeCoordProj n m N).comp (fderiv ℝ (rolloutMap f N) q)) =
      ContinuousLinearMap.id ℝ _ := by
    have h1 : HasFDerivAt (fun x ↦ freeCoordProj n m N (rolloutMap f N x))
        ((freeCoordProj n m N).comp (fderiv ℝ (rolloutMap f N) q)) q :=
      (freeCoordProj n m N).hasFDerivAt.comp q hdiff.hasFDerivAt
    have h2 : HasFDerivAt (fun x ↦ freeCoordProj n m N (rolloutMap f N x))
        (ContinuousLinearMap.id ℝ _) q := by
      have hid : (fun x ↦ freeCoordProj n m N (rolloutMap f N x)) = id := by
        funext x
        exact freeCoordProj_rolloutMap f N x
      rw [hid]
      exact hasFDerivAt_id q
    exact h1.unique h2
  intro v₁ v₂ hv
  have hv' := congrArg (freeCoordProj n m N) hv
  have h1 := congrArg (fun L : _ →L[ℝ] _ ↦ L v₁) hcomp
  have h2 := congrArg (fun L : _ →L[ℝ] _ ↦ L v₂) hcomp
  simpa using h1.symm.trans (hv'.trans h2)

/-- `Φ_N` restricted to the open submanifold `Opens.mk (rolloutDomain f 𝒪 N) ...` is a
topological embedding into `ℝ^(Nm + (N + 1)n)`. -/
theorem isEmbedding_rolloutMap_opens
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    (hf : ContinuousOn f 𝒪) (N : ℕ) :
    let hOpen := isOpen_rolloutDomain h𝒪 hf N
    IsEmbedding (fun q : Opens.mk (rolloutDomain f 𝒪 N) hOpen ↦ rolloutMap f N q.1) := by
  intro hOpen
  have hf0 : ContDiffOn ℝ 0 f 𝒪 := contDiffOn_zero.mpr hf
  have hcont : Continuous
      (fun q : Opens.mk (rolloutDomain f 𝒪 N) hOpen ↦ rolloutMap f N q.1) :=
    (contDiffOn_rolloutMap h𝒪 hf0 N).continuousOn.comp_continuous continuous_subtype_val
      fun q ↦ q.2
  refine IsEmbedding.of_comp hcont (freeCoordProj n m N).continuous ?_
  have hcomp : (freeCoordProj n m N ∘
      fun q : Opens.mk (rolloutDomain f 𝒪 N) hOpen ↦ rolloutMap f N q.1) = Subtype.val := by
    funext q
    exact freeCoordProj_rolloutMap f N q.1
  rw [hcomp]
  exact IsEmbedding.subtypeVal

/-- **Smooth embedding property of `Φ_N` (`1 ≤ r`)**: on the open submanifold
`Opens.mk (rolloutDomain f 𝒪 N) ...`, the rollout map `Φ_N` is a `C^r` smooth embedding into
`ℝ^(Nm + (N + 1)n)`. -/
theorem isSmoothEmbedding_rolloutMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hr : 1 ≤ r) (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) :
    let hOpen := isOpen_rolloutDomain h𝒪 hf.continuousOn N
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
      (fun q : Opens.mk (rolloutDomain f 𝒪 N) hOpen ↦ rolloutMap f N q.1) := by
  intro hOpen
  have hmdiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
      (fun q : Opens.mk (rolloutDomain f 𝒪 N) hOpen ↦ rolloutMap f N q.1) :=
    (contDiffOn_rolloutMap h𝒪 hf N).contMDiffOn.comp_contMDiff contMDiff_subtype_val fun q ↦ q.2
  have himm : Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
      (fun q : Opens.mk (rolloutDomain f 𝒪 N) hOpen ↦ rolloutMap f N q.1) := by
    refine ContMDiff.isImmersion_of_injective_mfderiv hmdiff hr fun q ↦ ?_
    have heq : (fun x : Opens.mk (rolloutDomain f 𝒪 N) hOpen ↦ rolloutMap f N x.1) =
        rolloutMap f N ∘ (Subtype.val : Opens.mk (rolloutDomain f 𝒪 N) hOpen → _) := rfl
    have hinj := injective_fderiv_rolloutMap h𝒪 hr hf N q.2
    intro v₁ v₂ hv
    have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (U := Opens.mk (rolloutDomain f 𝒪 N) hOpen)
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m))))
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))))
      (f := rolloutMap f N) (x := q) v₁
    have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (U := Opens.mk (rolloutDomain f 𝒪 N) hOpen)
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m))))
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))))
      (f := rolloutMap f N) (x := q) v₂
    have hv1 :
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (rolloutMap f N) q.1 v₁ =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (rolloutMap f N) q.1 v₂ :=
      h1.symm.trans (hv.trans h2)
    rw [mfderiv_eq_fderiv] at hv1
    have hv2 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (rolloutMap f N q.1)) hv1
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (rolloutMap f N q.1))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (rolloutMap f N q.1)).symm
          (fderiv ℝ (rolloutMap f N) q.1
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (q.1 : EuclideanSpace ℝ (Fin (n + N * m))))
              v₁))) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (rolloutMap f N q.1))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (rolloutMap f N q.1)).symm
          (fderiv ℝ (rolloutMap f N) q.1
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (q.1 : EuclideanSpace ℝ (Fin (n + N * m))))
              v₂))) at hv2
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hv2
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (q.1 : EuclideanSpace ℝ (Fin (n + N * m)))).injective (hinj hv2)
  exact ⟨himm, isEmbedding_rolloutMap_opens h𝒪 hf.continuousOn N⟩

/-- **Global `C^r` diffeomorphism onto the trajectory manifold**:
for open `𝒪 ⊆ ℝ^(n + m)` and `f` of class `C^r` on `𝒪`, `augmentedBehavior f 𝒪 N` admits an
induced `C^r` manifold structure modeled on `Fin (n + N * m) → ℝ` for which `Subtype.val` is a
`C^r` smooth embedding and `Φ_N` restricts to a `C^r` diffeomorphism from
`Opens.mk (rolloutDomain f 𝒪 N) ...` onto `augmentedBehavior f 𝒪 N` with inverse given by
`freeCoordProj`. -/
theorem exists_inducedManifold_rolloutDiffeo
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) :
    let hOpen := isOpen_rolloutDomain h𝒪 hf.continuousOn N
    ∃ C : ChartedSpace (Fin (n + N * m) → ℝ) (augmentedBehavior f 𝒪 N),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (n + N * m) → ℝ) r (augmentedBehavior f 𝒪 N) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n + N * m) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r
        (Subtype.val : augmentedBehavior f 𝒪 N → _) ∧
      ∃ Φ : Opens.mk (rolloutDomain f 𝒪 N) hOpen ≃ₘ^r⟮
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m))), 𝓘(ℝ, Fin (n + N * m) → ℝ)⟯
          (augmentedBehavior f 𝒪 N),
        (∀ q : Opens.mk (rolloutDomain f 𝒪 N) hOpen, (Φ q).1 = rolloutMap f N q.1) ∧
        (∀ w : augmentedBehavior f 𝒪 N, (Φ.symm w).1 = freeCoordProj n m N w.1) := by
  classical
  intro hOpen
  let D := Opens.mk (rolloutDomain f 𝒪 N) hOpen
  obtain ⟨C, hman, hEmb⟩ :=
    (isEmbeddedSubmanifold_augmentedBehavior h𝒪 hf N).exists_inducedManifold_smoothEmbedding
  refine ⟨C, hman, hEmb, ?_⟩
  by_cases hne : Nonempty D
  · obtain ⟨q₀⟩ := hne
    let Φ_fun : D → EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
      fun q ↦ rolloutMap f N q.1
    have hΦ_cont : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r Φ_fun :=
      (contDiffOn_rolloutMap h𝒪 hf N).contMDiffOn.comp_contMDiff contMDiff_subtype_val fun q ↦ q.2
    have hΦ_range : Set.range Φ_fun = augmentedBehavior f 𝒪 N := by
      rw [← image_rolloutMap_eq_augmentedBehavior f 𝒪 N]
      ext w
      simp only [Φ_fun, mem_range, Subtype.exists, mem_image]
      exact ⟨fun ⟨q, hq, heq⟩ ↦ ⟨q, hq, heq⟩, fun ⟨q, hq, heq⟩ ↦ ⟨q, hq, heq⟩⟩
    let W : Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :=
      freeCoordProj n m N ⁻¹' rolloutDomain f 𝒪 N
    have hZW : augmentedBehavior f 𝒪 N ⊆ W := fun w hw ↦
      (rolloutMap_freeCoordProj_of_mem hw).1
    let Ψ : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) → D := fun w ↦
      if h : freeCoordProj n m N w ∈ rolloutDomain f 𝒪 N then ⟨freeCoordProj n m N w, h⟩ else q₀
    have hΨ_cont : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + N * m))) r Ψ W := by
      rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff D Ψ W]
      have hcongr : EqOn (Subtype.val ∘ Ψ) (freeCoordProj n m N) W := fun w hw ↦ by
        dsimp only [Function.comp_apply, Ψ]
        have hw' : freeCoordProj n m N w ∈ rolloutDomain f 𝒪 N := hw
        rw [dite_eq_left hw']
      exact (freeCoordProj n m N).contDiff.contMDiff.contMDiffOn.congr hcongr
    let Φ := Manifold.diffeomorphOfIsSmoothEmbeddingLeftInverse hEmb Φ_fun hΦ_cont hΦ_range
      Ψ hZW hΨ_cont fun q ↦ by
        apply Subtype.ext
        dsimp only [Ψ, Φ_fun]
        have hmem : freeCoordProj n m N (rolloutMap f N q.1) ∈ rolloutDomain f 𝒪 N := by
          rw [freeCoordProj_rolloutMap]
          exact q.2
        rw [dite_eq_left hmem]
        exact freeCoordProj_rolloutMap f N q.1
    refine ⟨Φ, fun q ↦ rfl, fun w ↦ ?_⟩
    change (Ψ w.1).1 = freeCoordProj n m N w.1
    dsimp only [Ψ]
    have hw' : freeCoordProj n m N w.1 ∈ rolloutDomain f 𝒪 N := hZW w.2
    rw [dite_eq_left hw']
  · have : IsEmpty D := not_nonempty_iff.1 hne
    have : IsEmpty (augmentedBehavior f 𝒪 N) := ⟨fun w ↦ hne ⟨⟨freeCoordProj n m N w.1,
      (rolloutMap_freeCoordProj_of_mem w.2).1⟩⟩⟩
    exact
      ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
         contMDiff_toFun := isEmptyElim
         contMDiff_invFun := isEmptyElim }, isEmptyElim, isEmptyElim⟩

end MainTheorem

/-! ### 2. Equivalent Regular-Level-Set Viewpoint (Section 3.4) -/

section RegularLevelSet

variable {n m : ℕ}

/-- Open subset `Ω_N ⊆ ℝ^(Nm + (N + 1)n)` of finite-horizon signal vectors where all `N`
evaluations `(x_k, u_k)` belong to `𝒪`. -/
def constraintDomain (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :=
  {w | ∀ k : Fin N, trajectoryStepPair k w ∈ 𝒪}

/-- Defining equality for `Papers.arxiv_2609_19079.constraintDomain`. -/
theorem constraintDomain_def (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    constraintDomain 𝒪 N = {w | ∀ k : Fin N, trajectoryStepPair k w ∈ 𝒪} := by rfl

@[simp, grind =]
theorem mem_constraintDomain_iff {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} :
    w ∈ constraintDomain 𝒪 N ↔ ∀ k : Fin N, trajectoryStepPair k w ∈ 𝒪 :=
  Iff.rfl

/-- `constraintDomain 𝒪 N` is open whenever `𝒪` is open. -/
theorem isOpen_constraintDomain {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    (N : ℕ) :
    IsOpen (constraintDomain (m := m) 𝒪 N) := by
  have heq : constraintDomain (m := m) 𝒪 N = ⋂ k : Fin N, (trajectoryStepPair k) ⁻¹' 𝒪 := by
    ext w
    simp [mem_constraintDomain_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ h𝒪.preimage (trajectoryStepPair k).continuous

/-- Single step residual `x_{k+1} - f(x_k, u_k) ∈ ℝ^n` for `k : Fin N`. -/
noncomputable def constraintBlock
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ} (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) : EuclideanSpace ℝ (Fin n) :=
  trajectoryStateAt k.succ w - f (trajectoryStepPair k w)

@[simp]
theorem constraintBlock_apply
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) {N : ℕ} (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    constraintBlock f k w = trajectoryStateAt k.succ w - f (trajectoryStepPair k w) := by rfl

/-- Dynamic constraint map
`Γ_N(w) := col(x₁ - f(x₀, u₀), ..., x_N - f(x_{N-1}, u_{N-1})) ∈ ℝ^(Nn)`. -/
noncomputable def constraintMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) : EuclideanSpace ℝ (Fin (N * n)) :=
  (blockSeqEquiv N n).symm fun k ↦ constraintBlock f k w

@[simp]
theorem blockAt_constraintMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (k : Fin N) (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    blockAt N n k (constraintMap f N w) = constraintBlock f k w := by
  simp [constraintMap]

/-- `C^r` smoothness of `constraintMap f N` on `constraintDomain 𝒪 N`. -/
theorem contDiffOn_constraintMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) :
    ContDiffOn ℝ r (constraintMap f N) (constraintDomain 𝒪 N) := by
  have hblk : ∀ k : Fin N, ContDiffOn ℝ r (constraintBlock f k) (constraintDomain 𝒪 N) := by
    intro k
    refine (trajectoryStateAt k.succ).contDiff.contDiffOn.sub ?_
    exact hf.comp (trajectoryStepPair k).contDiff.contDiffOn fun w hw ↦ hw k
  exact (blockSeqEquiv N n).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr hblk)

/-- `𝔅_N^+ = Ω_N ∩ Γ_N⁻¹({0})`: the finite-horizon behavior is the zero level set of `Γ_N`
inside `constraintDomain 𝒪 N`. -/
theorem augmentedBehavior_eq_constraintPreimage
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    augmentedBehavior f 𝒪 N = constraintDomain 𝒪 N ∩ (constraintMap f N) ⁻¹' {0} := by
  ext w
  simp only [mem_augmentedBehavior_iff, mem_inter_iff, mem_constraintDomain_iff, mem_preimage,
    mem_singleton_iff]
  constructor
  · intro hw
    refine ⟨fun k ↦ (hw k).1, ?_⟩
    apply (blockSeqEquiv N n).injective
    ext k j
    have hk := (hw k).2
    have hblk : blockAt N n k (constraintMap f N w) = 0 := by
      simp [constraintBlock_apply, hk]
    rw [blockAt_apply] at hblk
    simp [hblk]
  · rintro ⟨hwΩ, hzero⟩ k
    refine ⟨hwΩ k, ?_⟩
    have hblk := congrArg (blockAt N n k) hzero
    rw [blockAt_constraintMap, map_zero, constraintBlock_apply, sub_eq_zero] at hblk
    exact hblk

/-- Continuous linear embedding varying only the future states `(x₁, ..., x_N) ∈ ℝ^(Nn)` while
fixing `δx₀ = 0` and `δu = 0`. -/
noncomputable def futureStateEmbed (n m N : ℕ) :
    EuclideanSpace ℝ (Fin (N * n)) →L[ℝ] EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
  (behaviorSplitEquiv n m N).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + N * m)))
      (EuclideanSpace ℝ (Fin (N * n))))

@[simp]
theorem trajectoryInputAt_futureStateEmbed (n m N : ℕ) (k : Fin N)
    (y : EuclideanSpace ℝ (Fin (N * n))) :
    trajectoryInputAt k (futureStateEmbed n m N y) = 0 := by
  change trajectoryInputAt k ((behaviorSplitEquiv n m N).symm (0, y)) = 0
  rw [trajectoryInputAt_symm_behaviorSplitEquiv]
  exact map_zero _

@[simp]
theorem trajectoryStateAt_zero_futureStateEmbed (n m N : ℕ)
    (y : EuclideanSpace ℝ (Fin (N * n))) :
    trajectoryStateAt 0 (futureStateEmbed n m N y) = 0 := by
  change trajectoryStateAt 0 ((behaviorSplitEquiv n m N).symm (0, y)) = 0
  rw [trajectoryStateAt_zero_symm_behaviorSplitEquiv]
  exact map_zero _

@[simp]
theorem trajectoryStateAt_succ_futureStateEmbed (n m N : ℕ) (k : Fin N)
    (y : EuclideanSpace ℝ (Fin (N * n))) :
    trajectoryStateAt k.succ (futureStateEmbed n m N y) = blockAt N n k y := by
  change trajectoryStateAt k.succ ((behaviorSplitEquiv n m N).symm (0, y)) = _
  rw [trajectoryStateAt_succ_symm_behaviorSplitEquiv]

/-- Block evaluation of `fderiv ℝ (constraintMap f N) w` for `w ∈ constraintDomain 𝒪 N`. -/
theorem blockAt_fderiv_constraintMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} (hw : w ∈ constraintDomain 𝒪 N)
    (k : Fin N) (v : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    blockAt N n k (fderiv ℝ (constraintMap f N) w v) =
      trajectoryStateAt k.succ v -
        fderiv ℝ f (trajectoryStepPair k w) (trajectoryStepPair k v) := by
  have hfd_blk : ∀ j : Fin N, HasFDerivAt (constraintBlock f j)
      (trajectoryStateAt j.succ -
        (fderiv ℝ f (trajectoryStepPair j w)).comp (trajectoryStepPair j)) w := by
    intro j
    have hf_at : DifferentiableAt ℝ f (trajectoryStepPair j w) :=
      (hf.contDiffAt (h𝒪.mem_nhds (hw j))).differentiableAt one_ne_zero
    exact (trajectoryStateAt j.succ).hasFDerivAt.sub
      (hf_at.hasFDerivAt.comp w (trajectoryStepPair j).hasFDerivAt)
  have hpi : HasFDerivAt (fun x ↦ fun j : Fin N ↦ constraintBlock f j x)
      (ContinuousLinearMap.pi fun j ↦ trajectoryStateAt j.succ -
        (fderiv ℝ f (trajectoryStepPair j w)).comp (trajectoryStepPair j)) w :=
    hasFDerivAt_pi.mpr hfd_blk
  have hΓ : HasFDerivAt (constraintMap f N)
      ((blockSeqEquiv N n).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦ trajectoryStateAt j.succ -
          (fderiv ℝ f (trajectoryStepPair j w)).comp (trajectoryStepPair j))) w :=
    (blockSeqEquiv N n).symm.toContinuousLinearMap.hasFDerivAt.comp w hpi
  rw [hΓ.fderiv]
  change blockAt N n k ((blockSeqEquiv N n).symm _) = _
  rw [blockAt_symm_blockSeqEquiv]
  rfl

/-- Future-state Jacobian `∂Γ_N / ∂(x₁, ..., x_N) : ℝ^(Nn) →L[ℝ] ℝ^(Nn)`. -/
noncomputable def futureStateJacobian
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    EuclideanSpace ℝ (Fin (N * n)) →L[ℝ] EuclideanSpace ℝ (Fin (N * n)) :=
  (fderiv ℝ (constraintMap f N) w).comp (futureStateEmbed n m N)

private noncomputable def bidiagSolveStep
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
    (z : EuclideanSpace ℝ (Fin (N * n))) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | k + 1 =>
      if h : k < N then
        blockAt N n ⟨k, h⟩ z +
          fderiv ℝ f (trajectoryStepPair ⟨k, h⟩ w)
            ((stateInputEquiv n m).symm (bidiagSolveStep f N w z k, 0))
      else
        0

private lemma bidiagSolveStep_succ_of_lt
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
    (z : EuclideanSpace ℝ (Fin (N * n))) {k : ℕ} (hk : k < N) :
    bidiagSolveStep f N w z (k + 1) =
      blockAt N n ⟨k, hk⟩ z +
        fderiv ℝ f (trajectoryStepPair ⟨k, hk⟩ w)
          ((stateInputEquiv n m).symm (bidiagSolveStep f N w z k, 0)) := by
  conv_lhs => unfold bidiagSolveStep
  rw [dite_eq_left hk]

/-- **Nonsingularity of the block lower-bidiagonal Jacobian**:
at every `w ∈ constraintDomain 𝒪 N`, `futureStateJacobian f N w` is bijective. -/
theorem futureStateJacobian_bijective
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} (hw : w ∈ constraintDomain 𝒪 N) :
    Bijective (futureStateJacobian f N w) := by
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero (futureStateJacobian f N w)).mpr fun y hy ↦ ?_
    have hzero : ∀ (k : ℕ) (hk : k < N), blockAt N n ⟨k, hk⟩ y = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hblk := congrArg (blockAt N n ⟨0, hk⟩) hy
        rw [futureStateJacobian, ContinuousLinearMap.comp_apply,
          blockAt_fderiv_constraintMap h𝒪 hf hw, map_zero] at hblk
        have h0 : (⟨0, hk⟩ : Fin N).castSucc = 0 := rfl
        rw [trajectoryStateAt_succ_futureStateEmbed,
          trajectoryStepPair_apply ⟨0, hk⟩ (futureStateEmbed n m N y), h0,
          trajectoryStateAt_zero_futureStateEmbed, trajectoryInputAt_futureStateEmbed] at hblk
        have hlin0 : (stateInputEquiv n m).symm ((0 : EuclideanSpace ℝ (Fin n)),
            (0 : EuclideanSpace ℝ (Fin m))) = 0 := map_zero _
        rw [hlin0, map_zero, sub_zero] at hblk
        exact hblk
      | succ k ih =>
        intro hk1
        have hk : k < N := Nat.lt_of_succ_lt hk1
        have hblk := congrArg (blockAt N n ⟨k + 1, hk1⟩) hy
        rw [futureStateJacobian, ContinuousLinearMap.comp_apply,
          blockAt_fderiv_constraintMap h𝒪 hf hw, map_zero] at hblk
        have hcast : (⟨k + 1, hk1⟩ : Fin N).castSucc = (⟨k, hk⟩ : Fin N).succ := rfl
        rw [trajectoryStateAt_succ_futureStateEmbed,
          trajectoryStepPair_apply ⟨k + 1, hk1⟩ (futureStateEmbed n m N y), hcast,
          trajectoryStateAt_succ_futureStateEmbed, trajectoryInputAt_futureStateEmbed,
          ih hk] at hblk
        have hlin0 : (stateInputEquiv n m).symm ((0 : EuclideanSpace ℝ (Fin n)),
            (0 : EuclideanSpace ℝ (Fin m))) = 0 := map_zero _
        rw [hlin0, map_zero, sub_zero] at hblk
        exact hblk
    apply (blockSeqEquiv N n).injective
    ext k j
    have hk := hzero k.1 k.2
    rw [blockAt_apply] at hk
    simp [hk]
  · intro z
    let y : EuclideanSpace ℝ (Fin (N * n)) :=
      (blockSeqEquiv N n).symm fun k ↦ bidiagSolveStep f N w z (k.1 + 1)
    refine ⟨y, ?_⟩
    apply (blockSeqEquiv N n).injective
    ext k j
    have hstate_cast : trajectoryStateAt k.castSucc (futureStateEmbed n m N y) =
        bidiagSolveStep f N w z k.1 := by
      rcases k with ⟨k, hk⟩
      cases k with
      | zero =>
        have h0 : (⟨0, hk⟩ : Fin N).castSucc = 0 := rfl
        rw [h0, trajectoryStateAt_zero_futureStateEmbed]
        rfl
      | succ k' =>
        have hk' : k' < N := Nat.lt_of_succ_lt hk
        have hcast : (⟨k' + 1, hk⟩ : Fin N).castSucc = (⟨k', hk'⟩ : Fin N).succ := rfl
        rw [hcast, trajectoryStateAt_succ_futureStateEmbed]
        simp [y]
    have hblk : blockAt N n k (futureStateJacobian f N w y) = blockAt N n k z := by
      rw [futureStateJacobian, ContinuousLinearMap.comp_apply,
        blockAt_fderiv_constraintMap h𝒪 hf hw, trajectoryStateAt_succ_futureStateEmbed,
        trajectoryStepPair_apply k (futureStateEmbed n m N y), trajectoryInputAt_futureStateEmbed,
        hstate_cast]
      have hyk : blockAt N n k y = bidiagSolveStep f N w z (k.1 + 1) := by
        simp [y]
      rw [hyk, bidiagSolveStep_succ_of_lt f N w z k.2]
      simp
    rw [blockAt_apply, blockAt_apply] at hblk
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hblk

/-- Surjectivity of the full Fréchet derivative `DΓ_N(w)` at every `w ∈ constraintDomain 𝒪 N`. -/
theorem surjective_fderiv_constraintMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} (hw : w ∈ constraintDomain 𝒪 N) :
    Surjective (fderiv ℝ (constraintMap f N) w) :=
  fun z ↦ let ⟨y, hy⟩ := (futureStateJacobian_bijective h𝒪 hf hw).2 z
    ⟨futureStateEmbed n m N y, hy⟩

/-- `0` is a regular value of the restriction of `Γ_N` to the open submanifold
`Opens.mk (constraintDomain 𝒪 N) ...`. -/
theorem isRegularValue_constraintMap_zero
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪) (hf : ContDiffOn ℝ 1 f 𝒪)
    (N : ℕ) :
    let hOpen := isOpen_constraintDomain (m := m) h𝒪 N
    TauCeti.IsRegularValue
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * n)))
      (fun w : Opens.mk (constraintDomain (m := m) 𝒪 N) hOpen ↦ constraintMap f N w.1) 0 := by
  intro hOpen
  rw [TauCeti.isRegularValue_iff]
  intro w _
  rw [TauCeti.isRegularPoint_iff]
  change Surjective (mfderiv 𝓘(ℝ, _) 𝓘(ℝ, _)
    (constraintMap f N ∘
      (Subtype.val : Opens.mk (constraintDomain (m := m) 𝒪 N) hOpen → _)) w)
  have hcongr : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * n)))
      (constraintMap f N ∘
        (Subtype.val : Opens.mk (constraintDomain (m := m) 𝒪 N) hOpen → _)) w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N * n))) (constraintMap f N) w.1 := by
    ext v
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply v
  rw [hcongr, mfderiv_eq_fderiv]
  exact surjective_fderiv_constraintMap h𝒪 hf w.2

private theorem isEmbeddedSubmanifold_opens_subtypeVal_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {r : ℕ∞ω} {d : ℕ}
    {Z : Set (Opens.mk Ω hΩ)} (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d ((Subtype.val : Opens.mk Ω hΩ → E) '' Z) := by
  rw [Manifold.isEmbeddedSubmanifold_def]
  refine ⟨((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hZ).1, ?_⟩
  rintro _ ⟨y, hyZ, rfl⟩
  obtain ⟨e, hye, hslice, he, hesymm⟩ := ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hZ).2 y hyZ
  let F := (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)
  let U : Set E := Subtype.val '' e.source
  have hU_open : IsOpen U := hΩ.isOpenMap_subtype_val _ e.open_source
  let fTo : E → F := Subtype.val.extend (⇑e) 0
  let fInv : F → E := Subtype.val ∘ ⇑e.symm
  have hfTo_apply (z : Opens.mk Ω hΩ) : fTo z.1 = e z :=
    Subtype.val_injective.extend_apply (⇑e) 0 z
  have hfTo_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) r fTo U := by
    rintro x ⟨z, hz, rfl⟩
    exact ((he.contMDiffAt (e.open_source.mem_nhds hz)).extend_subtypeVal 0).contMDiffWithinAt
  have hfInv_cd : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) r fInv e.target :=
    contMDiff_subtype_val.comp_contMDiffOn hesymm
  let eAmb : OpenPartialHomeomorph E F :=
    { toFun := fTo
      invFun := fInv
      source := U
      target := e.target
      map_source' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hfTo_apply]
        exact e.map_source hz
      map_target' := fun p hp ↦ ⟨e.symm p, e.map_target hp, rfl⟩
      left_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        simp only [fInv, Function.comp_apply, hfTo_apply]
        exact congrArg Subtype.val (e.left_inv hz)
      right_inv' := fun p hp ↦ by
        simp only [fInv, Function.comp_apply, hfTo_apply]
        exact e.right_inv hp
      open_source := hU_open
      open_target := e.open_target
      continuousOn_toFun := hfTo_cd.continuousOn
      continuousOn_invFun := hfInv_cd.continuousOn }
  refine ⟨eAmb, ⟨y, hye, rfl⟩, ?_, hfTo_cd, hfInv_cd⟩
  refine TauCeti.isSliceChart_iff.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  change z.1 ∈ Subtype.val '' Z ↔
    fTo z.1 ∈ Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))
  rw [hfTo_apply, Subtype.val_injective.mem_set_image]
  exact hslice.mem_iff hz

/-- **Independent regular-level-set proof of the manifold theorem**:
applying the regular-value theorem to `Γ_N : Ω_N → ℝ^(Nn)` yields an independent verification
that `𝔅_N^+` is a `C^r` embedded submanifold of codimension `N * n` and dimension
`(N * m + (N + 1) * n) - N * n = n + N * m`. -/
theorem isEmbeddedSubmanifold_augmentedBehavior_of_regularValue
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hr : 1 ≤ r) (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) r (n + N * m)
      (augmentedBehavior f 𝒪 N) := by
  let hOpen := isOpen_constraintDomain (m := m) h𝒪 N
  let M := Opens.mk (constraintDomain (m := m) 𝒪 N) hOpen
  have hf1 : ContDiffOn ℝ 1 f 𝒪 := hf.of_le (by exact_mod_cast hr)
  let g : M → EuclideanSpace ℝ (Fin (N * n)) := fun w ↦ constraintMap f N w.1
  have hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N * n))) r g :=
    (contDiffOn_constraintMap hf N).contMDiffOn.comp_contMDiff contMDiff_subtype_val fun w ↦ w.2
  have hreg := isRegularValue_constraintMap_zero h𝒪 hf1 N
  have hmul : (N + 1) * n = N * n + n := Nat.succ_mul N n
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N * n))) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) := by
    simp only [finrank_euclideanSpace_fin]
    omega
  have hsubM := Manifold.isEmbeddedSubmanifold_preimage_regularValue hr hg
    (BoundarylessManifold.isInteriorPoint) hreg hdim
  have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) -
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (N * n))) = n + N * m := by
    simp only [finrank_euclideanSpace_fin]
    omega
  rw [hdim_eq] at hsubM
  have himg : (Subtype.val : M → _) '' (g ⁻¹' {0}) = augmentedBehavior f 𝒪 N := by
    rw [augmentedBehavior_eq_constraintPreimage]
    ext w
    simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists, mem_inter_iff, g]
    exact ⟨by rintro ⟨w', hw', h0, rfl⟩; exact ⟨hw', h0⟩, fun ⟨hw', h0⟩ ↦ ⟨w, hw', h0, rfl⟩⟩
  rw [← himg]
  exact isEmbeddedSubmanifold_opens_subtypeVal_image hOpen hsubM

end RegularLevelSet

end Papers.arxiv_2609_19079
