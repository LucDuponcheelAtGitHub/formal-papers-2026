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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Behavioral Notation, Rollout Domain, and Smoothness for Nonlinear Discrete-Time Systems

This module formalizes Sections 2, 3.1, and 3.2 of Arda Bayer's
*Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I: Existence,
Smoothness, and Intrinsic Dimension* (`arXiv:2609.19079`):

1. **Stacked finite-horizon and free-coordinate Euclidean spaces**: canonical continuous linear
   equivalences identifying `EuclideanSpace ℝ (Fin (k * d))` with `Fin k → EuclideanSpace ℝ (Fin d)`
   (`Papers.arxiv_2609_19079.blockSeqEquiv`), packing/unpacking `(x, u) ∈ ℝ^n × ℝ^m` into
   `ℝ^(n + m)` (`Papers.arxiv_2609_19079.stateInputEquiv`), extracting/packing stacked
   finite-horizon trajectories `w = col(u, x) ∈ ℝ^(N * m + (N + 1) * n)` and free coordinates
   `q = col(x₀, u) ∈ ℝ^(n + N * m)`, and splitting `w ↔ (q, col(x₁, ..., x_N))`
   (`Papers.arxiv_2609_19079.behaviorSplitEquiv`).
2. **Infinite-horizon and terminal-state-augmented `N`-step behavior**:
   `infiniteBehavior` and `augmentedBehavior`, together with horizon truncation
   (`Papers.arxiv_2609_19079.restrictBehavior_mem_augmentedBehavior`) and whole-space extension
   (`Papers.arxiv_2609_19079.exists_infiniteBehavior_of_mem_augmentedBehavior_univ`).
3. **Rollout recursion, intermediate admissible sets, and openness/smoothness**:
   `Papers.arxiv_2609_19079.rolloutState`, `Papers.arxiv_2609_19079.admissibleStage`,
   `Papers.arxiv_2609_19079.rolloutDomain`, `Papers.arxiv_2609_19079.futureRollout`, and
   `Papers.arxiv_2609_19079.rolloutMap`, proving openness of `rolloutDomain` and `C^r` smoothness
   of every rollout state map, `rolloutMap` injectivity with
   explicit left inverse `freeCoordProj`, and the image identities `im(Φ_N) = 𝔅_N^+` and
   `behaviorSplitEquiv '' 𝔅_N^+ = {(q, G_N(q)) | q ∈ 𝒟_N}`.

## Main declarations

- `Papers.arxiv_2609_19079.blockSeqEquiv`, `Papers.arxiv_2609_19079.stateInputEquiv`,
  `Papers.arxiv_2609_19079.signalEquiv`, `Papers.arxiv_2609_19079.trajectorySplitEquiv`,
  `Papers.arxiv_2609_19079.freeCoordEquiv`, `Papers.arxiv_2609_19079.behaviorSplitEquiv`.
- `Papers.arxiv_2609_19079.trajectoryInputs`, `Papers.arxiv_2609_19079.trajectoryStates`,
  `Papers.arxiv_2609_19079.trajectoryInputAt`, `Papers.arxiv_2609_19079.trajectoryStateAt`,
  `Papers.arxiv_2609_19079.trajectoryStepPair`, `Papers.arxiv_2609_19079.freeInitState`,
  `Papers.arxiv_2609_19079.freeInputSeq`, `Papers.arxiv_2609_19079.freeInputAt`.
- `Papers.arxiv_2609_19079.infiniteBehavior`, `Papers.arxiv_2609_19079.augmentedBehavior`,
  `Papers.arxiv_2609_19079.restrictBehavior`,
  `Papers.arxiv_2609_19079.restrictBehavior_mem_augmentedBehavior`,
  `Papers.arxiv_2609_19079.exists_infiniteBehavior_of_mem_augmentedBehavior_univ`.
- `Papers.arxiv_2609_19079.rolloutState`, `Papers.arxiv_2609_19079.admissibleStage`,
  `Papers.arxiv_2609_19079.rolloutDomain`, `Papers.arxiv_2609_19079.futureRollout`,
  `Papers.arxiv_2609_19079.rolloutMap`, `Papers.arxiv_2609_19079.isOpen_rolloutDomain`,
  `Papers.arxiv_2609_19079.contDiffOn_rolloutState`,
  `Papers.arxiv_2609_19079.contDiffOn_futureRollout`,
  `Papers.arxiv_2609_19079.contDiffOn_rolloutMap`,
  `Papers.arxiv_2609_19079.rolloutMap_injective`,
  `Papers.arxiv_2609_19079.image_rolloutMap_eq_augmentedBehavior`,
  `Papers.arxiv_2609_19079.image_behaviorSplitEquiv_augmentedBehavior`.

## Source correspondence

- `part1.tex` (`arXiv:2609.19079`):
  - Section 2: `infiniteBehavior`, `augmentedBehavior`,
    `restrictBehavior_mem_augmentedBehavior`.
  - Section 3.1:
    open domain `𝒪 ⊆ ℝ^(n + m)` and `ContDiffOn ℝ r f 𝒪`.
  - Section 3.2: `rolloutState`, `admissibleStage`, `rolloutDomain`,
    `isOpen_rolloutDomain`, `contDiffOn_rolloutState`.
  - Section 3.3 setup: `futureRollout`, `rolloutMap`,
    `image_rolloutMap_eq_augmentedBehavior`, `behaviorSplitEquiv_rolloutMap`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology WithLp
open scoped ContDiff

namespace Papers.arxiv_2609_19079

/-! ### 1. Canonical Euclidean Coordinate Splitting and Packing Equivalences -/

section CoordinateEquivs

/-- Canonical continuous linear equivalence identifying a stacked vector
`EuclideanSpace ℝ (Fin (k * d))` with the `k`-tuple of blocks `Fin k → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def blockSeqEquiv (k d : ℕ) :
    EuclideanSpace ℝ (Fin (k * d)) ≃L[ℝ] (Fin k → EuclideanSpace ℝ (Fin d)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i ↦ WithLp.toLp 2 fun j ↦ v (finProdFinEquiv (i, j))
      invFun := fun f ↦ WithLp.toLp 2 fun idx ↦
        f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      left_inv := fun v ↦ by
        ext idx
        exact congrArg v.ofLp (finProdFinEquiv.apply_symm_apply idx)
      right_inv := fun f ↦ by
        ext i j
        change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
        rw [finProdFinEquiv.symm_apply_apply]
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }

@[simp]
theorem blockSeqEquiv_apply (k d : ℕ) (v : EuclideanSpace ℝ (Fin (k * d))) (i : Fin k) (j : Fin d) :
    blockSeqEquiv k d v i j = v (finProdFinEquiv (i, j)) := by rfl

@[simp]
theorem blockSeqEquiv_symm_apply (k d : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin d))
    (i : Fin k) (j : Fin d) :
    (blockSeqEquiv k d).symm f (finProdFinEquiv (i, j)) = f i j := by
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
  rw [Equiv.symm_apply_apply]

/-- Projection extracting the `i`-th block `EuclideanSpace ℝ (Fin d)` from
`EuclideanSpace ℝ (Fin (k * d))`. -/
noncomputable def blockAt (k d : ℕ) (i : Fin k) :
    EuclideanSpace ℝ (Fin (k * d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) i).comp
    (blockSeqEquiv k d).toContinuousLinearMap

theorem blockAt_apply (k d : ℕ) (i : Fin k) (v : EuclideanSpace ℝ (Fin (k * d))) :
    blockAt k d i v = blockSeqEquiv k d v i := by rfl

@[simp]
theorem blockAt_symm_blockSeqEquiv (k d : ℕ) (i : Fin k) (f : Fin k → EuclideanSpace ℝ (Fin d)) :
    blockAt k d i ((blockSeqEquiv k d).symm f) = f i := by
  ext j
  simp [blockAt_apply]

/-- Canonical continuous linear equivalence splitting `ℝ^(n + m)` into state-input pairs
`ℝ^n × ℝ^m`. -/
noncomputable def stateInputEquiv (n m : ℕ) :
    EuclideanSpace ℝ (Fin (n + m)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.finAddEquivProd

/-- Defining formula for `Papers.arxiv_2609_19079.stateInputEquiv`. -/
theorem stateInputEquiv_def (n m : ℕ) :
    stateInputEquiv n m = EuclideanSpace.finAddEquivProd := by rfl

@[simp]
theorem stateInputEquiv_symm_fst_castAdd {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (stateInputEquiv n m).symm (x, u) (Fin.castAdd m i) = x i := by
  simp [stateInputEquiv]

@[simp]
theorem stateInputEquiv_symm_snd_natAdd {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (stateInputEquiv n m).symm (x, u) (Fin.natAdd n j) = u j := by
  simp [stateInputEquiv]

@[simp]
theorem stateInputEquiv_fst_apply {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) (i : Fin n) :
    (stateInputEquiv n m z).1 i = z (Fin.castAdd m i) := by
  simp [stateInputEquiv]

@[simp]
theorem stateInputEquiv_snd_apply {n m : ℕ} (z : EuclideanSpace ℝ (Fin (n + m))) (j : Fin m) :
    (stateInputEquiv n m z).2 j = z (Fin.natAdd n j) := by
  simp [stateInputEquiv]

/-- Canonical continuous linear equivalence splitting the behavioral signal `ℝ^(m + n)` into
input-state pairs `ℝ^m × ℝ^n` (`w(t) = col(u(t), x(t))`). -/
noncomputable def signalEquiv (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.finAddEquivProd

@[simp]
theorem signalEquiv_fst_apply {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) (i : Fin m) :
    (signalEquiv m n w).1 i = w (Fin.castAdd n i) := by
  simp [signalEquiv]

@[simp]
theorem signalEquiv_snd_apply {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) (j : Fin n) :
    (signalEquiv m n w).2 j = w (Fin.natAdd m j) := by
  simp [signalEquiv]

@[simp]
theorem signalEquiv_symm_fst_castAdd {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (signalEquiv m n).symm (u, x) (Fin.castAdd n i) = u i := by
  simp [signalEquiv]

@[simp]
theorem signalEquiv_symm_snd_natAdd {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (signalEquiv m n).symm (u, x) (Fin.natAdd m j) = x j := by
  simp [signalEquiv]

/-- Continuous linear equivalence splitting `ℝ^(Nm + (N + 1)n)` into `(u, x)`. -/
noncomputable def trajectorySplitEquiv (m n N : ℕ) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (N * m)) × EuclideanSpace ℝ (Fin ((N + 1) * n)) :=
  EuclideanSpace.finAddEquivProd

/-- Extract the stacked input sequence `u = col(u₀, ..., u_{N-1}) ∈ ℝ^(Nm)` from `w`. -/
noncomputable def trajectoryInputs {m n N : ℕ} :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) →L[ℝ] EuclideanSpace ℝ (Fin (N * m)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (trajectorySplitEquiv m n N).toContinuousLinearMap

/-- Extract the stacked state sequence `x = col(x₀, ..., x_N) ∈ ℝ^((N + 1)n)` from `w`. -/
noncomputable def trajectoryStates {m n N : ℕ} :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) →L[ℝ] EuclideanSpace ℝ (Fin ((N + 1) * n)) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (trajectorySplitEquiv m n N).toContinuousLinearMap

/-- Extract the `k`-th input `u_k ∈ ℝ^m` (`k : Fin N`) from a trajectory vector `w`. -/
noncomputable def trajectoryInputAt {m n N : ℕ} (k : Fin N) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (blockAt N m k).comp trajectoryInputs

/-- Extract the `k`-th state `x_k ∈ ℝ^n` (`k : Fin (N + 1)`) from a trajectory vector `w`. -/
noncomputable def trajectoryStateAt {m n N : ℕ} (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (blockAt (N + 1) n k).comp trajectoryStates

/-- Extract the `k`-th state-input pair `col(x_k, u_k) ∈ ℝ^(n + m)` (`k : Fin N`) from `w`. -/
noncomputable def trajectoryStepPair {n m N : ℕ} (k : Fin N) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
  (stateInputEquiv n m).symm.toContinuousLinearMap.comp
    ((trajectoryStateAt k.castSucc).prod (trajectoryInputAt k))

theorem trajectoryInputs_apply {m n N : ℕ} (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    trajectoryInputs w = (trajectorySplitEquiv m n N w).1 := by rfl

theorem trajectoryStates_apply {m n N : ℕ} (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    trajectoryStates w = (trajectorySplitEquiv m n N w).2 := by rfl

theorem trajectoryStateAt_apply {m n N : ℕ} (k : Fin (N + 1))
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    trajectoryStateAt k w = blockAt (N + 1) n k (trajectoryStates w) := by rfl

@[simp]
theorem trajectoryInputs_symm_split {m n N : ℕ} (u : EuclideanSpace ℝ (Fin (N * m)))
    (x : EuclideanSpace ℝ (Fin ((N + 1) * n))) :
    trajectoryInputs ((trajectorySplitEquiv m n N).symm (u, x)) = u := by
  simp [trajectoryInputs_apply]

@[simp]
theorem trajectoryStates_symm_split {m n N : ℕ} (u : EuclideanSpace ℝ (Fin (N * m)))
    (x : EuclideanSpace ℝ (Fin ((N + 1) * n))) :
    trajectoryStates ((trajectorySplitEquiv m n N).symm (u, x)) = x := by
  simp [trajectoryStates_apply]

@[simp]
theorem trajectoryStepPair_apply {n m N : ℕ} (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    trajectoryStepPair k w =
      (stateInputEquiv n m).symm (trajectoryStateAt k.castSucc w, trajectoryInputAt k w) := by
  rfl

/-- Two stacked finite-horizon trajectory vectors coincide if and only if they have the same
stacked input sequence and matching state blocks at every step `0 ≤ k ≤ N`. -/
theorem eq_of_trajectoryInputs_eq_of_trajectoryStateAt_eq {m n N : ℕ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hu : trajectoryInputs w₁ = trajectoryInputs w₂)
    (hx : ∀ k : Fin (N + 1), trajectoryStateAt k w₁ = trajectoryStateAt k w₂) :
    w₁ = w₂ := by
  apply (trajectorySplitEquiv m n N).injective
  refine Prod.ext hu ?_
  apply (blockSeqEquiv (N + 1) n).injective
  ext k j
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hx k)

/-- Continuous linear equivalence splitting free coordinates `q ∈ ℝ^(n + Nm)` into `(x₀, u)`. -/
noncomputable def freeCoordEquiv (n m N : ℕ) :
    EuclideanSpace ℝ (Fin (n + N * m)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (N * m)) :=
  EuclideanSpace.finAddEquivProd

/-- Extract the initial state `x₀ ∈ ℝ^n` from free coordinates `q ∈ ℝ^(n + Nm)`. -/
noncomputable def freeInitState {n m N : ℕ} :
    EuclideanSpace ℝ (Fin (n + N * m)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (freeCoordEquiv n m N).toContinuousLinearMap

/-- Extract the stacked input sequence `u ∈ ℝ^(Nm)` from free coordinates `q ∈ ℝ^(n + Nm)`. -/
noncomputable def freeInputSeq {n m N : ℕ} :
    EuclideanSpace ℝ (Fin (n + N * m)) →L[ℝ] EuclideanSpace ℝ (Fin (N * m)) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (freeCoordEquiv n m N).toContinuousLinearMap

/-- Extract the `k`-th input `u_k ∈ ℝ^m` (`k : Fin N`) from free coordinates `q ∈ ℝ^(n + Nm)`. -/
noncomputable def freeInputAt {n m N : ℕ} (k : Fin N) :
    EuclideanSpace ℝ (Fin (n + N * m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (blockAt N m k).comp freeInputSeq

theorem freeInitState_apply {n m N : ℕ} (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    freeInitState q = (freeCoordEquiv n m N q).1 := by rfl

theorem freeInputSeq_apply {n m N : ℕ} (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    freeInputSeq q = (freeCoordEquiv n m N q).2 := by rfl

@[simp]
theorem freeInitState_symm {n m N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (N * m))) :
    freeInitState ((freeCoordEquiv n m N).symm (x₀, u)) = x₀ := by
  simp [freeInitState_apply]

@[simp]
theorem freeInputSeq_symm {n m N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (N * m))) :
    freeInputSeq ((freeCoordEquiv n m N).symm (x₀, u)) = u := by
  simp [freeInputSeq_apply]

@[simp]
theorem freeInputAt_symm {n m N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (N * m))) (k : Fin N) :
    freeInputAt k ((freeCoordEquiv n m N).symm (x₀, u)) = blockAt N m k u := by
  simp [freeInputAt]

/-- Splitting the state vector `col(x₀, x₁, ..., x_N) ∈ ℝ^((N + 1)n)` into
`(x₀, col(x₁, ..., x_N))`. -/
noncomputable def stateSeqSplitEquiv (n N : ℕ) :
    EuclideanSpace ℝ (Fin ((N + 1) * n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (N * n)) :=
  let hdim : n + N * n = (N + 1) * n := by ring
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).symm.toContinuousLinearEquiv.trans
    EuclideanSpace.finAddEquivProd

@[simp]
theorem stateSeqSplitEquiv_fst {n N : ℕ} (x : EuclideanSpace ℝ (Fin ((N + 1) * n))) :
    (stateSeqSplitEquiv n N x).1 = blockAt (N + 1) n 0 x := by
  ext j
  change x.ofLp (Fin.cast (by ring : n + N * n = (N + 1) * n) (Fin.castAdd (N * n) j)) =
    x.ofLp (finProdFinEquiv (0, j))
  exact congrArg x.ofLp (Fin.ext (by simp))

@[simp]
theorem stateSeqSplitEquiv_snd_blockAt {n N : ℕ} (x : EuclideanSpace ℝ (Fin ((N + 1) * n)))
    (k : Fin N) :
    blockAt N n k (stateSeqSplitEquiv n N x).2 = blockAt (N + 1) n k.succ x := by
  ext j
  change x.ofLp (Fin.cast (by ring : n + N * n = (N + 1) * n)
      (Fin.natAdd n (finProdFinEquiv (k, j)))) =
    x.ofLp (finProdFinEquiv (k.succ, j))
  refine congrArg x.ofLp (Fin.ext ?_)
  change n + (j.1 + n * k.1) = j.1 + n * (k.1 + 1)
  ring

@[simp]
theorem stateSeqSplitEquiv_symm_blockAt_zero {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (N * n))) :
    blockAt (N + 1) n 0 ((stateSeqSplitEquiv n N).symm (x₀, y)) = x₀ := by
  have h := stateSeqSplitEquiv_fst ((stateSeqSplitEquiv n N).symm (x₀, y))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

@[simp]
theorem stateSeqSplitEquiv_symm_blockAt_succ {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (N * n))) (k : Fin N) :
    blockAt (N + 1) n k.succ ((stateSeqSplitEquiv n N).symm (x₀, y)) = blockAt N n k y := by
  have h := stateSeqSplitEquiv_snd_blockAt ((stateSeqSplitEquiv n N).symm (x₀, y)) k
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Canonical coordinate permutation equivalence identifying `ℝ^(Nm + (N + 1)n)` with
`ℝ^(n + Nm) × ℝ^(Nn)`, splitting `w = col(u, x₀, x₁, ..., x_N)` into `(q, col(x₁, ..., x_N))`
where `q = col(x₀, u)`. -/
noncomputable def behaviorSplitEquiv (n m N : ℕ) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + N * m)) × EuclideanSpace ℝ (Fin (N * n)) :=
  let reorder :
      (EuclideanSpace ℝ (Fin (N * m)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (N * n)))) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin (n + N * m)) × EuclideanSpace ℝ (Fin (N * n))) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ ((freeCoordEquiv n m N).symm (p.2.1, p.1), p.2.2)
        invFun := fun qy ↦ (freeInputSeq qy.1, (freeInitState qy.1, qy.2))
        left_inv := fun ⟨u, x₀, y⟩ ↦ by simp
        right_inv := fun ⟨q, y⟩ ↦ by
          ext1
          · apply (freeCoordEquiv n m N).injective
            simp [freeInitState_apply, freeInputSeq_apply]
          · rfl
        map_add' := fun p₁ p₂ ↦ by
          ext1
          · apply (freeCoordEquiv n m N).injective
            simp [map_add]
          · rfl
        map_smul' := fun c p ↦ by
          ext1
          · apply (freeCoordEquiv n m N).injective
            simp [map_smul]
          · rfl }
  (trajectorySplitEquiv m n N).trans <|
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr (stateSeqSplitEquiv n N)).trans reorder

theorem behaviorSplitEquiv_apply (n m N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    behaviorSplitEquiv n m N w =
      ((freeCoordEquiv n m N).symm
        ((stateSeqSplitEquiv n N (trajectoryStates w)).1, trajectoryInputs w),
        (stateSeqSplitEquiv n N (trajectoryStates w)).2) := by rfl

theorem behaviorSplitEquiv_symm_apply (n m N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) (y : EuclideanSpace ℝ (Fin (N * n))) :
    (behaviorSplitEquiv n m N).symm (q, y) =
      (trajectorySplitEquiv m n N).symm
        (freeInputSeq q, (stateSeqSplitEquiv n N).symm (freeInitState q, y)) := by rfl

@[simp]
theorem freeInitState_behaviorSplitEquiv {n m N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    freeInitState (behaviorSplitEquiv n m N w).1 = trajectoryStateAt 0 w := by
  rw [behaviorSplitEquiv_apply]
  simp [trajectoryStateAt]

@[simp]
theorem freeInputSeq_behaviorSplitEquiv {n m N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    freeInputSeq (behaviorSplitEquiv n m N w).1 = trajectoryInputs w := by
  rw [behaviorSplitEquiv_apply]
  simp

@[simp]
theorem freeInputAt_behaviorSplitEquiv {n m N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N) :
    freeInputAt k (behaviorSplitEquiv n m N w).1 = trajectoryInputAt k w := by
  rw [freeInputAt, ContinuousLinearMap.comp_apply, freeInputSeq_behaviorSplitEquiv]
  rfl

@[simp]
theorem blockAt_snd_behaviorSplitEquiv {n m N : ℕ}
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) (k : Fin N) :
    blockAt N n k (behaviorSplitEquiv n m N w).2 = trajectoryStateAt k.succ w := by
  rw [behaviorSplitEquiv_apply]
  simp [trajectoryStateAt]

@[simp]
theorem trajectoryInputs_symm_behaviorSplitEquiv {n m N : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + N * m))) (y : EuclideanSpace ℝ (Fin (N * n))) :
    trajectoryInputs ((behaviorSplitEquiv n m N).symm (q, y)) = freeInputSeq q := by
  rw [behaviorSplitEquiv_symm_apply]
  simp

@[simp]
theorem trajectoryInputAt_symm_behaviorSplitEquiv {n m N : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + N * m))) (y : EuclideanSpace ℝ (Fin (N * n))) (k : Fin N) :
    trajectoryInputAt k ((behaviorSplitEquiv n m N).symm (q, y)) = freeInputAt k q := by
  rw [trajectoryInputAt, ContinuousLinearMap.comp_apply, trajectoryInputs_symm_behaviorSplitEquiv]
  rfl

@[simp]
theorem trajectoryStateAt_zero_symm_behaviorSplitEquiv {n m N : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + N * m))) (y : EuclideanSpace ℝ (Fin (N * n))) :
    trajectoryStateAt 0 ((behaviorSplitEquiv n m N).symm (q, y)) = freeInitState q := by
  rw [behaviorSplitEquiv_symm_apply]
  simp [trajectoryStateAt]

@[simp]
theorem trajectoryStateAt_succ_symm_behaviorSplitEquiv {n m N : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + N * m))) (y : EuclideanSpace ℝ (Fin (N * n))) (k : Fin N) :
    trajectoryStateAt k.succ ((behaviorSplitEquiv n m N).symm (q, y)) = blockAt N n k y := by
  rw [behaviorSplitEquiv_symm_apply]
  simp [trajectoryStateAt]

end CoordinateEquivs

/-! ### 2. Behavioral System and Terminal-State-Augmented Finite-Horizon Behavior -/

section BehavioralDefs

variable {n m : ℕ}

/-- Full infinite-horizon discrete-time behavior `𝔅 ⊆ (ℝ^(m + n))^ℕ` of the deterministic
nonlinear system `x(t + 1) = f(x(t), u(t))` on domain `𝒪 ⊆ ℝ^(n + m)`, with signal
`w(t) = col(u(t), x(t))`. -/
def infiniteBehavior
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    Set (ℕ → EuclideanSpace ℝ (Fin (m + n))) :=
  {w | ∀ t : ℕ,
    (stateInputEquiv n m).symm ((signalEquiv m n (w t)).2, (signalEquiv m n (w t)).1) ∈ 𝒪 ∧
      (signalEquiv m n (w (t + 1))).2 =
        f ((stateInputEquiv n m).symm ((signalEquiv m n (w t)).2, (signalEquiv m n (w t)).1))}

/-- Membership characterization for `Papers.arxiv_2609_19079.infiniteBehavior`. -/
@[simp, grind =]
theorem mem_infiniteBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {w : ℕ → EuclideanSpace ℝ (Fin (m + n))} :
    w ∈ infiniteBehavior f 𝒪 ↔
      ∀ t : ℕ,
        (stateInputEquiv n m).symm ((signalEquiv m n (w t)).2, (signalEquiv m n (w t)).1) ∈ 𝒪 ∧
          (signalEquiv m n (w (t + 1))).2 =
            f ((stateInputEquiv n m).symm
              ((signalEquiv m n (w t)).2, (signalEquiv m n (w t)).1)) :=
  Iff.rfl

/-- Terminal-state-augmented `N`-step state-input behavior `𝔅_N^+ ⊆ ℝ^(Nm + (N + 1)n)` of
`x_{k+1} = f(x_k, u_k)` on domain `𝒪 ⊆ ℝ^(n + m)`. -/
def augmentedBehavior
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :=
  {w | ∀ k : Fin N, trajectoryStepPair k w ∈ 𝒪 ∧
    trajectoryStateAt k.succ w = f (trajectoryStepPair k w)}

/-- Defining equality for `Papers.arxiv_2609_19079.augmentedBehavior`. -/
theorem augmentedBehavior_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    augmentedBehavior f 𝒪 N =
      {w | ∀ k : Fin N, trajectoryStepPair k w ∈ 𝒪 ∧
        trajectoryStateAt k.succ w = f (trajectoryStepPair k w)} := by rfl

/-- Membership characterization for `Papers.arxiv_2609_19079.augmentedBehavior`. -/
@[simp, grind =]
theorem mem_augmentedBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))} :
    w ∈ augmentedBehavior f 𝒪 N ↔
      ∀ k : Fin N, trajectoryStepPair k w ∈ 𝒪 ∧
        trajectoryStateAt k.succ w = f (trajectoryStepPair k w) :=
  Iff.rfl

/-- Truncation of an infinite-horizon trajectory `w : ℕ → ℝ^(m + n)` to the terminal-state-augmented
finite-horizon vector `col(u₀, ..., u_{N-1}, x₀, ..., x_N) ∈ ℝ^(Nm + (N + 1)n)`. -/
noncomputable def restrictBehavior (N : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
  (trajectorySplitEquiv m n N).symm
    ((blockSeqEquiv N m).symm fun k ↦ (signalEquiv m n (w k.1)).1,
      (blockSeqEquiv (N + 1) n).symm fun k ↦ (signalEquiv m n (w k.1)).2)

@[simp]
theorem trajectoryInputAt_restrictBehavior (N : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin (m + n))) (k : Fin N) :
    trajectoryInputAt k (restrictBehavior N w) = (signalEquiv m n (w k.1)).1 := by
  simp [restrictBehavior, trajectoryInputAt]

@[simp]
theorem trajectoryStateAt_restrictBehavior (N : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin (m + n))) (k : Fin (N + 1)) :
    trajectoryStateAt k (restrictBehavior N w) = (signalEquiv m n (w k.1)).2 := by
  simp [restrictBehavior, trajectoryStateAt]

/-- Truncating any infinite-horizon trajectory in `infiniteBehavior f 𝒪` yields a point of the
terminal-state-augmented finite-horizon behavior `augmentedBehavior f 𝒪 N`. -/
theorem restrictBehavior_mem_augmentedBehavior
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (N : ℕ)
    {w : ℕ → EuclideanSpace ℝ (Fin (m + n))} (hw : w ∈ infiniteBehavior f 𝒪) :
    restrictBehavior N w ∈ augmentedBehavior f 𝒪 N := by
  intro k
  simpa only [trajectoryStepPair_apply, trajectoryStateAt_restrictBehavior,
    trajectoryInputAt_restrictBehavior, Fin.val_castSucc, Fin.val_succ] using hw k.1

/-- For globally defined dynamics (`𝒪 = Set.univ`), every finite-horizon trajectory in
`augmentedBehavior f Set.univ N` is the horizon truncation of an infinite-horizon trajectory in
`infiniteBehavior f Set.univ`. -/
theorem exists_infiniteBehavior_of_mem_augmentedBehavior_univ
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f univ N) :
    ∃ wInf ∈ infiniteBehavior f univ, restrictBehavior N wInf = w := by
  let xTail : ℕ → EuclideanSpace ℝ (Fin n) := Nat.rec
    (trajectoryStateAt ⟨N, Nat.lt_succ_self N⟩ w)
    fun _ xPrev ↦ f ((stateInputEquiv n m).symm (xPrev, 0))
  let wInf : ℕ → EuclideanSpace ℝ (Fin (m + n)) := fun t ↦
    if h : t < N then
      (signalEquiv m n).symm (trajectoryInputAt ⟨t, h⟩ w, trajectoryStateAt ⟨t, by omega⟩ w)
    else
      (signalEquiv m n).symm (0, xTail (t - N))
  have hxTail_zero : xTail 0 = trajectoryStateAt ⟨N, Nat.lt_succ_self N⟩ w := rfl
  have hx_eq : ∀ (t : ℕ) (ht : t ≤ N),
      (signalEquiv m n (wInf t)).2 = trajectoryStateAt ⟨t, Nat.lt_succ_of_le ht⟩ w := by
    intro t ht
    by_cases hlt : t < N
    · dsimp only [wInf]
      rw [dite_eq_left hlt, ContinuousLinearEquiv.apply_symm_apply]
    · have hteq : t = N := by omega
      subst t
      dsimp only [wInf]
      rw [dite_eq_right (Nat.lt_irrefl N), ContinuousLinearEquiv.apply_symm_apply, Nat.sub_self,
        hxTail_zero]
  refine ⟨wInf, ?_, ?_⟩
  · intro t
    refine ⟨mem_univ _, ?_⟩
    by_cases hlt : t < N
    · have hlt1 : t + 1 ≤ N := hlt
      have hsucc_eq : (signalEquiv m n (wInf (t + 1))).2 =
          trajectoryStateAt ⟨t + 1, Nat.succ_lt_succ hlt⟩ w :=
        hx_eq (t + 1) hlt1
      have hcurr_x : (signalEquiv m n (wInf t)).2 = trajectoryStateAt ⟨t, by omega⟩ w := by
        dsimp only [wInf]
        rw [dite_eq_left hlt, ContinuousLinearEquiv.apply_symm_apply]
      have hcurr_u : (signalEquiv m n (wInf t)).1 = trajectoryInputAt ⟨t, hlt⟩ w := by
        dsimp only [wInf]
        rw [dite_eq_left hlt, ContinuousLinearEquiv.apply_symm_apply]
      rw [hsucc_eq, hcurr_x, hcurr_u]
      exact (hw ⟨t, hlt⟩).2
    · have hnot1 : ¬ t + 1 < N := by omega
      have hsub1 : t + 1 - N = (t - N) + 1 := by omega
      dsimp only [wInf]
      rw [dite_eq_right hlt, dite_eq_right hnot1, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      change xTail (t + 1 - N) = f ((stateInputEquiv n m).symm (xTail (t - N), 0))
      rw [hsub1]
  · refine eq_of_trajectoryInputs_eq_of_trajectoryStateAt_eq ?_ ?_
    · apply (blockSeqEquiv N m).injective
      ext k j
      change trajectoryInputAt k (restrictBehavior N wInf) j = trajectoryInputAt k w j
      rw [trajectoryInputAt_restrictBehavior]
      dsimp only [wInf]
      rw [dite_eq_left k.2, ContinuousLinearEquiv.apply_symm_apply]
    · intro k
      have hle : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
      have hk := hx_eq k.1 hle
      simpa [trajectoryStateAt_restrictBehavior] using hk

end BehavioralDefs

/-! ### 3. Rollout Recursion, Intermediate Admissible Sets, and Smoothness -/

section RolloutTheory

variable {n m : ℕ}

/-- Recursive state rollout `x_k(q) ∈ ℝ^n` for `k = 0, ..., N` starting from free coordinates
`q = col(x₀, u₀, ..., u_{N-1}) ∈ ℝ^(n + Nm)` (returning `0` for indices `k > N`). -/
noncomputable def rolloutState
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin (n + N * m)) → EuclideanSpace ℝ (Fin n)
  | 0 => freeInitState
  | k + 1 =>
      if h : k < N then
        fun q ↦ f ((stateInputEquiv n m).symm (rolloutState f N k q, freeInputAt ⟨k, h⟩ q))
      else
        fun _ ↦ 0

@[simp]
theorem rolloutState_zero
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    rolloutState f N 0 q = freeInitState q := by rfl

@[simp]
theorem rolloutState_succ_of_lt
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    {k : ℕ} (hk : k < N) (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    rolloutState f N (k + 1) q =
      f ((stateInputEquiv n m).symm (rolloutState f N k q, freeInputAt ⟨k, hk⟩ q)) := by
  conv_lhs => unfold rolloutState
  rw [dite_eq_left hk]

/-- The step-`k` evaluation map `Ψ_k(q) := col(x_k(q), u_k) ∈ ℝ^(n + m)` for `k : Fin N`. -/
noncomputable def rolloutStepInput
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (k : Fin N) (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  (stateInputEquiv n m).symm (rolloutState f N k.1 q, freeInputAt k q)

@[simp]
theorem rolloutStepInput_apply
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (k : Fin N) (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    rolloutStepInput f N k q =
      (stateInputEquiv n m).symm (rolloutState f N k.1 q, freeInputAt k q) := by rfl

/-- Intermediate admissible parameter domain `𝒜_k ⊆ ℝ^(n + Nm)` on which the first `k`
transitions of the rollout lie in `𝒪`. -/
noncomputable def admissibleStage
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    ℕ → Set (EuclideanSpace ℝ (Fin (n + N * m)))
  | 0 => univ
  | k + 1 =>
      if h : k < N then
        admissibleStage f 𝒪 N k ∩ rolloutStepInput f N ⟨k, h⟩ ⁻¹' 𝒪
      else
        ∅

@[simp]
theorem admissibleStage_zero
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    admissibleStage f 𝒪 N 0 = univ := by rfl

@[simp]
theorem admissibleStage_succ_of_lt
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) {k : ℕ} (hk : k < N) :
    admissibleStage f 𝒪 N (k + 1) =
      admissibleStage f 𝒪 N k ∩ rolloutStepInput f N ⟨k, hk⟩ ⁻¹' 𝒪 := by
  change (if h : k < N then _ else _) = _
  rw [dite_eq_left hk]

theorem mem_admissibleStage_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N k : ℕ} (hk : k ≤ N)
    {q : EuclideanSpace ℝ (Fin (n + N * m))} :
    q ∈ admissibleStage f 𝒪 N k ↔
      ∀ j : ℕ, ∀ hj : j < k, rolloutStepInput f N ⟨j, hj.trans_le hk⟩ q ∈ 𝒪 := by
  induction k with
  | zero =>
    simp only [admissibleStage_zero, mem_univ, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true]
  | succ k ih =>
    have hkN : k < N := hk
    rw [admissibleStage_succ_of_lt f 𝒪 N hkN, mem_inter_iff, mem_preimage, ih hkN.le]
    constructor
    · rintro ⟨hprev, hlast⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
      · exact hprev j hjlt
      · exact hlast
    · intro h
      exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩

/-- Full admissible rollout domain `𝒟_N := {q ∈ ℝ^(n + Nm) | ∀ k : Fin N, Ψ_k(q) ∈ 𝒪}`. -/
def rolloutDomain
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin (n + N * m))) :=
  {q | ∀ k : Fin N, rolloutStepInput f N k q ∈ 𝒪}

/-- Defining equality for `Papers.arxiv_2609_19079.rolloutDomain`. -/
theorem rolloutDomain_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    rolloutDomain f 𝒪 N = {q | ∀ k : Fin N, rolloutStepInput f N k q ∈ 𝒪} := by rfl

@[simp, grind =]
theorem mem_rolloutDomain_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {q : EuclideanSpace ℝ (Fin (n + N * m))} :
    q ∈ rolloutDomain f 𝒪 N ↔ ∀ k : Fin N, rolloutStepInput f N k q ∈ 𝒪 :=
  Iff.rfl

/-- `admissibleStage f 𝒪 N N` coincides with `rolloutDomain f 𝒪 N`. -/
theorem admissibleStage_eq_rolloutDomain
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    admissibleStage f 𝒪 N N = rolloutDomain f 𝒪 N := by
  ext q
  rw [mem_admissibleStage_iff le_rfl, mem_rolloutDomain_iff]
  exact ⟨fun h k ↦ h k.1 k.2, fun h j hj ↦ h ⟨j, hj⟩⟩

/-- For `k ≤ N`, `rolloutDomain f 𝒪 N` is a subset of `admissibleStage f 𝒪 N k`. -/
theorem rolloutDomain_subset_admissibleStage
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) {N k : ℕ} (hk : k ≤ N) :
    rolloutDomain f 𝒪 N ⊆ admissibleStage f 𝒪 N k := by
  intro q hq
  rw [mem_admissibleStage_iff hk]
  exact fun j hj ↦ hq ⟨j, hj.trans_le hk⟩

/-- Stagewise openness of `𝒜_k` and `C^r` smoothness of `x_k` on `𝒜_k` for all `k ≤ N`. -/
theorem isOpen_admissibleStage_and_contDiffOn_rolloutState
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) :
    ∀ k ≤ N, IsOpen (admissibleStage f 𝒪 N k) ∧
      ContDiffOn ℝ r (rolloutState f N k) (admissibleStage f 𝒪 N k) := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨isOpen_univ, freeInitState.contDiff.contDiffOn⟩
  | succ k ih =>
    have hkN : k < N := hk
    obtain ⟨hAk_open, hxk_cd⟩ := ih hkN.le
    have hΨ_cd : ContDiffOn ℝ r (rolloutStepInput f N ⟨k, hkN⟩) (admissibleStage f 𝒪 N k) :=
      (stateInputEquiv n m).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
        (hxk_cd.prodMk (freeInputAt ⟨k, hkN⟩).contDiff.contDiffOn)
    have hAk1_open : IsOpen (admissibleStage f 𝒪 N (k + 1)) := by
      rw [admissibleStage_succ_of_lt f 𝒪 N hkN]
      exact hΨ_cd.continuousOn.isOpen_inter_preimage hAk_open h𝒪
    have hxk1_cd : ContDiffOn ℝ r (rolloutState f N (k + 1)) (admissibleStage f 𝒪 N (k + 1)) := by
      have heq : EqOn (rolloutState f N (k + 1))
          (f ∘ rolloutStepInput f N ⟨k, hkN⟩) (admissibleStage f 𝒪 N (k + 1)) := fun q _ ↦ by
        simp [rolloutState_succ_of_lt f N hkN]
      refine (hf.comp (hΨ_cd.mono ?_) fun q hq ↦ ?_).congr heq
      · rw [admissibleStage_succ_of_lt f 𝒪 N hkN]
        exact inter_subset_left
      · rw [admissibleStage_succ_of_lt f 𝒪 N hkN] at hq
        exact hq.2
    exact ⟨hAk1_open, hxk1_cd⟩

/-- Openness of the admissible rollout domain: if `𝒪 ⊆ ℝ^(n + m)` is open and `f` is continuous
on `𝒪`, then `rolloutDomain f 𝒪 N` is open in `ℝ^(n + N * m)`. -/
theorem isOpen_rolloutDomain
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    (hf : ContinuousOn f 𝒪) (N : ℕ) :
    IsOpen (rolloutDomain f 𝒪 N) := by
  have hf0 : ContDiffOn ℝ 0 f 𝒪 := contDiffOn_zero.mpr hf
  rw [← admissibleStage_eq_rolloutDomain]
  exact (isOpen_admissibleStage_and_contDiffOn_rolloutState h𝒪 hf0 N N le_rfl).1

/-- Smoothness of the rollout state maps: for open `𝒪 ⊆ ℝ^(n + m)` and `f` of class `C^r` on `𝒪`,
every rollout map `x_k : 𝒟_N → ℝ^n` (`0 ≤ k ≤ N`) is of class `C^r` on `rolloutDomain f 𝒪 N`. -/
theorem contDiffOn_rolloutState
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    ContDiffOn ℝ r (rolloutState f N k) (rolloutDomain f 𝒪 N) :=
  (isOpen_admissibleStage_and_contDiffOn_rolloutState h𝒪 hf N k hk).2.mono
    (rolloutDomain_subset_admissibleStage f 𝒪 hk)

/-- Future-state rollout map `G_N(q) := col(x₁(q), ..., x_N(q)) ∈ ℝ^(Nn)`. -/
noncomputable def futureRollout
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) : EuclideanSpace ℝ (Fin (N * n)) :=
  (blockSeqEquiv N n).symm fun k ↦ rolloutState f N (k.1 + 1) q

@[simp]
theorem blockAt_futureRollout
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) (k : Fin N) :
    blockAt N n k (futureRollout f N q) = rolloutState f N (k.1 + 1) q := by
  simp [futureRollout]

/-- `C^r` smoothness of `futureRollout f N` on `rolloutDomain f 𝒪 N`. -/
theorem contDiffOn_futureRollout
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) :
    ContDiffOn ℝ r (futureRollout f N) (rolloutDomain f 𝒪 N) := by
  have hpi : ContDiffOn ℝ r
      (fun q : EuclideanSpace ℝ (Fin (n + N * m)) ↦
        fun k : Fin N ↦ rolloutState f N (k.1 + 1) q)
      (rolloutDomain f 𝒪 N) :=
    contDiffOn_pi.mpr fun k ↦ contDiffOn_rolloutState h𝒪 hf N k.2
  exact (blockSeqEquiv N n).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hpi

/-- Finite-horizon rollout parameterization `Φ_N(q) := col(u₀, ..., u_{N-1}, x₀(q), ..., x_N(q))`
mapping `ℝ^(n + Nm) → ℝ^(Nm + (N + 1)n)`. -/
noncomputable def rolloutMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) :=
  (behaviorSplitEquiv n m N).symm (q, futureRollout f N q)

/-- Defining formula for `Papers.arxiv_2609_19079.rolloutMap`. -/
theorem rolloutMap_def
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    rolloutMap f N = fun q ↦ (behaviorSplitEquiv n m N).symm (q, futureRollout f N q) := by rfl

/-- Permutation graph form of the rollout map: splitting `Φ_N(q)` yields `(q, G_N(q))`. -/
@[simp]
theorem behaviorSplitEquiv_rolloutMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    behaviorSplitEquiv n m N (rolloutMap f N q) = (q, futureRollout f N q) := by
  simp [rolloutMap]

@[simp]
theorem trajectoryInputs_rolloutMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    trajectoryInputs (rolloutMap f N q) = freeInputSeq q := by
  simp [rolloutMap]

@[simp]
theorem trajectoryInputAt_rolloutMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (k : Fin N) (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    trajectoryInputAt k (rolloutMap f N q) = freeInputAt k q := by
  simp [rolloutMap]

@[simp]
theorem trajectoryStateAt_zero_rolloutMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    trajectoryStateAt 0 (rolloutMap f N q) = freeInitState q := by
  simp [rolloutMap]

@[simp]
theorem trajectoryStateAt_succ_rolloutMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (k : Fin N) (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    trajectoryStateAt k.succ (rolloutMap f N q) = rolloutState f N (k.1 + 1) q := by
  simp [rolloutMap]

/-- State block `trajectoryStateAt k (rolloutMap f N q)` equals `rolloutState f N k.1 q` for all
`k : Fin (N + 1)`. -/
theorem trajectoryStateAt_rolloutMap_eq
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (k : Fin (N + 1)) (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    trajectoryStateAt k (rolloutMap f N q) = rolloutState f N k.1 q := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · exact trajectoryStateAt_zero_rolloutMap f N q
  · exact trajectoryStateAt_succ_rolloutMap f N j q

/-- Linear left-inverse projection `π : ℝ^(Nm + (N + 1)n) → ℝ^(n + Nm)` extracting
`col(x₀, u₀, ..., u_{N-1})` from a trajectory vector `w`. -/
noncomputable def freeCoordProj (n m N : ℕ) :
    EuclideanSpace ℝ (Fin (N * m + (N + 1) * n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + N * m)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (behaviorSplitEquiv n m N).toContinuousLinearMap

@[simp]
theorem freeCoordProj_apply (n m N : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))) :
    freeCoordProj n m N w = (behaviorSplitEquiv n m N w).1 := by rfl

/-- Left-inverse identity `π(Φ_N(q)) = q` for the coordinate projection `freeCoordProj` and
rollout map `rolloutMap`. -/
theorem freeCoordProj_rolloutMap
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + N * m))) :
    freeCoordProj n m N (rolloutMap f N q) = q := by
  simp [freeCoordProj]

/-- The rollout map `Φ_N` is `C^r` on the admissible rollout domain `𝒟_N`. -/
theorem contDiffOn_rolloutMap
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} (h𝒪 : IsOpen 𝒪)
    {r : ℕ∞ω} (hf : ContDiffOn ℝ r f 𝒪) (N : ℕ) :
    ContDiffOn ℝ r (rolloutMap f N) (rolloutDomain f 𝒪 N) :=
  (behaviorSplitEquiv n m N).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_id.prodMk (contDiffOn_futureRollout h𝒪 hf N))

/-- The rollout map `Φ_N` is injective everywhere on `ℝ^(n + Nm)`. -/
theorem rolloutMap_injective
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    Injective (rolloutMap f N) :=
  LeftInverse.injective (freeCoordProj_rolloutMap f N)

/-- If `w ∈ augmentedBehavior f 𝒪 N`, then its free coordinates `q = freeCoordProj w` satisfy
`trajectoryStateAt k w = rolloutState f N k q` for all `k : Fin (N + 1)`. -/
theorem trajectoryStateAt_eq_rolloutState_of_mem
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) (k : Fin (N + 1)) :
    trajectoryStateAt k w = rolloutState f N k.1 (freeCoordProj n m N w) := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (N + 1)) = 0 := rfl
    rw [h0, Fin.val_zero, rolloutState_zero, freeCoordProj_apply]
    exact (freeInitState_behaviorSplitEquiv w).symm
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_lt_succ hk
    have hstep := (hw ⟨k, hkN⟩).2
    have hprev := ih (Nat.lt_trans hkN (Nat.lt_succ_self N))
    rw [rolloutState_succ_of_lt f N hkN]
    change trajectoryStateAt (⟨k, hkN⟩ : Fin N).succ w = _
    rw [hstep, trajectoryStepPair_apply]
    congr 2
    apply Prod.ext
    · exact hprev
    · exact (freeInputAt_behaviorSplitEquiv w ⟨k, hkN⟩).symm

/-- Every `w ∈ augmentedBehavior f 𝒪 N` has `freeCoordProj w ∈ rolloutDomain f 𝒪 N` and
`rolloutMap f N (freeCoordProj w) = w`. -/
theorem rolloutMap_freeCoordProj_of_mem
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {w : EuclideanSpace ℝ (Fin (N * m + (N + 1) * n))}
    (hw : w ∈ augmentedBehavior f 𝒪 N) :
    freeCoordProj n m N w ∈ rolloutDomain f 𝒪 N ∧
      rolloutMap f N (freeCoordProj n m N w) = w := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hstep := (hw k).1
    have hprev := trajectoryStateAt_eq_rolloutState_of_mem hw k.castSucc
    rw [Fin.val_castSucc, freeCoordProj_apply] at hprev
    have hpair : rolloutStepInput f N k (freeCoordProj n m N w) = trajectoryStepPair k w := by
      simp only [rolloutStepInput_apply, trajectoryStepPair_apply, freeInputAt_behaviorSplitEquiv,
        freeCoordProj_apply]
      rw [← hprev]
    rwa [hpair]
  · refine eq_of_trajectoryInputs_eq_of_trajectoryStateAt_eq ?_ ?_
    · simp
    · intro k
      rw [trajectoryStateAt_rolloutMap_eq]
      exact (trajectoryStateAt_eq_rolloutState_of_mem hw k).symm

/-- `Φ_N(q)` belongs to `augmentedBehavior f 𝒪 N` if and only if `q ∈ rolloutDomain f 𝒪 N`. -/
theorem rolloutMap_mem_augmentedBehavior_iff
    {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)}
    {𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))} {N : ℕ}
    {q : EuclideanSpace ℝ (Fin (n + N * m))} :
    rolloutMap f N q ∈ augmentedBehavior f 𝒪 N ↔ q ∈ rolloutDomain f 𝒪 N := by
  constructor
  · intro hq k
    have hk := (hq k).1
    simpa [trajectoryStepPair_apply, trajectoryStateAt_rolloutMap_eq] using hk
  · intro hq k
    refine ⟨?_, ?_⟩
    · simpa [trajectoryStepPair_apply, trajectoryStateAt_rolloutMap_eq] using hq k
    · simp only [trajectoryStepPair_apply, trajectoryStateAt_rolloutMap_eq,
        trajectoryInputAt_rolloutMap, Fin.val_castSucc, Fin.val_succ]
      exact rolloutState_succ_of_lt f N k.2 q

/-- Image identity `im(Φ_N) = 𝔅_N^+`: the rollout map surjects `rolloutDomain f 𝒪 N` onto
`augmentedBehavior f 𝒪 N`. -/
theorem image_rolloutMap_eq_augmentedBehavior
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    rolloutMap f N '' rolloutDomain f 𝒪 N = augmentedBehavior f 𝒪 N := by
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact rolloutMap_mem_augmentedBehavior_iff.mpr hq
  · intro hw
    obtain ⟨hq, heq⟩ := rolloutMap_freeCoordProj_of_mem hw
    exact ⟨freeCoordProj n m N w, hq, heq⟩

/-- Graph form of the augmented behavior under `behaviorSplitEquiv`:
`behaviorSplitEquiv '' 𝔅_N^+ = {(q, G_N(q)) | q ∈ 𝒟_N}`. -/
theorem image_behaviorSplitEquiv_augmentedBehavior
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n))
    (𝒪 : Set (EuclideanSpace ℝ (Fin (n + m)))) (N : ℕ) :
    behaviorSplitEquiv n m N '' augmentedBehavior f 𝒪 N =
      {p | p.1 ∈ rolloutDomain f 𝒪 N ∧ p.2 = futureRollout f N p.1} := by
  rw [← image_rolloutMap_eq_augmentedBehavior f 𝒪 N, Set.image_image]
  ext ⟨q, y⟩
  simp only [Set.mem_image, behaviorSplitEquiv_rolloutMap, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q', hq', rfl, rfl⟩
    exact ⟨hq', rfl⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨q, hq, rfl, rfl⟩

end RolloutTheory

end Papers.arxiv_2609_19079
