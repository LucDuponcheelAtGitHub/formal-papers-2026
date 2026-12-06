module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Liu, Dongbin Xiu, "Predictability of
   Observables of Dynamical Systems", arXiv:2603.20641v1, https://arxiv.org/abs/2603.20641.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2603_20641.Preliminaries
public import Papers.arxiv_2603_20641.LinearClosure

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.DiscreteSubset

/-!
# Delay Representations for Linear Systems with Linear Observations

Formalizes Section 3.2 and Appendix A of *Predictability of Observables of Dynamical Systems* in
standard Lean axioms.

## Main declarations

- Block companion system (Appendix A): `blockCompanionMatrix`, `blockProj₀`, `blockProj₀_def`,
  `blockProj₁`, `blockProj₁_apply_of_pos`, `blockProj₁_apply_zero`, `augmentedObsState`,
  `hasDerivAt_augmentedObsState`, `augmentedObsState_sub_eq_exp_mulVec`, `delayKernelMatrix`,
  `obs_sub_eq_delayKernelMatrix_mulVec`, `blockProj₀_mul_blockCompanion_pow`, and
  `stackedObsMatrix_eq_one`.
- Delay evaluation matrix (Appendix A): `delayEvalMatrix`, `analyticOnNhd_det_delayEvalMatrix`,
  `exists_delayEvalMatrix_det_ne_zero`, and `ae_delayEvalMatrix_det_ne_zero`.
- Discrete delay representations (Theorems 3.6 and 3.8): `delayWeightsOfInvertible`,
  `vector_discrete_delay_representation`,
  `vector_discrete_delay_representation_unique_of_finrank_eq`,
  `benchmark_delay_weights_not_unique`, `scalarObsMatrix`, `scalarBasisEvalMatrix`, and
  `scalar_discrete_delay_representation`.
- Continuous delay operators (Corollaries 3.7 and 3.9): `atomicSignedMeasure`,
  `atomicMatrixMeasure`, `delayIntegralCLM`, `vectorDelayIntegralCLM`,
  `scalar_continuous_delay_representation`, and `vector_continuous_delay_representation`.

## Source correspondence

- Section 3.2.1 of `arXiv:2603.20641v1`: scalar discrete and continuous delay representations
  (Theorem 3.6, Corollary 3.7).
- Section 3.2.2 and Appendix A of `arXiv:2603.20641v1`: vector discrete and continuous delay
  representations (Theorem 3.8, Corollary 3.9, Appendix A).

## Formalization Notes

- Theorem 3.8 asserts uniqueness of $W_1, \dots, W_{r+1}$ as operators on
  the observable trajectory space $\mathcal{S}$ for almost all $0 \le \tau_1 < \cdots < \tau_{r+1}$.
  Appendix A uniquely determines $[W_1 \cdots W_{r+1}] = P_1 M(\tau)^{-1}$ on
  $\mathbb{R}^{m(r+1)}$, whereas uniqueness on $\mathcal{S}$ holds iff
  $\dim \mathcal{V}_r = m(r + 1)$ (`vector_discrete_delay_representation_unique_of_finrank_eq`,
  refuted for the full-rank $n = 3, m = 2$ system in `benchmark_delay_weights_not_unique`).
-/

public section

namespace Papers.arxiv_2603_20641

open scoped Matrix

section BlockCompanionSystem

private theorem sum_prod_single_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k₀ : ι) (f : ι × κ → ℝ) (hzero : ∀ l ≠ k₀, ∀ j, f (l, j) = 0) :
    ∑ p : ι × κ, f p = ∑ j : κ, f (k₀, j) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k₀]
  · exact fun l _ hl ↦ Finset.sum_eq_zero fun j _ ↦ hzero l hl j
  · exact fun hmem ↦ absurd (Finset.mem_univ k₀) hmem

/-- Block companion matrix $\mathcal{A}$ of dimension $m(r + 1)$. -/
@[nolint defsWithUnderscore]
def blockCompanionMatrix {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (r + 1) × Fin m) (Fin (r + 1) × Fin m) ℝ :=
  fun p q ↦
    if h : p.1.val < r then
      if q.1 = ⟨p.1.val + 1, Nat.succ_lt_succ h⟩ ∧ p.2 = q.2 then 1 else 0
    else C q.1 p.2 q.2

/-- Unfolding identity for `blockCompanionMatrix`. -/
theorem blockCompanionMatrix_def {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    blockCompanionMatrix C = fun p q ↦
      if h : p.1.val < r then
        if q.1 = ⟨p.1.val + 1, Nat.succ_lt_succ h⟩ ∧ p.2 = q.2 then 1 else 0
      else C q.1 p.2 q.2 := by rfl

/-- Entry evaluation of `blockCompanionMatrix` on block rows `p.1.val < r`. -/
@[simp, grind =]
theorem blockCompanionMatrix_apply_of_lt {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    {p q : Fin (r + 1) × Fin m} (h : p.1.val < r) :
    blockCompanionMatrix C p q =
      if q.1 = ⟨p.1.val + 1, Nat.succ_lt_succ h⟩ ∧ p.2 = q.2 then 1 else 0 := by
  simp [blockCompanionMatrix_def, h]

/-- Entry evaluation of `blockCompanionMatrix` on the last block row `Fin.last r`. -/
@[simp, grind =]
theorem blockCompanionMatrix_apply_last {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (q : Fin (r + 1) × Fin m) :
    blockCompanionMatrix C (Fin.last r, i) q = C q.1 i q.2 := by
  simp [blockCompanionMatrix_def]

/-- Action of `blockCompanionMatrix C` on block rows `k.val < r`. -/
theorem blockCompanionMatrix_mulVec_of_lt {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin (r + 1) × Fin m → ℝ) {k : Fin (r + 1)} (hk : k.val < r) (i : Fin m) :
    (blockCompanionMatrix C *ᵥ v) (k, i) = v (⟨k.val + 1, Nat.succ_lt_succ hk⟩, i) := by
  rw [Matrix.mulVec, dotProduct, sum_prod_single_left ⟨k.val + 1, Nat.succ_lt_succ hk⟩]
  · simp [blockCompanionMatrix_apply_of_lt C (p := (k, i)) hk]
  · intro l hl j; simp [blockCompanionMatrix_apply_of_lt C (p := (k, i)) hk, hl]

/-- Action of `blockCompanionMatrix C` on the last block row `Fin.last r`. -/
theorem blockCompanionMatrix_mulVec_last {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin (r + 1) × Fin m → ℝ) (i : Fin m) :
    (blockCompanionMatrix C *ᵥ v) (Fin.last r, i) =
      ∑ l : Fin (r + 1), (C l *ᵥ (fun j ↦ v (l, j))) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- First block-row projection $P_0 = [I_m, 0, \dots, 0] \in \mathbb{R}^{m \times m(r + 1)}$. -/
@[nolint defsWithUnderscore]
def blockProj₀ {m r : ℕ} : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ :=
  fun i q ↦ if q.1 = 0 ∧ i = q.2 then 1 else 0

/-- Unfolding identity for `blockProj₀`. -/
theorem blockProj₀_def {m r : ℕ} :
    (blockProj₀ : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ) =
      fun i q ↦ if q.1 = 0 ∧ i = q.2 then 1 else 0 := by rfl

/-- Entry evaluation of `blockProj₀`. -/
@[simp, grind =]
theorem blockProj₀_apply {m r : ℕ} (i : Fin m) (q : Fin (r + 1) × Fin m) :
    (blockProj₀ : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ) i q =
      if q.1 = 0 ∧ i = q.2 then 1 else 0 := by rfl

/-- Action of `blockProj₀` extracts the $0$-th $m$-dimensional block of a vector. -/
@[simp, grind =]
theorem blockProj₀_mulVec {m r : ℕ} (v : Fin (r + 1) × Fin m → ℝ) (i : Fin m) :
    (blockProj₀ *ᵥ v) i = v (0, i) := by
  rw [Matrix.mulVec, dotProduct, sum_prod_single_left 0]
  · simp
  · intro l hl j; simp [hl]

/-- Second block-row projection $P_1 := P_0 \mathcal{A} \in \mathbb{R}^{m \times m(r + 1)}$. -/
@[nolint defsWithUnderscore]
def blockProj₁ {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ :=
  blockProj₀ * blockCompanionMatrix C

/-- Unfolding identity for `blockProj₁`. -/
theorem blockProj₁_def {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    blockProj₁ C = blockProj₀ * blockCompanionMatrix C := by rfl

private theorem blockProj₀_mul_apply {m r : ℕ}
    (M : Matrix (Fin (r + 1) × Fin m) (Fin (r + 1) × Fin m) ℝ)
    (i : Fin m) (q : Fin (r + 1) × Fin m) :
    ((blockProj₀ : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ) * M) i q = M (0, i) q := by
  rw [Matrix.mul_apply, sum_prod_single_left 0]
  · simp
  · exact fun l hl j ↦ by simp [hl]

/-- Entry evaluation of `blockProj₁ C` equals row `(0, i)` of `blockCompanionMatrix C`. -/
@[simp, grind =]
theorem blockProj₁_apply {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (q : Fin (r + 1) × Fin m) :
    blockProj₁ C i q = blockCompanionMatrix C (0, i) q :=
  blockProj₀_mul_apply (blockCompanionMatrix C) i q

/-- When $r \ge 1$, `blockProj₁ C` equals $[0, I_m, 0, \dots, 0]$. -/
theorem blockProj₁_apply_of_pos {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    (hr : 0 < r) (i : Fin m) (q : Fin (r + 1) × Fin m) :
    blockProj₁ C i q = if q.1 = ⟨1, Nat.succ_lt_succ hr⟩ ∧ i = q.2 then 1 else 0 := by
  rw [blockProj₁_apply, blockCompanionMatrix_apply_of_lt C (p := (0, i)) hr]; rfl

/-- When $r = 0$, `blockProj₁ C` equals $[C_0]$. -/
theorem blockProj₁_apply_zero {m : ℕ} (C : Fin 1 → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (q : Fin 1 × Fin m) :
    blockProj₁ C i q = C 0 i q.2 := by
  rw [blockProj₁_apply]
  exact (blockCompanionMatrix_apply_last C i q).trans (by rw [Subsingleton.elim q.1 0])

/-- Action of `blockProj₁ C` on a vector `v`. -/
theorem blockProj₁_mulVec {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin (r + 1) × Fin m → ℝ) (i : Fin m) :
    (blockProj₁ C *ᵥ v) i = (blockCompanionMatrix C *ᵥ v) (0, i) := by
  rw [blockProj₁_def, ← Matrix.mulVec_mulVec, blockProj₀_mulVec]

/-- Augmented state $Y(t) = (y(t), \dot{y}(t), \dots, y^{(r)}(t)) \in \mathbb{R}^{m(r+1)}$. -/
@[nolint defsWithUnderscore]
noncomputable def augmentedObsState {m : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin m)) (r : ℕ) (t : ℝ) :
    Fin (r + 1) × Fin m → ℝ :=
  fun p ↦ iteratedDeriv p.1.val y t p.2

/-- Unfolding identity for `augmentedObsState`. -/
theorem augmentedObsState_def {m : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin m)) (r : ℕ) (t : ℝ) :
    augmentedObsState y r t = fun p ↦ iteratedDeriv p.1.val y t p.2 := by rfl

/-- Entry evaluation of `augmentedObsState`. -/
@[simp, grind =]
theorem augmentedObsState_apply {m : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin m)) (r : ℕ) (t : ℝ)
    (p : Fin (r + 1) × Fin m) :
    augmentedObsState y r t p = iteratedDeriv p.1.val y t p.2 := by rfl

/-- Projecting `augmentedObsState y r t` by `blockProj₀` recovers $(y(t))_{\mathrm{ofLp}}$. -/
@[simp, grind =]
theorem blockProj₀_mulVec_augmentedObsState {m : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin m))
    (r : ℕ) (t : ℝ) : blockProj₀ *ᵥ augmentedObsState y r t = (y t).ofLp := by
  ext i; simp

private theorem contDiff_of_mem_observableTrajectorySpace {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) :
    ContDiff ℝ (⊤ : ℕ∞) y := by
  rcases (mem_observableTrajectorySpace_iff A B y).mp hy with ⟨u, hu, rfl⟩
  exact contDiff_linear_observable B hu

/-- Augmented state ODE $\dot{Y}(t) = \mathcal{A} Y(t)$ for $y \in \mathcal{S}$. -/
theorem hasDerivAt_augmentedObsState {m n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hC : B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)))
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) (t : ℝ) :
    HasDerivAt (augmentedObsState y r) ((blockCompanionMatrix C) *ᵥ augmentedObsState y r t) t := by
  rw [hasDerivAt_pi]; intro p
  have hd_vec :=
    (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) 2 (iteratedDeriv p.1.val y t)).comp_hasDerivAt t
      (((contDiff_of_mem_observableTrajectorySpace hy).differentiable_iteratedDeriv p.1.val
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top p.1.val))).differentiableAt.hasDerivAt)
  have hd_coord : HasDerivAt (fun s : ℝ ↦ augmentedObsState y r s p)
      (iteratedDeriv (p.1.val + 1) y t p.2) t := by
    simpa [augmentedObsState_apply, (iteratedDeriv_succ (f := y) (n := p.1.val)).symm] using
      (hasDerivAt_pi.mp hd_vec) p.2
  have hrhs : ((blockCompanionMatrix C) *ᵥ augmentedObsState y r t) p =
      iteratedDeriv (p.1.val + 1) y t p.2 := by
    by_cases hlt : p.1.val < r
    · exact blockCompanionMatrix_mulVec_of_lt C (augmentedObsState y r t) hlt p.2
    · have hp_eq : p.1 = Fin.last r := Fin.ext (by rw [Fin.val_last]; have := p.1.isLt; omega)
      rw [show p = (Fin.last r, p.2) from Prod.ext hp_eq rfl,
        blockCompanionMatrix_mulVec_last C (augmentedObsState y r t) p.2]
      have hode := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp p.2)
        (iteratedDeriv_closure_of_matrix_closure hC hy t)
      simpa [WithLp.ofLp_sum] using hode.symm
  rwa [hrhs]

/-- Projecting `augmentedObsState y r t` by `blockProj₁ C` yields $(\dot{y}(t))_{\mathrm{ofLp}}$. -/
theorem blockProj₁_mulVec_augmentedObsState {m n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hC : B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)))
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) (t : ℝ) :
    blockProj₁ C *ᵥ augmentedObsState y r t = (deriv y t).ofLp := by
  have hd_aug := hasDerivAt_augmentedObsState hC hy t
  have hy_diff := ((contDiff_of_mem_observableTrajectorySpace hy).differentiable
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) t).hasDerivAt
  ext i; rw [blockProj₁_mulVec]
  have hi := congrFun hd_aug.deriv (0, i)
  rw [congrFun (deriv_pi fun p ↦ ((hasDerivAt_pi.mp hd_aug) p).differentiableAt) (0, i)] at hi
  exact hi.symm.trans ((hasDerivAt_pi.mp
    ((PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) 2 (y t)).comp_hasDerivAt t hy_diff)) i).deriv

open scoped Matrix.Norms.Operator in
/-- Backward propagation $Y(t - \tau) = e^{-\mathcal{A}\tau} Y(t)$ for $y \in \mathcal{S}$. -/
theorem augmentedObsState_sub_eq_exp_mulVec {m n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hC : B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)))
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) (t τ : ℝ) :
    augmentedObsState y r (t - τ) =
      (NormedSpace.exp ((-τ) • blockCompanionMatrix C)) *ᵥ augmentedObsState y r t := by
  let 𝒜 := blockCompanionMatrix C
  let w : ℝ → Fin (r + 1) × Fin m → ℝ :=
    fun s ↦ (NormedSpace.exp ((-s) • 𝒜)) *ᵥ augmentedObsState y r (t + s)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := fun s ↦ by
    rw [hasDerivAt_pi]; intro p
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • 𝒜))
        ((-𝒜) * NormedSpace.exp ((-s) • 𝒜)) s := by
      have hc := (hasDerivAt_exp_smul_const' 𝒜 (-s)).scomp s (hasDerivAt_id s).neg
      have hmul : (-1 : ℝ) • (𝒜 * NormedSpace.exp ((-s) • 𝒜)) =
          (-𝒜) * NormedSpace.exp ((-s) • 𝒜) := by simp [neg_smul]
      change HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • 𝒜))
        ((-1 : ℝ) • (𝒜 * NormedSpace.exp ((-s) • 𝒜))) s at hc
      rwa [hmul] at hc
    have hY_shift : HasDerivAt (fun u : ℝ ↦ augmentedObsState y r (t + u))
        (𝒜 *ᵥ augmentedObsState y r (t + s)) s := by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_augmentedObsState hC hy (t + s)).scomp s ((hasDerivAt_id s).const_add t)
    have hsum := HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) ↦
      ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hexp) p)) q).mul ((hasDerivAt_pi.mp hY_shift) q)
    have hzero : (∑ q : Fin (r + 1) × Fin m,
        (((-𝒜) * NormedSpace.exp ((-s) • 𝒜)) p q * augmentedObsState y r (t + s) q +
          (NormedSpace.exp ((-s) • 𝒜)) p q * (𝒜 *ᵥ augmentedObsState y r (t + s)) q)) = 0 := by
      rw [Finset.sum_add_distrib]
      change (((-𝒜) * NormedSpace.exp ((-s) • 𝒜)) *ᵥ augmentedObsState y r (t + s)) p +
        ((NormedSpace.exp ((-s) • 𝒜)) *ᵥ (𝒜 *ᵥ augmentedObsState y r (t + s))) p = 0
      rw [Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.add_mulVec, Matrix.neg_mul,
        ((Commute.refl 𝒜).smul_left (-s)).exp_left, neg_add_cancel, Matrix.zero_mulVec,
        Pi.zero_apply]
    rwa [hzero] at hsum
  have hconst : w (-τ) = w 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) (-τ) 0
  simp only [w, neg_zero, zero_smul, NormedSpace.exp_zero, add_zero, Matrix.one_mulVec,
    neg_neg, ← sub_eq_add_neg] at hconst
  have hexp_inv : NormedSpace.exp ((-τ) • 𝒜) * NormedSpace.exp (τ • 𝒜) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl 𝒜).smul_left (-τ)).smul_right τ),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  ext p
  have hmul := congrArg (fun v ↦ ((NormedSpace.exp ((-τ) • 𝒜)) *ᵥ v) p) hconst
  rwa [Matrix.mulVec_mulVec, hexp_inv, Matrix.one_mulVec] at hmul

/-- Delay kernel matrix $F(\tau) := P_0 e^{-\mathcal{A}\tau}$. -/
@[nolint defsWithUnderscore]
noncomputable def delayKernelMatrix {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) :
    Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ :=
  blockProj₀ * NormedSpace.exp ((-τ) • blockCompanionMatrix C)

/-- Unfolding identity for `delayKernelMatrix`. -/
theorem delayKernelMatrix_def {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) :
    delayKernelMatrix C τ = blockProj₀ * NormedSpace.exp ((-τ) • blockCompanionMatrix C) := by rfl

/-- Entry evaluation of `delayKernelMatrix C τ`. -/
@[simp, grind =]
theorem delayKernelMatrix_apply {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) (i : Fin m) (q : Fin (r + 1) × Fin m) :
    delayKernelMatrix C τ i q = (NormedSpace.exp ((-τ) • blockCompanionMatrix C)) (0, i) q :=
  blockProj₀_mul_apply (NormedSpace.exp ((-τ) • blockCompanionMatrix C)) i q

/-- Delay evaluation formula $y(t - \tau) = F(\tau) Y(t)$ for $y \in \mathcal{S}$. -/
theorem obs_sub_eq_delayKernelMatrix_mulVec {m n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hC : B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)))
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) (t τ : ℝ) :
    (y (t - τ)).ofLp = (delayKernelMatrix C τ) *ᵥ augmentedObsState y r t := by
  rw [delayKernelMatrix_def, ← Matrix.mulVec_mulVec,
    ← augmentedObsState_sub_eq_exp_mulVec hC hy t τ, blockProj₀_mulVec_augmentedObsState]

/-- Stacked observability identity: $P_0 \mathcal{A}^k$ has $I_m$ in block column $k$. -/
theorem blockProj₀_mul_blockCompanion_pow {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (k : Fin (r + 1)) :
    (blockProj₀ : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ) * (blockCompanionMatrix C) ^ k.val =
      (fun (i : Fin m) (q : Fin (r + 1) × Fin m) ↦
        if q.1 = k ∧ i = q.2 then 1 else 0 : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ) := by
  obtain ⟨d, hd⟩ := k
  induction d with
  | zero => ext i q; simp; rfl
  | succ d ih =>
    have hd_lt_r : d < r := Nat.lt_of_succ_lt_succ hd
    have hd_lt : d < r + 1 := Nat.lt_of_lt_of_le hd_lt_r (Nat.le_succ r)
    rw [pow_succ, ← Matrix.mul_assoc, ih hd_lt]; ext i q
    change ∑ p : Fin (r + 1) × Fin m,
      (if p.1 = ⟨d, hd_lt⟩ ∧ i = p.2 then (1 : ℝ) else 0) * blockCompanionMatrix C p q = _
    rw [sum_prod_single_left ⟨d, hd_lt⟩]
    · simp [blockCompanionMatrix_apply_of_lt C (p := (⟨d, hd_lt⟩, i)) hd_lt_r]
    · exact fun l hl j ↦ by simp [hl]

/-- Stacked observability matrix $[P_0; P_0 \mathcal{A}; \dots; P_0 \mathcal{A}^r]$ equals $I$. -/
theorem stackedObsMatrix_eq_one {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    (fun (p q : Fin (r + 1) × Fin m) ↦
      ((blockProj₀ : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ) *
        (blockCompanionMatrix C) ^ p.1.val) p.2 q) =
      (1 : Matrix (Fin (r + 1) × Fin m) (Fin (r + 1) × Fin m) ℝ) := by
  refine Matrix.ext fun p q ↦ ?_
  rw [blockProj₀_mul_blockCompanion_pow C p.1]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [Matrix.one_apply_ne hpq]
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Prod.ext h1.symm h2) hpq

end BlockCompanionSystem

section DelayEvaluationMatrix

/-- Delay evaluation matrix $M(\tau_0, \dots, \tau_r) = [F(\tau_0); \dots; F(\tau_r)]$. -/
@[nolint defsWithUnderscore]
noncomputable def delayEvalMatrix {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) :
    Matrix (Fin (r + 1) × Fin m) (Fin (r + 1) × Fin m) ℝ :=
  fun p q ↦ delayKernelMatrix C (τ p.1) p.2 q

/-- Unfolding identity for `delayEvalMatrix`. -/
theorem delayEvalMatrix_def {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) :
    delayEvalMatrix C τ = fun p q ↦ delayKernelMatrix C (τ p.1) p.2 q := by rfl

/-- Entry evaluation of `delayEvalMatrix`. -/
@[simp, grind =]
theorem delayEvalMatrix_apply {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ)
    (p q : Fin (r + 1) × Fin m) : delayEvalMatrix C τ p q = delayKernelMatrix C (τ p.1) p.2 q := by
  rfl

/-- Action of `delayEvalMatrix C τ` on `augmentedObsState y r t` stacks $y(t - \tau_k)$. -/
theorem delayEvalMatrix_mulVec_augmentedObsState {m n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hC : B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)))
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B)
    (τ : Fin (r + 1) → ℝ) (t : ℝ) (p : Fin (r + 1) × Fin m) :
    ((delayEvalMatrix C τ) *ᵥ augmentedObsState y r t) p = (y (t - τ p.1)).ofLp p.2 := by
  rw [congrFun (obs_sub_eq_delayKernelMatrix_mulVec hC hy t (τ p.1)) p.2]; rfl

private noncomputable def matrixEntryCLM {ι κ : Type*} [Fintype ι] [Fintype κ] (i : ι) (j : κ) :
    Matrix ι κ ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

open scoped Matrix.Norms.Operator in
private theorem analyticAt_delayKernelMatrix_entry {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (q : Fin (r + 1) × Fin m)
    (s₀ : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ delayKernelMatrix C s i q) s₀ := by
  let linMap : ℝ →L[ℝ] Matrix (Fin (r + 1) × Fin m) (Fin (r + 1) × Fin m) ℝ :=
    ContinuousLinearMap.smulRight (-ContinuousLinearMap.id ℝ ℝ) (blockCompanionMatrix C)
  have hexp := (NormedSpace.exp_analytic (linMap s₀)).comp (linMap.analyticAt s₀)
  have hentry := (matrixEntryCLM (0, i) q).analyticAt (NormedSpace.exp (linMap s₀))
  have hcomp : AnalyticAt ℝ (fun s : ℝ ↦ NormedSpace.exp (linMap s) (0, i) q) s₀ :=
    hentry.comp (f := fun s : ℝ ↦ NormedSpace.exp (linMap s)) hexp
  rwa [show (fun s : ℝ ↦ delayKernelMatrix C s i q) =
    fun s : ℝ ↦ NormedSpace.exp (linMap s) (0, i) q from
      funext fun s ↦ delayKernelMatrix_apply C s i q]

/-- Real-analyticity of $\tau \mapsto \det M(\tau_0, \dots, \tau_r)$ on $\mathbb{R}^{r + 1}$. -/
theorem analyticOnNhd_det_delayEvalMatrix {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    AnalyticOnNhd ℝ (fun τ : Fin (r + 1) → ℝ ↦ (delayEvalMatrix C τ).det) Set.univ := by
  intro τ₀ _
  have hentry : ∀ p q : Fin (r + 1) × Fin m,
      AnalyticAt ℝ (fun τ : Fin (r + 1) → ℝ ↦ delayEvalMatrix C τ p q) τ₀ := fun p q ↦
    (analyticAt_delayKernelMatrix_entry C p.2 q (τ₀ p.1)).comp
      (f := fun τ : Fin (r + 1) → ℝ ↦ τ p.1) ((ContinuousLinearMap.proj (R := ℝ) p.1).analyticAt τ₀)
  have hprod : ∀ σ : Equiv.Perm (Fin (r + 1) × Fin m),
      AnalyticAt ℝ (fun τ : Fin (r + 1) → ℝ ↦
        ∏ p : Fin (r + 1) × Fin m, delayEvalMatrix C τ (σ p) p) τ₀ := fun σ ↦ by
    induction (Finset.univ : Finset (Fin (r + 1) × Fin m)) using Finset.induction_on with
    | empty => simpa using (analyticAt_const (v := (1 : ℝ)) (x := τ₀))
    | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hentry (σ a) a).mul ih
  rw [show (fun τ : Fin (r + 1) → ℝ ↦ (delayEvalMatrix C τ).det) =
      fun τ ↦ ∑ σ : Equiv.Perm (Fin (r + 1) × Fin m),
        Equiv.Perm.sign σ • ∏ p : Fin (r + 1) × Fin m, delayEvalMatrix C τ (σ p) p from
    funext fun τ ↦ Matrix.det_apply _]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ (hprod σ).const_smul

open scoped Matrix.Norms.Operator in
private theorem norm_pow_succ_le_of_norm_ring {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (n : ℕ) :
    ‖M ^ (n + 1)‖ ≤ ‖M‖ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

open scoped Matrix.Norms.Operator in
private noncomputable def expRemainder {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (α ε : ℝ) :
    Matrix (Fin (r + 1) × Fin m) (Fin (r + 1) × Fin m) ℝ :=
  ∑' n : ℕ, (((n + r + 1).factorial : ℝ)⁻¹ * (-α) ^ (n + r + 1) * ε ^ n) •
    (blockCompanionMatrix C) ^ (n + r + 1)

open scoped Matrix.Norms.Operator in
private theorem expRemainder_norm_summable_and_le {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (α ε M₀ : ℝ)
    (hM₀ : 1 ≤ M₀) (hε : |ε| ≤ M₀) :
    Summable (fun n : ℕ ↦
      ‖(((n + r + 1).factorial : ℝ)⁻¹ * (-α) ^ (n + r + 1) * ε ^ n) •
        (blockCompanionMatrix C) ^ (n + r + 1)‖) ∧
    ‖expRemainder C α ε‖ ≤
      ∑' n : ℕ, ((n + r + 1).factorial : ℝ)⁻¹ *
        (|α| * M₀ * ‖blockCompanionMatrix C‖) ^ (n + r + 1) := by
  let B : ℝ := |α| * M₀ * ‖blockCompanionMatrix C‖
  have hterm : ∀ n : ℕ,
      ‖(((n + r + 1).factorial : ℝ)⁻¹ * (-α) ^ (n + r + 1) * ε ^ n) •
        (blockCompanionMatrix C) ^ (n + r + 1)‖ ≤
        ((n + r + 1).factorial : ℝ)⁻¹ * B ^ (n + r + 1) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_pow, abs_neg, abs_pow,
      Nat.abs_cast]
    have hpow := norm_pow_succ_le_of_norm_ring (blockCompanionMatrix C) (n + r)
    have hεM : |ε| ^ n ≤ M₀ ^ (n + r + 1) :=
      (pow_le_pow_left₀ (abs_nonneg ε) hε n).trans (pow_le_pow_right₀ hM₀ (by omega))
    calc
      (((n + r + 1).factorial : ℝ)⁻¹ * |α| ^ (n + r + 1) * |ε| ^ n) *
          ‖(blockCompanionMatrix C) ^ (n + r + 1)‖
        ≤ (((n + r + 1).factorial : ℝ)⁻¹ * |α| ^ (n + r + 1) * M₀ ^ (n + r + 1)) *
            ‖blockCompanionMatrix C‖ ^ (n + r + 1) := by gcongr
      _ = ((n + r + 1).factorial : ℝ)⁻¹ * B ^ (n + r + 1) := by dsimp only [B]; simp [mul_pow]; ring
  have hsum_maj : Summable (fun n : ℕ ↦ ((n + r + 1).factorial : ℝ)⁻¹ * B ^ (n + r + 1)) := by
    have hB : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * B ^ n) := by
      simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial B
    exact ((summable_nat_add_iff (r + 1)).mpr hB).congr fun _ ↦ by congr 1
  have hsum_rem := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_maj
  exact ⟨hsum_rem, (norm_tsum_le_tsum_norm hsum_rem).trans (hsum_rem.tsum_le_tsum hterm hsum_maj)⟩

open scoped Matrix.Norms.Operator in
private theorem exp_neg_mul_eq_sum_add_remainder {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (α ε : ℝ) :
    NormedSpace.exp ((-α * ε) • blockCompanionMatrix C) =
      (∑ d : Fin (r + 1),
        (((d.val.factorial : ℝ)⁻¹ * (-α) ^ d.val) * ε ^ d.val) •
          (blockCompanionMatrix C) ^ d.val) +
      ε ^ (r + 1) • expRemainder C α ε := by
  let 𝒜 := blockCompanionMatrix C
  have hsum : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((-α * ε) • 𝒜) ^ n) :=
    NormedSpace.expSeries_summable' ((-α * ε) • 𝒜)
  have hshift := (expRemainder_norm_summable_and_le C α ε (max 1 |ε|)
    (le_max_left 1 _) (le_max_right 1 _)).1.of_norm
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [← hsum.sum_add_tsum_nat_add (r + 1), ← Fin.sum_univ_eq_sum_range, expRemainder]
  congr 1
  · exact Finset.sum_congr rfl fun d _ ↦ by rw [smul_pow, smul_smul, mul_pow, ← mul_assoc]
  · refine (tsum_congr fun n ↦ ?_).trans (hshift.tsum_const_smul (ε ^ (r + 1)))
    have hidx : n + (r + 1) = n + r + 1 := by omega
    rw [hidx, smul_pow, smul_smul, smul_smul]; congr 1
    rw [mul_pow, show n + r + 1 = (r + 1) + n by omega, pow_add (-α), pow_add ε]; ring

open scoped Matrix.Norms.Operator in
private theorem tendsto_pow_mul_expRemainder_entry_zero {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (α : ℝ)
    {d : ℕ} (hd : d ≥ 1) (p q : Fin (r + 1) × Fin m) :
    Filter.Tendsto (fun ε : ℝ ↦ ε ^ d * expRemainder C α ε p q) (nhds 0) (nhds 0) := by
  let M : ℝ := ∑' n : ℕ, ((n + r + 1).factorial : ℝ)⁻¹ *
    (|α| * 1 * ‖blockCompanionMatrix C‖) ^ (n + r + 1)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦ |ε| ^ d * M) ?_ ?_
  · rw [Metric.eventually_nhds_iff]
    refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hε
    rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ((Matrix.norm_apply_le_linfty_opNorm _ p q).trans
      (expRemainder_norm_summable_and_le C α ε 1 le_rfl hε.le).2) (pow_nonneg (abs_nonneg ε) d)
  · have h0 : Filter.Tendsto (fun ε : ℝ ↦ |ε| ^ d * M) (nhds 0) (nhds (|0| ^ d * M)) :=
      ((continuous_abs.pow d).mul continuous_const).tendsto 0
    simpa [show d ≠ 0 by omega] using h0

/-- Existence of strictly increasing nonnegative delays $0 \le \tau_0 < \cdots < \tau_r$ for
which $\det M(\tau_0, \dots, \tau_r) \ne 0$. -/
theorem exists_delayEvalMatrix_det_ne_zero {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    ∃ τ : Fin (r + 1) → ℝ, StrictMono τ ∧ 0 ≤ τ 0 ∧ (delayEvalMatrix C τ).det ≠ 0 := by
  let c : Fin (r + 1) → ℝ := fun i ↦ ((i.val + 1 : ℕ) : ℝ)
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    fun i d ↦ (d.val.factorial : ℝ)⁻¹ * (-c i) ^ d.val
  let G : ℝ → Matrix (Fin (r + 1) × Fin m) (Fin (r + 1) × Fin m) ℝ :=
    fun ε p q ↦ (if p.2 = q.2 then V p.1 q.1 else 0) +
      ε ^ (r + 1 - q.1.val) * expRemainder C (c p.1) ε (0, p.2) q
  have hfactor : ∀ ε : ℝ,
      delayEvalMatrix C (fun i ↦ c i * ε) = Matrix.of fun p q ↦ ε ^ q.1.val * G ε p q := by
    intro ε; ext p q
    rw [delayEvalMatrix_apply, delayKernelMatrix_def, ← neg_mul,
      exp_neg_mul_eq_sum_add_remainder, Matrix.mul_add, Matrix.mul_sum]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, blockProj₀_mul_apply, G]
    have hsum_term : (∑ d : Fin (r + 1),
        (((d.val.factorial : ℝ)⁻¹ * (-c p.1) ^ d.val) * ε ^ d.val) *
          ((blockCompanionMatrix C) ^ d.val) (0, p.2) q) =
        ε ^ q.1.val * (if p.2 = q.2 then V p.1 q.1 else 0) := by
      rw [Finset.sum_eq_single q.1]
      · rw [← blockProj₀_mul_apply ((blockCompanionMatrix C) ^ q.1.val),
          blockProj₀_mul_blockCompanion_pow C q.1]
        by_cases hpq : p.2 = q.2 <;> simp [V, hpq, mul_comm]
      · intro d _ hd
        rw [← blockProj₀_mul_apply ((blockCompanionMatrix C) ^ d.val),
          blockProj₀_mul_blockCompanion_pow C d]
        simp [hd.symm]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    rw [hsum_term, show ε ^ (r + 1) = ε ^ q.1.val * ε ^ (r + 1 - q.1.val) by
      rw [← pow_add]; congr 1; have := q.1.isLt; omega]
    ring
  have hG_zero : G 0 = Matrix.blockDiagonal (fun _ : Fin m ↦ V) := by
    ext p q
    simp [G, zero_pow (show r + 1 - q.1.val ≠ 0 by have := q.1.isLt; omega),
      Matrix.blockDiagonal_apply]
  have hV_det : V.det ≠ 0 := by
    have hV_eq : Vᵀ = Matrix.of fun d i ↦
        (d.val.factorial : ℝ)⁻¹ * (Matrix.vandermonde (fun k : Fin (r + 1) ↦ -c k))ᵀ d i := by
      ext d i; simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.transpose_apply]; rfl
    rw [← Matrix.det_transpose, hV_eq,
      Matrix.det_mul_column (fun d : Fin (r + 1) ↦ (d.val.factorial : ℝ)⁻¹)
        (Matrix.vandermonde (fun k : Fin (r + 1) ↦ -c k))ᵀ, Matrix.det_transpose]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun (d : Fin (r + 1)) _ ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d.val)))
      (Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij ↦ Fin.ext ?_)
    have hcast : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
      simpa [c] using neg_inj.mp hij
    have := Nat.cast_injective hcast; omega
  have hG0_det : (G 0).det ≠ 0 := by
    rw [hG_zero, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_ne_zero m hV_det
  have hG_cont : ContinuousAt (fun ε : ℝ ↦ (G ε).det) 0 := by
    have hentry : ∀ p q, ContinuousAt (fun ε : ℝ ↦ G ε p q) 0 := fun p q ↦ by
      have hpos : 1 ≤ r + 1 - q.1.val := by have := q.1.isLt; omega
      rw [ContinuousAt, show G 0 p q = (if p.2 = q.2 then V p.1 q.1 else 0) + 0 by
        simp [G, show r + 1 - q.1.val ≠ 0 by omega]]
      exact tendsto_const_nhds.add
        (tendsto_pow_mul_expRemainder_entry_zero C (c p.1) hpos (0, p.2) q)
    have hprod : ∀ (s : Finset (Fin (r + 1) × Fin m)) (σ : Equiv.Perm (Fin (r + 1) × Fin m)),
        ContinuousAt (fun ε : ℝ ↦ ∏ p ∈ s, G ε (σ p) p) 0 := fun s σ ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hentry (σ a) a).mul ih
    have hsum : ∀ s : Finset (Equiv.Perm (Fin (r + 1) × Fin m)),
        ContinuousAt (fun ε : ℝ ↦ ∑ σ ∈ s,
          Equiv.Perm.sign σ • ∏ p : Fin (r + 1) × Fin m, G ε (σ p) p) 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hprod Finset.univ a).const_smul (Equiv.Perm.sign a)).add ih
    simpa only [Matrix.det_apply] using hsum Finset.univ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hG_cont.eventually_ne hG0_det)
  let ε₀ : ℝ := δ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hδ_pos
  have hGε₀ : (G ε₀).det ≠ 0 :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]; exact half_lt_self hδ_pos)
  refine ⟨fun i ↦ c i * ε₀, fun i j hij ↦
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.add_lt_add_right hij 1)) hε₀_pos,
    mul_nonneg (Nat.cast_nonneg _) hε₀_pos.le, ?_⟩
  have hT : (delayEvalMatrix C (fun i ↦ c i * ε₀))ᵀ =
      Matrix.of fun q p ↦ ε₀ ^ q.1.val * (G ε₀)ᵀ q p := by
    rw [hfactor ε₀]; ext q p; simp
  rw [← Matrix.det_transpose, hT,
    Matrix.det_mul_column (fun q : Fin (r + 1) × Fin m ↦ ε₀ ^ q.1.val), Matrix.det_transpose]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ pow_ne_zero _ hε₀_pos.ne') hGε₀

private theorem ae_ne_zero_of_analyticOnNhd_real {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x : ℝ, f x ≠ 0) :
    ∀ᵐ x ∂MeasureTheory.volume, f x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let Z : Set ℝ := {z : ℝ | f z = 0}
  have hdisc : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff']; intro z hz
    have hnot_freq : ¬ (∃ᶠ w in nhdsWithin z {z}ᶜ, f w = 0) := fun hfreq ↦
      hx₀ (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ z) hfreq (Set.mem_univ x₀))
    rw [Filter.not_frequently, eventually_nhdsWithin_iff, eventually_nhds_iff] at hnot_freq
    obtain ⟨U, hU_imp, hU_open, hzU⟩ := hnot_freq
    refine ⟨U, hU_open, Set.ext fun w ↦ ⟨fun ⟨hwU, hfw⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hzU, hz⟩⟩⟩
    by_contra hne_z; exact hU_imp w hwU hne_z hfw
  exact (Set.countable_coe_iff.mp
    ((@TopologicalSpace.separableSpace_iff_countable Z _ hdisc).mp inferInstance)).ae_notMem
    MeasureTheory.volume

private theorem ae_ne_zero_of_analyticOnNhd_pi :
    ∀ {k : ℕ} {f : (Fin k → ℝ) → ℝ},
      AnalyticOnNhd ℝ f Set.univ → (∃ τ : Fin k → ℝ, f τ ≠ 0) →
        ∀ᵐ τ ∂MeasureTheory.volume, f τ ≠ 0
  | 0, f, _, ⟨τ₀, hτ₀⟩ => Filter.Eventually.of_forall fun τ ↦ by rwa [Subsingleton.elim τ τ₀]
  | k + 1, f, hf, ⟨τ₀, hτ₀⟩ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    let g : ℝ × (Fin k → ℝ) → ℝ := fun p ↦ f (e.symm p)
    let linSymm : ℝ × (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ e.symm p
          map_add' := fun p q ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
          map_smul' := fun c p ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e] }
    have hg_an : AnalyticOnNhd ℝ g Set.univ := fun p _ ↦
      (hf (linSymm p) (Set.mem_univ _)).comp (linSymm.analyticAt p)
    have hslice_x : ∀ y : Fin k → ℝ, AnalyticOnNhd ℝ (fun x : ℝ ↦ g (x, y)) Set.univ :=
      fun y x _ ↦ (hg_an (x, y) (Set.mem_univ _)).comp (f := fun t : ℝ ↦ (t, y))
        (analyticAt_id.prod analyticAt_const)
    have hslice_y : ∀ x : ℝ, AnalyticOnNhd ℝ (fun y : Fin k → ℝ ↦ g (x, y)) Set.univ :=
      fun x y _ ↦ (hg_an (x, y) (Set.mem_univ _)).comp (f := fun w : Fin k → ℝ ↦ (x, w))
        (analyticAt_const.prod analyticAt_id)
    have hae_x := ae_ne_zero_of_analyticOnNhd_real (hslice_x (e τ₀).2)
      ⟨(e τ₀).1, by simpa [g] using hτ₀⟩
    have hae_xy : ∀ᵐ x ∂MeasureTheory.volume, ∀ᵐ y ∂MeasureTheory.volume, g (x, y) ≠ 0 := by
      filter_upwards [hae_x] with x hx
      exact ae_ne_zero_of_analyticOnNhd_pi (hslice_y x) ⟨(e τ₀).2, hx⟩
    have hmeas : MeasurableSet {p : ℝ × (Fin k → ℝ) | g p ≠ 0} :=
      (hg_an.continuous.isOpen_preimage {x : ℝ | x ≠ 0} isOpen_ne).measurableSet
    have hae_e := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ ℝ) 0).quasiMeasurePreserving.ae
      ((MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas).mpr hae_xy)
    filter_upwards [hae_e] with τ hτ
    exact (e.symm_apply_apply τ) ▸ hτ

/-- Almost-everywhere invertibility of $M(\tau_0, \dots, \tau_r)$ on $\mathbb{R}^{r + 1}$ and
$0 \le \tau_0 < \cdots < \tau_r$. -/
theorem ae_delayEvalMatrix_det_ne_zero {m r : ℕ} (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    (∀ᵐ τ ∂MeasureTheory.volume, (delayEvalMatrix C τ).det ≠ 0) ∧
      (∀ᵐ τ ∂(MeasureTheory.volume.restrict
        {τ : Fin (r + 1) → ℝ | 0 ≤ τ 0 ∧ StrictMono τ}),
        (delayEvalMatrix C τ).det ≠ 0) := by
  obtain ⟨τ₀, _, _, hτ₀⟩ := exists_delayEvalMatrix_det_ne_zero C
  have hae := ae_ne_zero_of_analyticOnNhd_pi (analyticOnNhd_det_delayEvalMatrix C) ⟨τ₀, hτ₀⟩
  exact ⟨hae, MeasureTheory.ae_restrict_of_ae hae⟩

end DelayEvaluationMatrix

section VectorDiscreteDelay

/-- Discrete delay weight matrices $W_0, \dots, W_r$ from the block columns of
$P_1 M(\tau_0, \dots, \tau_r)^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def delayWeightsOfInvertible {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ (blockProj₁ C * (delayEvalMatrix C τ)⁻¹) i (k, j)

/-- Unfolding identity for `delayWeightsOfInvertible`. -/
theorem delayWeightsOfInvertible_def {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    delayWeightsOfInvertible C τ k =
      fun i j ↦ (blockProj₁ C * (delayEvalMatrix C τ)⁻¹) i (k, j) := by rfl

/-- Entry evaluation of `delayWeightsOfInvertible`. -/
@[simp, grind =]
theorem delayWeightsOfInvertible_apply {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ)
    (k : Fin (r + 1)) (i j : Fin m) :
    delayWeightsOfInvertible C τ k i j =
      (blockProj₁ C * (delayEvalMatrix C τ)⁻¹) i (k, j) := by rfl

/-- When $\det M(\tau) \ne 0$, `delayWeightsOfInvertible C τ` solves
$\sum_{k=0}^r W_k F(\tau_k) = P_1$. -/
theorem sum_delayWeightsOfInvertible_mul_delayKernelMatrix {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ)
    (hdet : (delayEvalMatrix C τ).det ≠ 0) :
    ∑ k : Fin (r + 1), delayWeightsOfInvertible C τ k * delayKernelMatrix C (τ k) =
      blockProj₁ C := by
  classical
  have hinv := Matrix.nonsing_inv_mul (delayEvalMatrix C τ) (isUnit_iff_ne_zero.mpr hdet)
  ext i q
  have hmul : ((blockProj₁ C * (delayEvalMatrix C τ)⁻¹) * delayEvalMatrix C τ) i q =
      blockProj₁ C i q := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
  simp only [Matrix.sum_apply, Matrix.mul_apply, delayWeightsOfInvertible_apply]
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hmul

/-- Uniqueness of the solution to $\sum_{k=0}^r W_k F(\tau_k) = P_1$ when $\det M(\tau) \ne 0$. -/
theorem delayWeightsOfInvertible_unique_companion {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ)
    (hdet : (delayEvalMatrix C τ).det ≠ 0) {W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hW : ∑ k : Fin (r + 1), W k * delayKernelMatrix C (τ k) = blockProj₁ C) :
    W = delayWeightsOfInvertible C τ := by
  classical
  have hinv := Matrix.mul_nonsing_inv (delayEvalMatrix C τ) (isUnit_iff_ne_zero.mpr hdet)
  let Wcat : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ := fun i p ↦ W p.1 i p.2
  have hcat : Wcat * delayEvalMatrix C τ = blockProj₁ C := by
    ext i q
    have hq := congrArg (fun M : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ ↦ M i q) hW
    simp only [Matrix.sum_apply, Matrix.mul_apply] at hq
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simpa [Wcat, delayEvalMatrix_apply] using hq
  have hsol : Wcat = blockProj₁ C * (delayEvalMatrix C τ)⁻¹ := by
    rw [← Matrix.mul_one Wcat, ← hinv, ← Matrix.mul_assoc, hcat]
  ext k i j; exact congrArg (fun M : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ ↦ M i (k, j)) hsol

/-- Discrete delay identity $\dot{y}(t) = \sum_{k=0}^r W_k y(t - \tau_k)$ when
$\det M(\tau) \ne 0$. -/
theorem deriv_eq_sum_delayWeightsOfInvertible {m n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hC : B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)))
    {τ : Fin (r + 1) → ℝ} (hdet : (delayEvalMatrix C τ).det ≠ 0)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) (t : ℝ) :
    deriv y t = ∑ k : Fin (r + 1),
      WithLp.toLp 2 (delayWeightsOfInvertible C τ k *ᵥ (y (t - τ k)).ofLp) := by
  ext i
  have h1 := congrFun (blockProj₁_mulVec_augmentedObsState hC hy t) i
  rw [← sum_delayWeightsOfInvertible_mul_delayKernelMatrix C τ hdet, Matrix.sum_mulVec,
    Finset.sum_apply] at h1
  rw [WithLp.ofLp_sum, Finset.sum_apply, ← h1]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Matrix.mulVec_mulVec, ← obs_sub_eq_delayKernelMatrix_mulVec hC hy t (τ k)]

/-- Theorem 3.8 (Vector discrete delay representation): for almost every
$0 \le \tau_0 < \cdots < \tau_r$ ($r := \mathrm{stabilizationIndex}(A, B)$), there exist weight
matrices $W_0, \dots, W_r \in \mathbb{R}^{m \times m}$, uniquely determined by
$\sum_{k=0}^r W_k F(\tau_k) = P_1$, such that $\dot{y}(t) = \sum_{k=0}^r W_k y(t - \tau_k)$ for
all $y \in \mathcal{S}$. -/
theorem vector_discrete_delay_representation {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    let r := stabilizationIndex A B
    ∃ C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ,
      B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)) ∧
      ∀ᵐ τ ∂(MeasureTheory.volume.restrict
        {τ : Fin (r + 1) → ℝ | 0 ≤ τ 0 ∧ StrictMono τ}),
        ∃ W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ,
          (∀ (y : ℝ → EuclideanSpace ℝ (Fin m)), y ∈ observableTrajectorySpace A B →
            ∀ t : ℝ, deriv y t = ∑ k : Fin (r + 1), WithLp.toLp 2 (W k *ᵥ (y (t - τ k)).ofLp)) ∧
          (∀ W' : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ,
            ∑ k : Fin (r + 1), W' k * delayKernelMatrix C (τ k) = blockProj₁ C → W' = W) := by
  dsimp only
  obtain ⟨C, hBA, _⟩ := exists_matrix_closure_of_stabilization A B
  refine ⟨C, hBA, ?_⟩
  filter_upwards [(ae_delayEvalMatrix_det_ne_zero C).2] with τ hdet
  exact ⟨delayWeightsOfInvertible C τ,
    fun y hy t ↦ deriv_eq_sum_delayWeightsOfInvertible hBA hdet hy t,
    fun W' hW' ↦ delayWeightsOfInvertible_unique_companion C τ hdet hW'⟩

private theorem observableKrylovMatrix_transpose_mulVec_eq_augmentedObsState {m n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory (linearVecField A) u) (t : ℝ) :
    (observableKrylovMatrix A B r)ᵀ *ᵥ (u t).ofLp =
      augmentedObsState (fun s ↦ linearObsMap B (u s)) r t := by
  ext p
  rw [augmentedObsState_apply, iteratedDeriv_linear_observable B hu p.1.val t,
    ofLp_linearObsMap, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, observableKrylovMatrix_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Matrix.transpose_pow, Matrix.transpose_apply]; ring

/-- Trajectory-space uniqueness criterion for vector discrete delay weights when
$\det M(\tau) \ne 0$ and $\dim \mathcal{V}_r = m(r + 1)$. -/
theorem vector_discrete_delay_representation_unique_of_finrank_eq {m n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hC : B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)))
    {τ : Fin (r + 1) → ℝ} (hdet : (delayEvalMatrix C τ).det ≠ 0)
    (hfin : Module.finrank ℝ (observableKrylov A B r) = m * (r + 1))
    {W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ (y : ℝ → EuclideanSpace ℝ (Fin m)), y ∈ observableTrajectorySpace A B →
      ∀ t : ℝ, deriv y t = ∑ k : Fin (r + 1), WithLp.toLp 2 (W k *ᵥ (y (t - τ k)).ofLp)) :
    W = delayWeightsOfInvertible C τ := by
  let K := observableKrylovMatrix A B r
  have hrank : Module.finrank ℝ (LinearMap.range Kᵀ.mulVecLin) =
      Module.finrank ℝ (Fin (r + 1) × Fin m → ℝ) := by
    have hK_rank : K.rank = Module.finrank ℝ (observableKrylov A B r) := by
      rw [observableKrylov_eq_range_mulVecLin]; rfl
    change Kᵀ.rank = _
    rw [Matrix.rank_transpose, hK_rank, hfin, Module.finrank_pi]; simp [mul_comm]
  have htop := Submodule.eq_top_of_finrank_eq hrank
  let Wcat : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ := fun i p ↦ W p.1 i p.2
  have hcomp_cat : Wcat * delayEvalMatrix C τ = blockProj₁ C := by
    ext i q
    obtain ⟨u₀, hu₀⟩ : Pi.single q (1 : ℝ) ∈ LinearMap.range Kᵀ.mulVecLin :=
      htop ▸ Submodule.mem_top
    let y₀ : ℝ → EuclideanSpace ℝ (Fin m) :=
      fun t ↦ linearObsMap B (linearExpTrajectory A (WithLp.toLp 2 u₀) t)
    have hy₀ : y₀ ∈ observableTrajectorySpace A B :=
      mem_observableTrajectorySpace_of_isTrajectory B (isTrajectory_linearExpTrajectory A _)
    have haug : augmentedObsState y₀ r 0 = Pi.single q (1 : ℝ) := by
      rw [← hu₀, Matrix.mulVecLin_apply,
        ← observableKrylovMatrix_transpose_mulVec_eq_augmentedObsState B
          (isTrajectory_linearExpTrajectory A _) 0]
      simp [K]
    have hp1 := congrFun (blockProj₁_mulVec_augmentedObsState hC hy₀ 0) i
    rw [haug] at hp1
    have hlhs : ((Wcat * delayEvalMatrix C τ) *ᵥ (Pi.single q (1 : ℝ))) i =
        (Wcat * delayEvalMatrix C τ) i q := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hrhs : (blockProj₁ C *ᵥ (Pi.single q (1 : ℝ))) i = blockProj₁ C i q := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hlhs, ← hrhs, hp1, congrArg (fun v ↦ v.ofLp i) (hW y₀ hy₀ 0),
      WithLp.ofLp_sum, Finset.sum_apply, ← haug]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congrFun (obs_sub_eq_delayKernelMatrix_mulVec hC hy₀ 0 (τ k)) j,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      have hWcat : Wcat i (k, j) = W k i j := rfl
      rw [hWcat, delayEvalMatrix_apply, mul_assoc]
  have hcomp : ∑ k : Fin (r + 1), W k * delayKernelMatrix C (τ k) = blockProj₁ C := by
    ext i q
    have hq := congrArg (fun M : Matrix (Fin m) (Fin (r + 1) × Fin m) ℝ ↦ M i q) hcomp_cat
    simp only [Matrix.sum_apply, Matrix.mul_apply]
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at hq; simpa [Wcat, delayEvalMatrix_apply] using hq
  exact delayWeightsOfInvertible_unique_companion C τ hdet hcomp

/-- Non-uniqueness of vector discrete delay weights on $\mathcal{S}$ when
$\dim \mathcal{V}_r < m(r + 1)$ (`benchmarkA`, `benchmarkB`, `benchmarkC`). -/
theorem benchmark_delay_weights_not_unique {τ : Fin 2 → ℝ}
    (hdet : (delayEvalMatrix benchmarkC τ).det ≠ 0) :
    ∃ (W W' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      W ≠ W' ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)),
        y ∈ observableTrajectorySpace benchmarkA benchmarkB →
        ∀ t : ℝ, deriv y t = ∑ k : Fin 2, WithLp.toLp 2 (W k *ᵥ (y (t - τ k)).ofLp)) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)),
        y ∈ observableTrajectorySpace benchmarkA benchmarkB →
        ∀ t : ℝ, deriv y t = ∑ k : Fin 2, WithLp.toLp 2 (W' k *ᵥ (y (t - τ k)).ofLp)) := by
  classical
  have hBA :=
    (evalMatrixPoly_eq_zero_iff benchmarkC benchmarkA benchmarkB).mp evalMatrixPoly_benchmark
  let K := observableKrylovMatrix benchmarkA benchmarkB 1
  let M := delayEvalMatrix benchmarkC τ
  let S : Submodule ℝ (Fin 2 × Fin 2 → ℝ) := (LinearMap.range Kᵀ.mulVecLin).map M.mulVecLin
  have hfinS : Module.finrank ℝ S ≤ 3 := by
    have hK_rank : K.rank = Module.finrank ℝ (observableKrylov benchmarkA benchmarkB 1) := by
      rw [observableKrylov_eq_range_mulVecLin]; rfl
    calc
      Module.finrank ℝ S ≤ Module.finrank ℝ (LinearMap.range Kᵀ.mulVecLin) :=
        Submodule.finrank_map_le M.mulVecLin _
      _ = K.rank := Matrix.rank_transpose K
      _ = 3 := hK_rank.trans finrank_observableKrylov_benchmark_one
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    have h4 : Module.finrank ℝ S = 4 := by rw [htop, finrank_top, Module.finrank_pi]; simp
    omega
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  obtain ⟨v, hvT, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hS_ne_top (eq_top_of_isCompl_bot (hbot ▸ hST)))
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv_ne
  let projT : (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] T := T.projectionOnto S hST.symm
  let α : (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj p₀).comp ((Submodule.subtype T).comp projT)
  have hα_vanish : ∀ z ∈ S, α z = 0 := fun z hz ↦ by
    have hproj0 : projT z = 0 := Submodule.projectionOnto_apply_right hST.symm ⟨z, hz⟩
    simp [α, hproj0]
  have hα_v : α v ≠ 0 := by
    have hproj_v : projT v = ⟨v, hvT⟩ := Submodule.projectionOnto_apply_left hST.symm ⟨v, hvT⟩
    simpa [α, hproj_v] using hp₀
  have hex_single : ∃ p₁ : Fin 2 × Fin 2, α (Pi.single p₁ 1) ≠ 0 := by
    by_contra! hall
    have hv_decomp : v = ∑ p : Fin 2 × Fin 2, v p • Pi.single p 1 := by
      ext q; simp [Pi.single_apply]
    exact hα_v (by rw [hv_decomp, map_sum]; exact Finset.sum_eq_zero fun p _ ↦ by simp [hall p])
  obtain ⟨p₁, hp₁⟩ := hex_single
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := delayWeightsOfInvertible benchmarkC τ
  let ΔW : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k i j ↦ if i = 0 then α (Pi.single (k, j) 1) else 0
  let W' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ W k + ΔW k
  refine ⟨W, W', ?_, fun y hy t ↦ deriv_eq_sum_delayWeightsOfInvertible hBA hdet hy t, ?_⟩
  · intro heq
    have h0 := congrArg (fun M' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ ↦ M' p₁.1 0 p₁.2) heq
    dsimp only [W', ΔW] at h0
    change W p₁.1 0 p₁.2 = W p₁.1 0 p₁.2 + α (Pi.single p₁ 1) at h0
    exact hp₁ (by linarith)
  · intro y hy t
    rcases (mem_observableTrajectorySpace_iff benchmarkA benchmarkB y).mp hy with ⟨u, hu, hy_eq⟩
    let y_t : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ linearObsMap benchmarkB (u (t + s))
    have hy_t : y_t ∈ observableTrajectorySpace benchmarkA benchmarkB :=
      mem_observableTrajectorySpace_of_isTrajectory benchmarkB (hu.shift t)
    let z : Fin 2 × Fin 2 → ℝ := fun p ↦ (y_t (0 - τ p.1)).ofLp p.2
    have hzS : z ∈ S := by
      refine ⟨augmentedObsState y_t 1 0, ⟨(u t).ofLp, ?_⟩, ?_⟩
      · have heq_u : (u t).ofLp = ((fun s ↦ u (t + s)) 0).ofLp := by simp
        rw [Matrix.mulVecLin_apply, heq_u,
          observableKrylovMatrix_transpose_mulVec_eq_augmentedObsState benchmarkB (hu.shift t) 0]
      · ext p; exact delayEvalMatrix_mulVec_augmentedObsState hBA hy_t τ 0 p
    have hnull : ∑ k : Fin 2, WithLp.toLp 2 (ΔW k *ᵥ (y (t - τ k)).ofLp) = 0 := by
      ext i; fin_cases i
      · have hyt_eq : ∀ k : Fin 2, y (t - τ k) = y_t (0 - τ k) := fun k ↦ by
          simp [hy_eq, y_t, sub_eq_add_neg]
        have hsum0 : (∑ k : Fin 2, WithLp.toLp 2 (ΔW k *ᵥ (y (t - τ k)).ofLp)).ofLp 0 =
            α (∑ p : Fin 2 × Fin 2, z p • Pi.single p 1) := by
          rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, ΔW, ↓reduceIte, map_smul, smul_eq_mul, z, hyt_eq k]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hdecomp : (∑ p : Fin 2 × Fin 2, z p • Pi.single p 1) = z := by
          ext q; simp [Pi.single_apply]
        change (∑ k : Fin 2, WithLp.toLp 2 (ΔW k *ᵥ (y (t - τ k)).ofLp)).ofLp 0 = 0
        rw [hsum0, hdecomp]; exact hα_vanish z hzS
      · simp [ΔW, Matrix.mulVec, dotProduct]
    rw [deriv_eq_sum_delayWeightsOfInvertible hBA hdet hy t,
      ← add_zero (∑ k : Fin 2, WithLp.toLp 2 (W k *ᵥ (y (t - τ k)).ofLp)), ← hnull,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ext i; simp [W', Matrix.add_mulVec]

end VectorDiscreteDelay

section ScalarDiscreteDelay

/-- Observation matrix $B = b^\top \in \mathbb{R}^{1 \times n}$ (Eq. (13)). -/
@[nolint defsWithUnderscore]
def scalarObsMatrix {n : ℕ} (b : Fin n → ℝ) : Matrix (Fin 1) (Fin n) ℝ := fun _ j ↦ b j

/-- Unfolding identity for `scalarObsMatrix`. -/
theorem scalarObsMatrix_def {n : ℕ} (b : Fin n → ℝ) :
    scalarObsMatrix b = fun _ j ↦ b j := by rfl

/-- Entry evaluation of `scalarObsMatrix`. -/
@[simp, grind =]
theorem scalarObsMatrix_apply {n : ℕ} (b : Fin n → ℝ) (i : Fin 1) (j : Fin n) :
    scalarObsMatrix b i j = b j := by rfl

/-- For $b \ne 0$, the stabilized observable Krylov subspace has $\dim \mathcal{V}_r = r + 1$. -/
theorem finrank_observableKrylov_scalar_eq_succ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ} (hb : b ≠ 0) :
    Module.finrank ℝ
      (observableKrylov A (scalarObsMatrix b) (stabilizationIndex A (scalarObsMatrix b))) =
      stabilizationIndex A (scalarObsMatrix b) + 1 := by
  let B := scalarObsMatrix b
  let r := stabilizationIndex A B
  change Module.finrank ℝ (observableKrylov A B r) = r + 1
  have hrk1 : B.rank = 1 := by
    have hle : B.rank ≤ 1 := B.rank_le_height
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
    have hne : B.rank ≠ 0 := fun h0 ↦ hj₀ <| by
      have hmem : B.mulVecLin (Pi.single j₀ 1) ∈ (⊥ : Submodule ℝ (Fin 1 → ℝ)) :=
        (Submodule.finrank_eq_zero.mp h0) ▸ LinearMap.mem_range_self B.mulVecLin (Pi.single j₀ 1)
      simpa [B] using congrFun ((Submodule.mem_bot ℝ).mp hmem) 0
    omega
  have hlo : 1 + r ≤ Module.finrank ℝ (observableKrylov A B r) := by
    simpa [finrank_observableKrylov_zero_eq_rank, hrk1] using
      finrank_observableKrylov_zero_add_le_of_le A B (le_refl r)
  have hhi : Module.finrank ℝ (observableKrylov A B r) ≤ r + 1 := by
    rw [observableKrylov_eq_range_mulVecLin]
    exact (LinearMap.finrank_range_le _).trans (by simp [mul_comm])
  omega

/-- Basis evaluation matrix $M(\tau) = [\psi_j(-\tau_i)]$. -/
@[nolint defsWithUnderscore]
def scalarBasisEvalMatrix {r : ℕ}
    (ψ : Fin (r + 1) → (ℝ → EuclideanSpace ℝ (Fin 1))) (τ : Fin (r + 1) → ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j ↦ (ψ j (-τ i)) 0

/-- Unfolding identity for `scalarBasisEvalMatrix`. -/
theorem scalarBasisEvalMatrix_def {r : ℕ}
    (ψ : Fin (r + 1) → (ℝ → EuclideanSpace ℝ (Fin 1))) (τ : Fin (r + 1) → ℝ) :
    scalarBasisEvalMatrix ψ τ = fun i j ↦ (ψ j (-τ i)) 0 := by rfl

/-- Entry evaluation of `scalarBasisEvalMatrix`. -/
@[simp, grind =]
theorem scalarBasisEvalMatrix_apply {r : ℕ}
    (ψ : Fin (r + 1) → (ℝ → EuclideanSpace ℝ (Fin 1))) (τ : Fin (r + 1) → ℝ)
    (i j : Fin (r + 1)) : scalarBasisEvalMatrix ψ τ i j = (ψ j (-τ i)) 0 := by rfl

/-- Invertibility of $M(\tau) = [\psi_j(-\tau_i)]$ for linearly independent
$\psi_0, \dots, \psi_r \in \mathcal{S}$ whenever $\det M_{\mathrm{comp}}(\tau) \ne 0$. -/
theorem scalarBasisEvalMatrix_det_ne_zero_of_delayEvalMatrix_det_ne_zero {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {C : Fin (r + 1) → Matrix (Fin 1) (Fin 1) ℝ}
    (hC : scalarObsMatrix b * A ^ (r + 1) =
      ∑ k : Fin (r + 1), C k * (scalarObsMatrix b * A ^ (k : ℕ)))
    {ψ : Fin (r + 1) → (ℝ → EuclideanSpace ℝ (Fin 1))}
    (hlin : LinearIndependent ℝ ψ)
    (hψ : ∀ j : Fin (r + 1), ψ j ∈ observableTrajectorySpace A (scalarObsMatrix b))
    {τ : Fin (r + 1) → ℝ} (hdet : (delayEvalMatrix C τ).det ≠ 0) :
    (scalarBasisEvalMatrix ψ τ).det ≠ 0 := by
  let Mred : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun i k ↦ delayEvalMatrix C τ (i, 0) (k, 0)
  let Baug : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun k j ↦ augmentedObsState (ψ j) r 0 (k, 0)
  have hprod : scalarBasisEvalMatrix ψ τ = Mred * Baug := by
    ext i j
    have hsub := congrFun (obs_sub_eq_delayKernelMatrix_mulVec hC (hψ j) 0 (τ i)) 0
    rw [scalarBasisEvalMatrix_apply, Matrix.mul_apply, ← zero_sub (τ i), hsub,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single 0]
    · simp [Mred, Baug, delayKernelMatrix_apply, delayEvalMatrix_apply]
    · exact fun l _ hl ↦ absurd (Subsingleton.elim l 0) hl
    · exact fun hmem ↦ absurd (Finset.mem_univ 0) hmem
  have hMred_det : Mred.det ≠ 0 := by
    let e : Fin (r + 1) × Fin 1 ≃ Fin (r + 1) :=
      (Equiv.prodCongrRight fun _ ↦ finOneEquiv).trans (Equiv.prodPUnit (Fin (r + 1)))
    have hre : Matrix.reindex e e (delayEvalMatrix C τ) = Mred := by
      ext i k; simp [Matrix.reindex_apply, e, Mred, Subsingleton.elim _ (0 : Fin 1)]
    rw [← hre, Matrix.det_reindex]; exact mul_ne_zero (by simp) hdet
  have hBaug_det : Baug.det ≠ 0 := by
    by_contra h0
    obtain ⟨c, hc_ne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let φ : ℝ → EuclideanSpace ℝ (Fin 1) := ∑ j : Fin (r + 1), c j • ψ j
    have hφ_mem : φ ∈ observableTrajectorySpace A (scalarObsMatrix b) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (hψ j)
    have hφ_aug : augmentedObsState φ r 0 = 0 := by
      ext ⟨k, l⟩; obtain rfl : l = 0 := Subsingleton.elim l 0
      have hiter_sum : iteratedDeriv (k : ℕ) φ 0 =
          ∑ j : Fin (r + 1), c j • iteratedDeriv (k : ℕ) (ψ j) 0 := by
        have hfun : φ = ∑ j : Fin (r + 1), fun y ↦ c j • ψ j y := by ext x; simp [φ]
        rw [hfun, iteratedDeriv_sum fun j _ ↦
          ((contDiff_infty.mp (contDiff_of_mem_observableTrajectorySpace (hψ j)) (k : ℕ)).const_smul
            (c j)).contDiffAt]
        exact Finset.sum_congr rfl fun j _ ↦ iteratedDeriv_const_smul_field (c j) (ψ j)
      have hlin_iter : iteratedDeriv (k : ℕ) φ 0 0 =
          ∑ j : Fin (r + 1), c j * iteratedDeriv (k : ℕ) (ψ j) 0 0 := by
        rw [hiter_sum, WithLp.ofLp_sum, Finset.sum_apply]; simp [smul_eq_mul]
      simpa [Baug, augmentedObsState_apply, Matrix.mulVec, dotProduct, mul_comm, hlin_iter]
        using congrFun hc k
    have hφ_zero : φ = 0 := by
      ext s l; obtain rfl : l = 0 := Subsingleton.elim l 0
      have hs := congrFun (obs_sub_eq_delayKernelMatrix_mulVec hC hφ_mem 0 (-s)) 0
      rwa [sub_neg_eq_add, zero_add, hφ_aug, Matrix.mulVec_zero] at hs
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hlin c hφ_zero))
  rw [hprod, Matrix.det_mul]; exact mul_ne_zero hMred_det hBaug_det

/-- Theorem 3.6 (Scalar discrete delay representation): for $b \ne 0$
and almost every $0 \le \tau_0 < \cdots < \tau_r$ ($r := \mathrm{stabilizationIndex}(A, b^\top)$),
there exist unique $w_0, \dots, w_r \in \mathbb{R}$ with
$\dot{y}(t) = \sum_{k=0}^r w_k y(t - \tau_k)$ for all $y \in \mathcal{S}$. -/
theorem scalar_discrete_delay_representation {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ} (hb : b ≠ 0) :
    let B := scalarObsMatrix b
    let r := stabilizationIndex A B
    ∀ᵐ τ ∂(MeasureTheory.volume.restrict
      {τ : Fin (r + 1) → ℝ | 0 ≤ τ 0 ∧ StrictMono τ}),
      ∃! w : Fin (r + 1) → ℝ,
        ∀ (y : ℝ → EuclideanSpace ℝ (Fin 1)), y ∈ observableTrajectorySpace A B →
          ∀ t : ℝ, deriv y t = ∑ k : Fin (r + 1), w k • y (t - τ k) := by
  dsimp only
  let B := scalarObsMatrix b
  let r := stabilizationIndex A B
  obtain ⟨C, hBA, _⟩ := exists_matrix_closure_of_stabilization A B
  filter_upwards [(ae_delayEvalMatrix_det_ne_zero C).2] with τ hdet
  refine ⟨fun k ↦ delayWeightsOfInvertible C τ k 0 0, ?_, ?_⟩
  · intro y hy t
    rw [deriv_eq_sum_delayWeightsOfInvertible hBA hdet hy t]
    exact Finset.sum_congr rfl fun k _ ↦ by
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [Matrix.mulVec, dotProduct, smul_eq_mul]
  · intro w' hw'
    let W' : Fin (r + 1) → Matrix (Fin 1) (Fin 1) ℝ := fun k _ _ ↦ w' k
    have hW'_rep : ∀ (y : ℝ → EuclideanSpace ℝ (Fin 1)), y ∈ observableTrajectorySpace A B →
        ∀ t : ℝ, deriv y t = ∑ k : Fin (r + 1), WithLp.toLp 2 (W' k *ᵥ (y (t - τ k)).ofLp) := by
      intro y hy t; rw [hw' y hy t]
      exact Finset.sum_congr rfl fun k _ ↦ by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        simp [W', Matrix.mulVec, dotProduct, smul_eq_mul]
    have hfin : Module.finrank ℝ (observableKrylov A B r) = 1 * (r + 1) :=
      (finrank_observableKrylov_scalar_eq_succ A hb).trans (one_mul (r + 1)).symm
    have hWeq := vector_discrete_delay_representation_unique_of_finrank_eq hBA hdet hfin hW'_rep
    ext k; exact congrArg (fun M : Fin (r + 1) → Matrix (Fin 1) (Fin 1) ℝ ↦ M k 0 0) hWeq

end ScalarDiscreteDelay

section ContinuousDelayOperators

private theorem finsetSum_vectorMeasure_apply {α M ι : Type*} [MeasurableSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (μ : ι → MeasureTheory.VectorMeasure α M) (s : Finset ι) (E : Set α) :
    (∑ k ∈ s, μ k) E = ∑ k ∈ s, μ k E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem restrict_finsetSum_vectorMeasure {α M ι : Type*} [MeasurableSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (μ : ι → MeasureTheory.VectorMeasure α M) (s : Finset ι) (E : Set α) :
    (∑ k ∈ s, μ k).restrict E = ∑ k ∈ s, (μ k).restrict E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, MeasureTheory.VectorMeasure.restrict_add, ih]

private theorem vectorMeasure_dirac_integrable {α E M : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedAddCommGroup M]
    (x : α) (v : M) (g : α → E) :
    (MeasureTheory.VectorMeasure.dirac x v).Integrable g := by
  rw [MeasureTheory.VectorMeasure.Integrable, MeasureTheory.VectorMeasure.variation_dirac]
  exact (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure eNorm_ne_top

/-- Finite signed atomic measure $\mu = \sum_{k=0}^r w_k \delta_{\tau_k}$. -/
@[nolint defsWithUnderscore]
noncomputable def atomicSignedMeasure {r : ℕ}
    (w : Fin (r + 1) → ℝ) (τ : Fin (r + 1) → ℝ) : MeasureTheory.SignedMeasure ℝ :=
  ∑ k : Fin (r + 1), MeasureTheory.VectorMeasure.dirac (τ k) (w k)

/-- Unfolding identity for `atomicSignedMeasure`. -/
theorem atomicSignedMeasure_def {r : ℕ} (w : Fin (r + 1) → ℝ) (τ : Fin (r + 1) → ℝ) :
    atomicSignedMeasure w τ =
      ∑ k : Fin (r + 1), MeasureTheory.VectorMeasure.dirac (τ k) (w k) := by rfl

/-- `atomicSignedMeasure w τ` vanishes off $[0, h]$ when $\tau_k \in [0, h]$ for all $k$. -/
theorem atomicSignedMeasure_eq_zero_of_disjoint {r : ℕ}
    (w : Fin (r + 1) → ℝ) (τ : Fin (r + 1) → ℝ) {h : ℝ}
    (hτ : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h) {E : Set ℝ} (hE : Disjoint E (Set.Icc 0 h)) :
    atomicSignedMeasure w τ E = 0 := by
  rw [atomicSignedMeasure_def, finsetSum_vectorMeasure_apply]
  exact Finset.sum_eq_zero fun k _ ↦
    MeasureTheory.VectorMeasure.dirac_apply_of_notMem (Set.disjoint_right.mp hE (hτ k))

/-- Integration against `atomicSignedMeasure w τ` over $[0, h]$ evaluates
$\sum_{k=0}^r w_k g(\tau_k)$. -/
theorem setIntegral_atomicSignedMeasure {r : ℕ}
    (w : Fin (r + 1) → ℝ) (τ : Fin (r + 1) → ℝ) {h : ℝ}
    (hτ : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h) (g : ℝ → ℝ) :
    ∫ᵛ s in Set.Icc 0 h, g s ∂<•(atomicSignedMeasure w τ) = ∑ k : Fin (r + 1), w k * g (τ k) := by
  rw [atomicSignedMeasure_def, restrict_finsetSum_vectorMeasure,
    MeasureTheory.VectorMeasure.integral_finsetSum_vectorMeasure
      fun k _ ↦ (vectorMeasure_dirac_integrable (τ k) (w k) g).restrict]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.VectorMeasure.setIntegral_dirac measurableSet_Icc]; simp [hτ k]

private theorem neg_mem_Icc_neg_zero {h s : ℝ} (hs : s ∈ Set.Icc 0 h) :
    -s ∈ Set.Icc (-h) 0 := ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩

/-- Bounded linear functional $L(\phi) = \sum_{k=0}^r w_k \phi(-\tau_k)$ on $C([-h, 0],
\mathbb{R})$. -/
@[nolint defsWithUnderscore]
noncomputable def delayIntegralCLM {r : ℕ} (w : Fin (r + 1) → ℝ) (τ : Fin (r + 1) → ℝ) (h : ℝ)
    (hτ : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h) : C(Set.Icc (-h) 0, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∑ k : Fin (r + 1), w k * φ ⟨-τ k, neg_mem_Icc_neg_zero (hτ k)⟩
      map_add' := fun φ ψ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
    (∑ k : Fin (r + 1), |w k|)
    (fun φ ↦ (norm_sum_le (Finset.univ : Finset (Fin (r + 1))) _).trans
      ((Finset.sum_le_sum fun k _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (φ.norm_coe_le_norm ⟨-τ k, neg_mem_Icc_neg_zero (hτ k)⟩) (abs_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm))

/-- Evaluation of `delayIntegralCLM` on `historyContinuousMap`. -/
theorem delayIntegralCLM_historyContinuousMap {r : ℕ}
    (w : Fin (r + 1) → ℝ) (τ : Fin (r + 1) → ℝ) (h : ℝ)
    (hτ : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h) {y : ℝ → ℝ} (hy : Continuous y) (t : ℝ) :
    delayIntegralCLM w τ h hτ (historyContinuousMap hy t h) =
      ∑ k : Fin (r + 1), w k * y (t - τ k) := by
  simp [delayIntegralCLM, LinearMap.mkContinuous_apply, historyContinuousMap_apply, sub_eq_add_neg]

/-- Matrix-valued finite signed atomic measure $\mu = \sum_{k=0}^r W_k \delta_{\tau_k}$. -/
@[nolint defsWithUnderscore]
noncomputable def atomicMatrixMeasure {m r : ℕ}
    (W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) :
    MeasureTheory.VectorMeasure ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  ∑ k : Fin (r + 1), MeasureTheory.VectorMeasure.dirac (τ k) (W k)

/-- Unfolding identity for `atomicMatrixMeasure`. -/
theorem atomicMatrixMeasure_def {m r : ℕ}
    (W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) :
    atomicMatrixMeasure W τ =
      ∑ k : Fin (r + 1), MeasureTheory.VectorMeasure.dirac (τ k) (W k) := by rfl

/-- Entrywise evaluation of `atomicMatrixMeasure W τ` recovers `atomicSignedMeasure`. -/
theorem atomicMatrixMeasure_apply_entry {m r : ℕ}
    (W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ)
    (E : Set ℝ) (i j : Fin m) :
    atomicMatrixMeasure W τ E i j = atomicSignedMeasure (fun k ↦ W k i j) τ E := by
  rw [atomicMatrixMeasure_def, atomicSignedMeasure_def,
    finsetSum_vectorMeasure_apply, finsetSum_vectorMeasure_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hmeas : MeasurableSet E
  · by_cases hmem : τ k ∈ E
    · rw [MeasureTheory.VectorMeasure.dirac_apply_of_mem hmeas hmem,
        MeasureTheory.VectorMeasure.dirac_apply_of_mem hmeas hmem]
    · rw [MeasureTheory.VectorMeasure.dirac_apply_of_notMem hmem,
        MeasureTheory.VectorMeasure.dirac_apply_of_notMem hmem]; rfl
  · rw [(MeasureTheory.VectorMeasure.dirac (τ k) (W k)).not_measurable hmeas,
      (MeasureTheory.VectorMeasure.dirac (τ k) (W k i j)).not_measurable hmeas]; rfl

/-- `atomicMatrixMeasure W τ` vanishes off $[0, h]$ when $\tau_k \in [0, h]$ for all $k$. -/
theorem atomicMatrixMeasure_eq_zero_of_disjoint {m r : ℕ}
    (W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) {h : ℝ}
    (hτ : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h) {E : Set ℝ} (hE : Disjoint E (Set.Icc 0 h)) :
    atomicMatrixMeasure W τ E = 0 := by
  rw [atomicMatrixMeasure, finsetSum_vectorMeasure_apply]
  exact Finset.sum_eq_zero fun k _ ↦
    MeasureTheory.VectorMeasure.dirac_apply_of_notMem (Set.disjoint_right.mp hE (hτ k))

/-- Bounded linear operator $L(\phi) = \sum_{k=0}^r W_k \phi(-\tau_k)$ on
$C([-h, 0], \mathbb{R}^m)$. -/
@[nolint defsWithUnderscore]
noncomputable def vectorDelayIntegralCLM {m r : ℕ}
    (W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) (h : ℝ)
    (hτ : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h) :
    C(Set.Icc (-h) 0, EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∑ k : Fin (r + 1),
        WithLp.toLp 2 (W k *ᵥ (φ ⟨-τ k, neg_mem_Icc_neg_zero (hτ k)⟩).ofLp)
      map_add' := fun φ ψ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ext i; simp [Matrix.mulVec_smul] }
    (∑ k : Fin (r + 1), ∑ i : Fin m, ∑ j : Fin m, |W k i j|)
    (fun φ ↦ (norm_sum_le (Finset.univ : Finset (Fin (r + 1))) _).trans
      ((Finset.sum_le_sum fun k _ ↦ by
        let x := φ ⟨-τ k, neg_mem_Icc_neg_zero (hτ k)⟩
        have hvec : ‖WithLp.toLp 2 (W k *ᵥ x.ofLp)‖ ≤ ∑ i : Fin m, |(W k *ᵥ x.ofLp) i| := by
          rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
          exact ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, by
            simpa [Real.norm_eq_abs, sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
              (f := fun i : Fin m ↦ |(W k *ᵥ x.ofLp) i|) (fun _ _ ↦ abs_nonneg _)⟩
        refine hvec.trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
        refine (Finset.abs_sum_le_sum_abs (fun j ↦ W k i j * x.ofLp j) Finset.univ).trans
          ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le x j).trans (φ.norm_coe_le_norm _)) (abs_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm))

/-- Evaluation of `vectorDelayIntegralCLM` on `historyContinuousMap`. -/
theorem vectorDelayIntegralCLM_historyContinuousMap {m r : ℕ}
    (W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ) (h : ℝ)
    (hτ : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : Continuous y) (t : ℝ) :
    vectorDelayIntegralCLM W τ h hτ (historyContinuousMap hy t h) =
      ∑ k : Fin (r + 1), WithLp.toLp 2 (W k *ᵥ (y (t - τ k)).ofLp) := by
  ext i
  simp [vectorDelayIntegralCLM, LinearMap.mkContinuous_apply, historyContinuousMap_apply,
    sub_eq_add_neg]

/-- Every trajectory in the observable trajectory space $\mathcal{S}$ is continuous. -/
theorem continuous_of_mem_observableTrajectorySpace {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) : Continuous y :=
  (contDiff_of_mem_observableTrajectorySpace hy).continuous

/-- Corollary 3.7 (Scalar continuous delay representation): for $b \ne 0$,
there exist $h > 0$, a finite signed atomic measure $\mu$ on $[0, h]$, and
$L \in C([-h, 0], \mathbb{R})^*$ with $\dot{y}(t) = \int_0^h y(t - s)\,d\mu(s) = L(y_{t,h})$. -/
theorem scalar_continuous_delay_representation {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ} (hb : b ≠ 0) :
    let B := scalarObsMatrix b
    ∃ (h : ℝ) (μ : MeasureTheory.SignedMeasure ℝ) (L : C(Set.Icc (-h) 0, ℝ) →L[ℝ] ℝ),
      0 < h ∧
      (∃ (r : ℕ) (w τ : Fin (r + 1) → ℝ),
        (∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h) ∧
        μ = ∑ k : Fin (r + 1), MeasureTheory.VectorMeasure.dirac (τ k) (w k)) ∧
      (∀ E : Set ℝ, Disjoint E (Set.Icc 0 h) → μ E = 0) ∧
      ∀ (y : ℝ → EuclideanSpace ℝ (Fin 1)) (hy : y ∈ observableTrajectorySpace A B) (t : ℝ),
        deriv y t 0 = ∫ᵛ s in Set.Icc 0 h, y (t - s) 0 ∂<•μ ∧
        deriv y t 0 = L (historyContinuousMap
          ((continuous_apply (0 : Fin 1)).comp
            ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
              (continuous_of_mem_observableTrajectorySpace hy))) t h) := by
  dsimp only
  let B := scalarObsMatrix b
  let r := stabilizationIndex A B
  let U : Set (Fin (r + 1) → ℝ) :=
    Set.pi Set.univ fun k : Fin (r + 1) ↦ Set.Ioo (k.val : ℝ) (k.val + 1 : ℝ)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_ne : U.Nonempty := ⟨fun k : Fin (r + 1) ↦ (k.val : ℝ) + 1 / 2, fun k _ ↦ by
    simp only [Set.mem_Ioo]; constructor <;> linarith⟩
  have hU_sub : U ⊆ {τ : Fin (r + 1) → ℝ | 0 ≤ τ 0 ∧ StrictMono τ} := fun τ hτ ↦
    ⟨(show τ 0 ∈ Set.Ioo (0 : ℝ) 1 by simpa using hτ 0 (Set.mem_univ 0)).1.le, fun i j hij ↦ by
      have hij_cast : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
      push_cast at hij_cast; linarith [(hτ i (Set.mem_univ i)).2, (hτ j (Set.mem_univ j)).1]⟩
  have : (MeasureTheory.ae (MeasureTheory.volume.restrict U)).NeBot :=
    MeasureTheory.ae_neBot.mpr fun h0 ↦ (hU_open.measure_pos MeasureTheory.volume hU_ne).ne'
      (MeasureTheory.Measure.restrict_eq_zero.mp h0)
  have haeU := Filter.Eventually.filter_mono
    (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hU_sub le_rfl))
    (scalar_discrete_delay_representation A hb)
  obtain ⟨τ, hτU, w, hw, _⟩ :=
    ((MeasureTheory.ae_restrict_mem hU_open.measurableSet).and haeU).exists
  let h : ℝ := (r : ℝ) + 1
  have hτ_mem : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h := fun k ↦ by
    have hk := hτU k (Set.mem_univ k)
    have hk_le : (k.val : ℝ) + 1 ≤ h := by dsimp only [h]; exact_mod_cast (Nat.succ_le_of_lt k.isLt)
    exact ⟨(Nat.cast_nonneg k.val).trans hk.1.le, hk.2.le.trans hk_le⟩
  refine ⟨h, atomicSignedMeasure w τ, delayIntegralCLM w τ h hτ_mem, by positivity,
    ⟨r, w, τ, hτ_mem, rfl⟩,
    fun E hE ↦ atomicSignedMeasure_eq_zero_of_disjoint w τ hτ_mem hE, fun y hy t ↦ ?_⟩
  have hderiv_sum : deriv y t 0 = ∑ k : Fin (r + 1), w k * y (t - τ k) 0 := by
    simpa [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hw y hy t)
  exact ⟨by rw [hderiv_sum, setIntegral_atomicSignedMeasure w τ hτ_mem (fun s ↦ y (t - s) 0)],
    by rw [hderiv_sum, delayIntegralCLM_historyContinuousMap w τ h hτ_mem _ t]; rfl⟩

/-- Corollary 3.9 (Vector continuous delay representation): there exist
$h > 0$, a matrix-valued finite signed atomic measure $\mu$ (with compatible entrywise signed
measures $\mu_{ij}$) on $[0, h]$, and $L : C([-h, 0], \mathbb{R}^m) \to \mathbb{R}^m$ with
$\dot{y}(t) = L(y_{t,h})$ and $\dot{y}_i(t) = \sum_{j=1}^m \int_0^h y_j(t - s)\,d\mu_{ij}(s)$. -/
theorem vector_continuous_delay_representation {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (h : ℝ)
      (μ : MeasureTheory.VectorMeasure ℝ (Matrix (Fin m) (Fin m) ℝ))
      (μ_entry : Fin m → Fin m → MeasureTheory.SignedMeasure ℝ)
      (L : C(Set.Icc (-h) 0, EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      0 < h ∧
      (∃ (r : ℕ) (W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (τ : Fin (r + 1) → ℝ),
        (∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h) ∧
        μ = ∑ k : Fin (r + 1), MeasureTheory.VectorMeasure.dirac (τ k) (W k)) ∧
      (∀ E : Set ℝ, ∀ i j : Fin m, μ E i j = μ_entry i j E) ∧
      (∀ E : Set ℝ, Disjoint E (Set.Icc 0 h) → μ E = 0 ∧ ∀ i j, μ_entry i j E = 0) ∧
      ∀ (y : ℝ → EuclideanSpace ℝ (Fin m)) (hy : y ∈ observableTrajectorySpace A B) (t : ℝ),
        (∀ i : Fin m, (deriv y t).ofLp i =
          ∑ j : Fin m, ∫ᵛ s in Set.Icc 0 h, (y (t - s)).ofLp j ∂<•(μ_entry i j)) ∧
        deriv y t =
          L (historyContinuousMap (continuous_of_mem_observableTrajectorySpace hy) t h) := by
  let r := stabilizationIndex A B
  obtain ⟨C, hBA, _⟩ := exists_matrix_closure_of_stabilization A B
  obtain ⟨τ, hmono, hτ0, hdet⟩ := exists_delayEvalMatrix_det_ne_zero C
  let W : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ := delayWeightsOfInvertible C τ
  let h : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty τ)
  have hτ_mem : ∀ k : Fin (r + 1), τ k ∈ Set.Icc 0 h := fun k ↦
    ⟨hτ0.trans (hmono.monotone (Fin.zero_le k)),
      (Finset.le_sup' τ (Finset.mem_univ k)).trans (le_max_right 1 _)⟩
  refine ⟨h, atomicMatrixMeasure W τ, fun i j ↦ atomicSignedMeasure (fun k ↦ W k i j) τ,
    vectorDelayIntegralCLM W τ h hτ_mem, lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    ⟨r, W, τ, hτ_mem, rfl⟩,
    fun E i j ↦ atomicMatrixMeasure_apply_entry W τ E i j,
    fun E hE ↦ ⟨atomicMatrixMeasure_eq_zero_of_disjoint W τ hτ_mem hE,
      fun i j ↦ atomicSignedMeasure_eq_zero_of_disjoint (fun k ↦ W k i j) τ hτ_mem hE⟩,
    fun y hy t ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · rw [congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i)
      (deriv_eq_sum_delayWeightsOfInvertible hBA hdet hy t), WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [setIntegral_atomicSignedMeasure (fun k ↦ W k i _) τ hτ_mem
      (fun s ↦ (y (t - s)).ofLp _)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [W]; simp [Matrix.mulVec, dotProduct]
  · rw [deriv_eq_sum_delayWeightsOfInvertible hBA hdet hy t,
      vectorDelayIntegralCLM_historyContinuousMap W τ h hτ_mem _ t]

end ContinuousDelayOperators

end Papers.arxiv_2603_20641
