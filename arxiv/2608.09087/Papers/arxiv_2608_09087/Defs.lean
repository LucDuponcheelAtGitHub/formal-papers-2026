module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09087.Topologies
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Order

/-!
# Joint State Space, Coupled Drift, and Quadratic Lyapunov Generator Bounds

This module formalizes the `K`-agent `d`-dimensional joint Euclidean state space, agent slice and
Kronecker product operators, isotropic strongly convex self-decay loss, coupled affine drift and
Lipschitz/linear-growth bounds, the joint quadratic Lyapunov function and its smoothness and
radial unboundedness properties, the exact multivariate diffusion generator action and Kronecker
coupling decomposition, symmetric-part numerical range coupling and generator upper bounds,
per-epoch weight-proof vacuity and asymptotic slack divergence, and explicit finite-dimensional
counterexamples for `arXiv:2608.09087v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix InnerProductSpace Kronecker ContDiff

/-! ### Joint State Space, Agent Slicing, and Tensor Modes -/

/-- Joint state space `ℝ^{K × d}` of `K` agents with `d`-dimensional weight vectors. -/
@[nolint defsWithUnderscore]
abbrev JointState (K d : ℕ) : Type := EuclideanSpace ℝ (Fin K × Fin d)

/-- Any admissible interaction matrix on a positive number of agents satisfies `2 ≤ K`. -/
theorem IsAdmissibleAdjacency.two_le {K : ℕ} (hK : 0 < K) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) : 2 ≤ K := by
  by_contra hlt; have hK1 : K = 1 := by omega
  subst hK1; have hsum := hA.row_sum_eq_one 0; simp [hA.diag_eq_zero 0] at hsum

/-- When `0 < K` and `0 < d`, the cobounded filter on `JointState K d` is nontrivial. -/
theorem cobounded_jointState_neBot {K d : ℕ} (hK : 0 < K) (hd : 0 < d) :
    (Bornology.cobounded (JointState K d)).NeBot := by
  let p₀ : Fin K × Fin d := (⟨0, hK⟩, ⟨0, hd⟩)
  have : Nontrivial (JointState K d) := ⟨0, EuclideanSpace.single p₀ 1, fun h ↦ by
    have h1 := congr_arg (fun v : JointState K d ↦ v.ofLp p₀) h; simp [p₀] at h1⟩
  infer_instance

/-- Weight vector `W^k ∈ ℝ^d` of agent `k` extracted from a joint state `w`. -/
@[nolint defsWithUnderscore]
noncomputable def agentSlice {K d : ℕ} (w : JointState K d) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ w.ofLp (k, i))

/-- Definitional expansion of `agentSlice`. -/
theorem agentSlice_def {K d : ℕ} (w : JointState K d) (k : Fin K) :
    agentSlice w k = WithLp.toLp 2 (fun i ↦ w.ofLp (k, i)) := by rfl

/-- Coordinate evaluation of `agentSlice w k`. -/
@[simp] theorem agentSlice_apply {K d : ℕ} (w : JointState K d) (k : Fin K) (i : Fin d) :
    (agentSlice w k).ofLp i = w.ofLp (k, i) := by rfl

/-- Two joint states are equal if all of their per-agent slices coincide. -/
theorem jointState_ext_agentSlice {K d : ℕ} {w v : JointState K d}
    (h : ∀ k : Fin K, agentSlice w k = agentSlice v k) : w = v := by
  ext ⟨k, i⟩; exact congr_arg (fun u ↦ u.ofLp i) (h k)

/-- Slicing the zero joint state yields zero on every agent. -/
@[simp] theorem agentSlice_zero {K d : ℕ} (k : Fin K) :
    agentSlice (0 : JointState K d) k = 0 := by ext i; rfl

/-- Agent slicing preserves vector addition. -/
@[simp] theorem agentSlice_add {K d : ℕ} (w v : JointState K d) (k : Fin K) :
    agentSlice (w + v) k = agentSlice w k + agentSlice v k := by ext i; rfl

/-- Agent slicing preserves real scalar multiplication. -/
@[simp] theorem agentSlice_smul {K d : ℕ} (c : ℝ) (w : JointState K d) (k : Fin K) :
    agentSlice (c • w) k = c • agentSlice w k := by ext i; rfl

/-- Agent slicing commutes with negation. -/
@[simp] theorem agentSlice_neg {K d : ℕ} (w : JointState K d) (k : Fin K) :
    agentSlice (-w) k = -agentSlice w k := by ext i; rfl

/-- Agent slicing preserves vector subtraction. -/
@[simp] theorem agentSlice_sub {K d : ℕ} (w v : JointState K d) (k : Fin K) :
    agentSlice (w - v) k = agentSlice w k - agentSlice v k := by ext i; rfl

/-- Joint state assembled from per-agent weight vectors `u : Fin K → ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def jointOfSlices {K d : ℕ}
    (u : Fin K → EuclideanSpace ℝ (Fin d)) : JointState K d :=
  WithLp.toLp 2 (fun p ↦ (u p.1).ofLp p.2)

/-- Definitional expansion of `jointOfSlices`. -/
theorem jointOfSlices_def {K d : ℕ} (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    jointOfSlices u = WithLp.toLp 2 (fun p ↦ (u p.1).ofLp p.2) := by rfl

/-- Coordinate evaluation of `jointOfSlices u`. -/
@[simp] theorem jointOfSlices_apply {K d : ℕ} (u : Fin K → EuclideanSpace ℝ (Fin d))
    (p : Fin K × Fin d) : (jointOfSlices u).ofLp p = (u p.1).ofLp p.2 := by rfl

/-- Extracting agent `k` from `jointOfSlices u` recovers `u k`. -/
@[simp] theorem agentSlice_jointOfSlices {K d : ℕ}
    (u : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    agentSlice (jointOfSlices u) k = u k := by ext i; rfl

/-- Reassembling the per-agent slices of `w` recovers `w`. -/
@[simp] theorem jointOfSlices_agentSlice {K d : ℕ} (w : JointState K d) :
    jointOfSlices (agentSlice w) = w := by ext ⟨k, i⟩; rfl

/-- Assembling identically zero slices yields the zero joint state. -/
@[simp] theorem jointOfSlices_zero {K d : ℕ} :
    jointOfSlices (0 : Fin K → EuclideanSpace ℝ (Fin d)) = 0 := by ext ⟨k, i⟩; rfl

/-- Assembling slices preserves pointwise addition. -/
@[simp] theorem jointOfSlices_add {K d : ℕ} (u v : Fin K → EuclideanSpace ℝ (Fin d)) :
    jointOfSlices (u + v) = jointOfSlices u + jointOfSlices v := by ext ⟨k, i⟩; rfl

/-- Assembling slices preserves scalar multiplication. -/
@[simp] theorem jointOfSlices_smul {K d : ℕ} (c : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    jointOfSlices (c • u) = c • jointOfSlices u := by ext ⟨k, i⟩; rfl

/-- Squared Euclidean norm of a joint state equals the sum of squared agent slice norms. -/
theorem norm_sq_eq_sum_agentSlice {K d : ℕ} (w : JointState K d) :
    ‖w‖ ^ 2 = ∑ k : Fin K, ‖agentSlice w k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Every individual agent slice has norm at most the joint state norm. -/
theorem norm_agentSlice_le {K d : ℕ} (w : JointState K d) (k : Fin K) :
    ‖agentSlice w k‖ ≤ ‖w‖ := by
  have hsq : ‖agentSlice w k‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_sum_agentSlice]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖agentSlice w j‖) (Finset.mem_univ k)
  nlinarith [norm_nonneg (agentSlice w k), norm_nonneg w]

/-- Euclidean inner product on `JointState K d` decomposes as the sum of agent inner products. -/
theorem inner_eq_sum_agentSlice {K d : ℕ} (w v : JointState K d) :
    ⟪w, v⟫_ℝ = ∑ k : Fin K, ⟪agentSlice w k, agentSlice v k⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.inner_apply]; rfl

/-- Linear isometry equivalence between `JointState K d` and the `ℓ²` product of `K` copies of
`ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def jointSliceEquiv (K d : ℕ) :
    JointState K d ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)) where
  toFun w := WithLp.toLp 2 (agentSlice w)
  invFun u := jointOfSlices u.ofLp
  map_add' w v := by ext k i; rfl
  map_smul' c w := by ext k i; rfl
  left_inv w := jointOfSlices_agentSlice w
  right_inv u := by ext k i; rfl
  norm_map' w := by
    dsimp only
    have hsq : ‖(WithLp.toLp 2 (agentSlice w) :
        PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, norm_sq_eq_sum_agentSlice]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Forward action of `jointSliceEquiv` on agent `k`. -/
@[simp] theorem jointSliceEquiv_apply {K d : ℕ} (w : JointState K d) (k : Fin K) :
    (jointSliceEquiv K d w).ofLp k = agentSlice w k := by rfl

/-- Inverse action of `jointSliceEquiv`. -/
@[simp] theorem jointSliceEquiv_symm_apply {K d : ℕ}
    (u : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d))) :
    (jointSliceEquiv K d).symm u = jointOfSlices u.ofLp := by rfl

/-- Tensor-product joint state `ζ ⊗ u` whose `k`-th slice is `ζ k • u`. -/
@[nolint defsWithUnderscore]
noncomputable def kronVec {K d : ℕ} (ζ : Fin K → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : JointState K d :=
  WithLp.toLp 2 (fun p ↦ ζ p.1 * u.ofLp p.2)

/-- Definitional expansion of `kronVec`. -/
theorem kronVec_def {K d : ℕ} (ζ : Fin K → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    kronVec ζ u = WithLp.toLp 2 (fun p ↦ ζ p.1 * u.ofLp p.2) := by rfl

/-- Coordinate evaluation of `kronVec ζ u`. -/
@[simp] theorem kronVec_apply {K d : ℕ} (ζ : Fin K → ℝ) (u : EuclideanSpace ℝ (Fin d))
    (p : Fin K × Fin d) : (kronVec ζ u).ofLp p = ζ p.1 * u.ofLp p.2 := by rfl

/-- Agent `k` slice of `kronVec ζ u` equals `ζ k • u`. -/
@[simp] theorem agentSlice_kronVec {K d : ℕ} (ζ : Fin K → ℝ) (u : EuclideanSpace ℝ (Fin d))
    (k : Fin K) : agentSlice (kronVec ζ u) k = ζ k • u := by ext i; rfl

/-- Squared norm of `kronVec ζ u` factors as `(ζ ⬝ᵥ ζ) * ‖u‖ ^ 2`. -/
theorem norm_sq_kronVec {K d : ℕ} (ζ : Fin K → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖kronVec ζ u‖ ^ 2 = (ζ ⬝ᵥ ζ) * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_sum_agentSlice]
  have hterm : ∀ k : Fin K, ‖agentSlice (kronVec ζ u) k‖ ^ 2 = (ζ k * ζ k) * ‖u‖ ^ 2 := fun k ↦ by
    rw [agentSlice_kronVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq]
  simp only [hterm, ← Finset.sum_mul, dotProduct]

/-! ### Isotropic Quadratic Loss, Coupled Drift, and Kronecker Operators -/

/-- Isotropic quadratic self-decay loss `(1 / 2) * α_self * ‖u‖ ^ 2` on `ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def agentLoss {d : ℕ} (α_self : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * α_self * ‖u‖ ^ 2

/-- Definitional expansion of `agentLoss`. -/
theorem agentLoss_def {d : ℕ} (α_self : ℝ) :
    agentLoss (d := d) α_self = fun u ↦ (1 / 2 : ℝ) * α_self * ‖u‖ ^ 2 := by rfl

/-- Pointwise evaluation of `agentLoss`. -/
@[simp] theorem agentLoss_apply {d : ℕ} (α_self : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    agentLoss α_self u = (1 / 2 : ℝ) * α_self * ‖u‖ ^ 2 := by rfl

/-- The quadratic self-decay loss `agentLoss α_self` is `α_self`-strongly convex on `ℝ^d`. -/
theorem strongConvexOn_agentLoss {d : ℕ} (α_self : ℝ) :
    StrongConvexOn Set.univ α_self (agentLoss (d := d) α_self) := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun u : EuclideanSpace ℝ (Fin d) ↦
      agentLoss α_self u - α_self / 2 * ‖u‖ ^ 2) = fun _ ↦ 0 := by
    ext u; simp [agentLoss_apply]; ring
  rw [hzero]; exact convexOn_const 0 convex_univ

/-- Euclidean Riesz gradient of `agentLoss α_self` equals `α_self • u`. -/
theorem eucGrad_agentLoss {d : ℕ} (α_self : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucGrad (agentLoss α_self) u = α_self • u := by
  apply ext_inner_right ℝ; intro v
  rw [ProbabilityTheory.inner_eucGrad]
  have hfd : HasFDerivAt (agentLoss (d := d) α_self)
      (((1 / 2 : ℝ) * α_self) • (2 • innerSL ℝ u)) u := by
    simpa [agentLoss_def] using
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul ((1 / 2 : ℝ) * α_self)
  rw [hfd.fderiv]; simp [inner_smul_left]; ring

/-- General coupled drift `μ^k(W) = -∇L_k(W^k) + γ ∑_j A_{kj} (Φ - W^j)` of agent `k`. -/
@[nolint defsWithUnderscore]
noncomputable def agentDriftFromLoss {K d : ℕ}
    (L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  -ProbabilityTheory.eucGrad (L k) (agentSlice w k) +
    γ • ∑ j : Fin K, A k j • (Φ - agentSlice w j)

/-- Definitional expansion of `agentDriftFromLoss`. -/
theorem agentDriftFromLoss_def {K d : ℕ} (L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) :
    agentDriftFromLoss L γ A Φ = fun w k ↦
      -ProbabilityTheory.eucGrad (L k) (agentSlice w k) +
        γ • ∑ j : Fin K, A k j • (Φ - agentSlice w j) := by rfl

/-- Pointwise evaluation of `agentDriftFromLoss`. -/
@[simp] theorem agentDriftFromLoss_apply {K d : ℕ}
    (L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) (k : Fin K) :
    agentDriftFromLoss L γ A Φ w k =
      -ProbabilityTheory.eucGrad (L k) (agentSlice w k) +
        γ • ∑ j : Fin K, A k j • (Φ - agentSlice w j) := by rfl

/-- Coupled linear-quadratic drift `μ^k(W) = -α_self W^k + γ ∑_j A_{kj} (Φ - W^j)` of agent `k`. -/
@[nolint defsWithUnderscore]
noncomputable def agentDrift {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  -(α_self • agentSlice w k) + γ • ∑ j : Fin K, A k j • (Φ - agentSlice w j)

/-- Definitional expansion of `agentDrift`. -/
theorem agentDrift_def {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) :
    agentDrift α_self γ A Φ = fun w k ↦
      -(α_self • agentSlice w k) + γ • ∑ j : Fin K, A k j • (Φ - agentSlice w j) := by rfl

/-- Pointwise evaluation of `agentDrift`. -/
@[simp] theorem agentDrift_apply {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) (k : Fin K) :
    agentDrift α_self γ A Φ w k =
      -(α_self • agentSlice w k) + γ • ∑ j : Fin K, A k j • (Φ - agentSlice w j) := by rfl

/-- Under `agentLoss α_self` on every agent, `agentDriftFromLoss` simplifies to `agentDrift`. -/
theorem agentDriftFromLoss_agentLoss_eq {K d : ℕ} (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d)
    (k : Fin K) :
    agentDriftFromLoss (fun _ ↦ agentLoss α_self) γ A Φ w k =
      agentDrift α_self γ A Φ w k := by simp [eucGrad_agentLoss]

/-- Joint linear drift matrix `α_self I_{Kd} + γ (A ⊗ I_d)` on `Fin K × Fin d`. -/
@[nolint defsWithUnderscore]
noncomputable def jointDriftMatrix {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ :=
  α_self • 1 + γ • (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional expansion of `jointDriftMatrix`. -/
theorem jointDriftMatrix_def {K : ℕ} (d : ℕ) (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) :
    jointDriftMatrix d α_self γ A =
      α_self • 1 + γ • (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Kronecker factorization `(α_self I_K + γ A) ⊗ I_d` of `jointDriftMatrix`. -/
theorem jointDriftMatrix_eq_kronecker_one {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) :
    jointDriftMatrix d α_self γ A =
      (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [jointDriftMatrix_def, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker,
    Matrix.one_kronecker_one]

/-- Transpose of `jointDriftMatrix` transposes the interaction matrix `A`. -/
theorem jointDriftMatrix_transpose {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) :
    (jointDriftMatrix d α_self γ A)ᵀ = jointDriftMatrix d α_self γ Aᵀ := by
  rw [jointDriftMatrix_def, jointDriftMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one]

/-- Symmetric part of `jointDriftMatrix` factors as `(α_self I_K + γ symPart A) ⊗ I_d`. -/
theorem symm_jointDriftMatrix_eq_kronecker_one {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) :
    (1 / 2 : ℝ) • (jointDriftMatrix d α_self γ A + (jointDriftMatrix d α_self γ A)ᵀ) =
      (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [jointDriftMatrix_transpose, jointDriftMatrix_eq_kronecker_one,
    jointDriftMatrix_eq_kronecker_one, ← Matrix.add_kronecker, ← Matrix.smul_kronecker]
  congr 1; ext k j; simp [symPart_apply]; ring

/-- When `γ < gammaCert α_self A`, the symmetric part of `jointDriftMatrix` is positive
definite. -/
theorem posDef_symm_jointDriftMatrix_of_lt_gammaCert {K : ℕ} (d : ℕ) (hK : 2 ≤ K)
    {α_self γ : ℝ} (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hlt : γ < gammaCert α_self A) :
    ((1 / 2 : ℝ) • (jointDriftMatrix d α_self γ A + (jointDriftMatrix d α_self γ A)ᵀ)).PosDef := by
  rw [symm_jointDriftMatrix_eq_kronecker_one]
  exact ((lt_gammaCert_iff_posDef hK hα hγ hA).mp hlt).kronecker Matrix.PosDef.one

/-- Coordinatewise action of `A ⊗ I_d` on a joint vector `x : Fin K × Fin d → ℝ`. -/
theorem mulVec_kronecker_one {K d : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : Fin K × Fin d → ℝ) (k : Fin K) (i : Fin d) :
    ((A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) (k, i) = ∑ j : Fin K, A k j * x (j, i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, mul_one]
  have h0 : ∀ l ∈ Finset.univ.erase i,
      A k j * (if i = l then (1 : ℝ) else 0) * x (j, l) = 0 :=
    fun l hl ↦ by simp [Ne.symm (Finset.ne_of_mem_erase hl)]
  rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, add_zero]

/-- Action of `A ⊗ I_d` on a tensor-product mode `kronVec ζ u`. -/
theorem mulVec_kronecker_one_kronVec {K d : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (ζ : Fin K → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (kronVec ζ u).ofLp = (kronVec (A *ᵥ ζ) u).ofLp := by
  ext ⟨k, i⟩; rw [mulVec_kronecker_one, kronVec_apply]
  simp only [kronVec_apply, Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]

/-- Action of `jointDriftMatrix` on `kronVec ζ u` acts on the mode amplitude `ζ` by
`α_self I_K + γ A`. -/
theorem toEuclideanLin_jointDriftMatrix_kronVec {K d : ℕ} (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (ζ : Fin K → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (jointDriftMatrix d α_self γ A).toEuclideanLin (kronVec ζ u) =
      kronVec ((α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A) *ᵥ ζ) u := by
  ext ⟨k, i⟩
  change ((jointDriftMatrix d α_self γ A) *ᵥ (kronVec ζ u).ofLp) (k, i) = _
  rw [jointDriftMatrix_eq_kronecker_one, mulVec_kronecker_one_kronVec]

/-- Constant forcing vector `jointOfSlices (fun k ↦ (γ * ∑_j A_{kj}) • Φ)` in `ℝ^{Kd}`. -/
@[nolint defsWithUnderscore]
noncomputable def jointForcing {K d : ℕ} (γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) : JointState K d :=
  jointOfSlices (fun k ↦ (γ * ∑ j : Fin K, A k j) • Φ)

/-- Definitional expansion of `jointForcing`. -/
theorem jointForcing_def {K d : ℕ} (γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) :
    jointForcing γ A Φ = jointOfSlices (fun k ↦ (γ * ∑ j : Fin K, A k j) • Φ) := by rfl

/-- Agent `k` slice of `jointForcing γ A Φ`. -/
@[simp] theorem agentSlice_jointForcing {K d : ℕ} (γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    agentSlice (jointForcing γ A Φ) k = (γ * ∑ j : Fin K, A k j) • Φ := by
  simp [jointForcing_def]

/-- For an admissible interaction matrix `A`, `jointForcing γ A Φ` lies in the consensus subspace
`γ • kronVec 1 Φ`. -/
theorem jointForcing_eq_kronVec_of_admissible {K d : ℕ} (γ : ℝ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (Φ : EuclideanSpace ℝ (Fin d)) :
    jointForcing γ A Φ = γ • kronVec (fun _ ↦ 1) Φ := by
  apply jointState_ext_agentSlice; intro k; simp [hA.row_sum_eq_one k]

/-- Joint drift vector field `μ(W) = (μ^1(W), ..., μ^K(W))` on `JointState K d`. -/
@[nolint defsWithUnderscore]
noncomputable def jointDrift {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) : JointState K d :=
  jointOfSlices (agentDrift α_self γ A Φ w)

/-- Definitional expansion of `jointDrift`. -/
theorem jointDrift_def {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) :
    jointDrift α_self γ A Φ = fun w ↦ jointOfSlices (agentDrift α_self γ A Φ w) := by rfl

/-- Agent `k` slice of `jointDrift` equals `agentDrift`. -/
@[simp] theorem agentSlice_jointDrift {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) (k : Fin K) :
    agentSlice (jointDrift α_self γ A Φ w) k = agentDrift α_self γ A Φ w k := by
  simp [jointDrift_def]

/-- Affine representation `μ(W) = -(α_self I_{Kd} + γ (A ⊗ I_d)) W + jointForcing γ A Φ`. -/
theorem jointDrift_eq_affine {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) :
    jointDrift α_self γ A Φ w =
      -(jointDriftMatrix d α_self γ A).toEuclideanLin w + jointForcing γ A Φ := by
  ext ⟨k, i⟩
  have hlin : ((jointDriftMatrix d α_self γ A).toEuclideanLin w).ofLp (k, i) =
      α_self * w.ofLp (k, i) + γ * ∑ j : Fin K, A k j * w.ofLp (j, i) := by
    change ((jointDriftMatrix d α_self γ A) *ᵥ w.ofLp) (k, i) = _
    rw [jointDriftMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, mulVec_kronecker_one]
    simp
  have hforce : (jointForcing γ A Φ).ofLp (k, i) = (γ * ∑ j : Fin K, A k j) * Φ.ofLp i := by
    simp [jointForcing_def]
  have hdrift : (jointDrift α_self γ A Φ w).ofLp (k, i) =
      -α_self * w.ofLp (k, i) + γ * ∑ j : Fin K, A k j * (Φ.ofLp i - w.ofLp (j, i)) := by
    change (agentDrift α_self γ A Φ w k).ofLp i = _
    rw [agentDrift_apply]; simp [WithLp.ofLp_smul, WithLp.ofLp_sum]
  change (jointDrift α_self γ A Φ w).ofLp (k, i) =
    -((jointDriftMatrix d α_self γ A).toEuclideanLin w).ofLp (k, i) +
      (jointForcing γ A Φ).ofLp (k, i)
  rw [hdrift, hlin, hforce, mul_assoc]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  ring

/-- Explicit global Lipschitz bound for `jointDrift` with constant `|α_self| + |γ| * ‖A‖_F`. -/
theorem norm_jointDrift_sub_le {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (w v : JointState K d) :
    ‖jointDrift α_self γ A Φ w - jointDrift α_self γ A Φ v‖ ≤
      (|α_self| + |γ| * Real.sqrt (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2)) * ‖w - v‖ := by
  let z : JointState K d := w - v
  let u : JointState K d := jointOfSlices (fun k ↦ ∑ j : Fin K, A k j • agentSlice z j)
  have hdiff : jointDrift α_self γ A Φ w - jointDrift α_self γ A Φ v =
      -(α_self • z) - γ • u := by
    ext ⟨k, i⟩
    change (agentDrift α_self γ A Φ w k).ofLp i - (agentDrift α_self γ A Φ v k).ofLp i =
      -(α_self * (w.ofLp (k, i) - v.ofLp (k, i))) - γ * (u.ofLp (k, i))
    have hu_coord : u.ofLp (k, i) = ∑ j : Fin K, A k j * (w.ofLp (j, i) - v.ofLp (j, i)) := by
      simp [u, z, WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hu_coord, agentDrift_apply, agentDrift_apply]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
      WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_sub,
      agentSlice_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have hu_sq : ‖u‖ ^ 2 ≤ (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2) * ‖z‖ ^ 2 := by
    rw [norm_sq_eq_sum_agentSlice]
    have hk : ∀ k : Fin K, ‖agentSlice u k‖ ^ 2 ≤
        (∑ j : Fin K, A k j ^ 2) * ‖z‖ ^ 2 := fun k ↦ by
      have htri : ‖agentSlice u k‖ ≤ ∑ j : Fin K, |A k j| * ‖agentSlice z j‖ := by
        simpa [u, norm_smul, Real.norm_eq_abs] using
          norm_sum_le Finset.univ (fun j ↦ A k j • agentSlice z j)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin K ↦ |A k j|) (fun j : Fin K ↦ ‖agentSlice z j‖)
      simp only [sq_abs, ← norm_sq_eq_sum_agentSlice] at hcs
      exact hsq1.trans hcs
    exact (Finset.sum_le_sum fun k _ ↦ hk k).trans_eq (Finset.sum_mul _ _ _).symm
  have hF_nn : 0 ≤ ∑ k : Fin K, ∑ j : Fin K, A k j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_norm : ‖u‖ ≤ Real.sqrt (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2) * ‖z‖ := by
    have hrhs_sq : (Real.sqrt (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2) * ‖z‖) ^ 2 =
        (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2) * ‖z‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hF_nn]
    nlinarith [norm_nonneg u,
      mul_nonneg (Real.sqrt_nonneg (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2)) (norm_nonneg z)]
  rw [hdiff]
  calc ‖-(α_self • z) - γ • u‖ ≤ ‖-(α_self • z)‖ + ‖γ • u‖ := norm_sub_le _ _
    _ = |α_self| * ‖z‖ + |γ| * ‖u‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |α_self| * ‖z‖ + |γ| * (Real.sqrt (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2) * ‖z‖) := by
        gcongr
    _ = (|α_self| + |γ| * Real.sqrt (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2)) * ‖w - v‖ := by ring

/-- Global Lipschitz continuity of `jointDrift` on `JointState K d`. -/
theorem exists_lipschitzWith_jointDrift {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) :
    ∃ L : NNReal, LipschitzWith L (jointDrift α_self γ A Φ) := by
  let Lval : ℝ := |α_self| + |γ| * Real.sqrt (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2)
  have hL : 0 ≤ Lval := by positivity
  refine ⟨⟨Lval, hL⟩, LipschitzWith.of_dist_le_mul fun w v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_jointDrift_sub_le α_self γ A Φ w v

/-- Per-agent linear growth bound `‖μ^k(W)‖ ≤ (α_self + γ) * ‖W‖ + γ * Φ_max` under admissible
coupling and bounded meta-parameter. -/
theorem norm_agentDrift_le {K d : ℕ} {α_self γ Φ_max : ℝ} (hα : 0 ≤ α_self) (hγ : 0 ≤ γ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max) (w : JointState K d) (k : Fin K) :
    ‖agentDrift α_self γ A Φ w k‖ ≤ (α_self + γ) * ‖w‖ + γ * Φ_max := by
  rw [agentDrift_apply]
  have hsum : ‖∑ j : Fin K, A k j • (Φ - agentSlice w j)‖ ≤ Φ_max + ‖w‖ := by
    calc ‖∑ j : Fin K, A k j • (Φ - agentSlice w j)‖
        ≤ ∑ j : Fin K, ‖A k j • (Φ - agentSlice w j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin K, A k j * ‖Φ - agentSlice w j‖ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hA.nonneg k j)]
      _ ≤ ∑ j : Fin K, A k j * (Φ_max + ‖w‖) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ((norm_sub_le Φ _).trans
            (add_le_add hΦ (norm_agentSlice_le w j))) (hA.nonneg k j)
      _ = Φ_max + ‖w‖ := by rw [← Finset.sum_mul, hA.row_sum_eq_one k, one_mul]
  calc ‖-(α_self • agentSlice w k) + γ • ∑ j : Fin K, A k j • (Φ - agentSlice w j)‖
      ≤ ‖-(α_self • agentSlice w k)‖ + ‖γ • ∑ j : Fin K, A k j • (Φ - agentSlice w j)‖ :=
        norm_add_le _ _
    _ = α_self * ‖agentSlice w k‖ + γ * ‖∑ j : Fin K, A k j • (Φ - agentSlice w j)‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hγ]
    _ ≤ α_self * ‖w‖ + γ * (Φ_max + ‖w‖) := add_le_add
        (mul_le_mul_of_nonneg_left (norm_agentSlice_le w k) hα)
        (mul_le_mul_of_nonneg_left hsum hγ)
    _ = (α_self + γ) * ‖w‖ + γ * Φ_max := by ring

/-- Joint linear growth `‖μ(W)‖ ≤ C * (1 + ‖W‖)` for a positive constant `C > 0`. -/
theorem exists_linear_growth_jointDrift {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ w : JointState K d, ‖jointDrift α_self γ A Φ w‖ ≤ C * (1 + ‖w‖) := by
  set Lval : ℝ := |α_self| + |γ| * Real.sqrt (∑ k : Fin K, ∑ j : Fin K, A k j ^ 2)
  set n0 : ℝ := ‖jointDrift α_self γ A Φ 0‖
  refine ⟨max 1 (Lval + n0), lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun w ↦ ?_⟩
  have hL_nn : 0 ≤ Lval := by dsimp [Lval]; positivity
  have hn0_nn : 0 ≤ n0 := norm_nonneg _
  have hL_le : Lval ≤ max 1 (Lval + n0) :=
    le_trans (le_add_of_nonneg_right hn0_nn) (le_max_right _ _)
  have hn0_le : n0 ≤ max 1 (Lval + n0) :=
    le_trans (le_add_of_nonneg_left hL_nn) (le_max_right _ _)
  have hsub : ‖jointDrift α_self γ A Φ w - jointDrift α_self γ A Φ 0‖ ≤ Lval * ‖w‖ := by
    simpa [Lval] using norm_jointDrift_sub_le α_self γ A Φ w 0
  have htri : ‖jointDrift α_self γ A Φ w‖ ≤
      n0 + ‖jointDrift α_self γ A Φ w - jointDrift α_self γ A Φ 0‖ :=
    norm_le_insert' _ _
  have hmul : Lval * ‖w‖ ≤ max 1 (Lval + n0) * ‖w‖ :=
    mul_le_mul_of_nonneg_right hL_le (norm_nonneg w)
  linarith

/-! ### Joint Quadratic Lyapunov Function and Infinitesimal Generator -/

/-- Per-agent quadratic Lyapunov function `(1 / 2) * ‖u‖ ^ 2` on `ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def agentLyapunov {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional expansion of `agentLyapunov`. -/
theorem agentLyapunov_def {d : ℕ} :
    agentLyapunov (d := d) = fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl

/-- Pointwise evaluation of `agentLyapunov`. -/
@[simp] theorem agentLyapunov_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    agentLyapunov u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl

/-- Joint quadratic Lyapunov function `V(W) = (1 / 2) * ∑_k ‖W^k‖ ^ 2` on `JointState K d`. -/
@[nolint defsWithUnderscore]
noncomputable def jointLyapunov {K d : ℕ} (w : JointState K d) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin K, ‖agentSlice w k‖ ^ 2

/-- Definitional expansion of `jointLyapunov` as half the sum of squared agent slice norms. -/
theorem jointLyapunov_def {K d : ℕ} :
    jointLyapunov (K := K) (d := d) = fun w ↦ (1 / 2 : ℝ) * ∑ k : Fin K, ‖agentSlice w k‖ ^ 2 := by
  rfl

/-- Additive decomposition `V(W) = ∑_k agentLyapunov (W^k)`. -/
theorem jointLyapunov_eq_sum_agentLyapunov {K d : ℕ} (w : JointState K d) :
    jointLyapunov w = ∑ k : Fin K, agentLyapunov (agentSlice w k) := by
  change (1 / 2 : ℝ) * ∑ k : Fin K, ‖agentSlice w k‖ ^ 2 = _
  rw [Finset.mul_sum]; rfl

/-- Joint Lyapunov function equals `(1 / 2) * ‖w‖ ^ 2`. -/
@[simp] theorem jointLyapunov_eq_half_norm_sq {K d : ℕ} (w : JointState K d) :
    jointLyapunov w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  change (1 / 2 : ℝ) * ∑ k : Fin K, ‖agentSlice w k‖ ^ 2 = _
  rw [norm_sq_eq_sum_agentSlice]

/-- The joint quadratic Lyapunov function is `C^∞` smooth on `JointState K d`. -/
theorem contDiff_jointLyapunov {K d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (jointLyapunov (K := K) (d := d)) := by
  have heq : jointLyapunov (K := K) (d := d) = fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
    funext jointLyapunov_eq_half_norm_sq
  rw [heq]; exact contDiff_const.mul (contDiff_norm_sq ℝ)

/-- The joint quadratic Lyapunov function belongs to `C^2(ℝ^{Kd})`. -/
theorem contDiff_two_jointLyapunov {K d : ℕ} :
    ContDiff ℝ 2 (jointLyapunov (K := K) (d := d)) := by
  have heq : jointLyapunov (K := K) (d := d) = fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
    funext jointLyapunov_eq_half_norm_sq
  rw [heq]; exact contDiff_const.mul (contDiff_norm_sq ℝ)

/-- The joint Lyapunov function vanishes at the origin. -/
theorem jointLyapunov_zero {K d : ℕ} : jointLyapunov (0 : JointState K d) = 0 := by simp

/-- The joint Lyapunov function is everywhere nonnegative. -/
theorem jointLyapunov_nonneg {K d : ℕ} (w : JointState K d) : 0 ≤ jointLyapunov w := by
  rw [jointLyapunov_eq_half_norm_sq]; positivity

/-- Positive definiteness of `jointLyapunov`: `0 < V(w)` for every `w ≠ 0`. -/
theorem jointLyapunov_pos_of_ne_zero {K d : ℕ} {w : JointState K d} (hw : w ≠ 0) :
    0 < jointLyapunov w := by
  rw [jointLyapunov_eq_half_norm_sq]; have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw; positivity

/-- Characterization `V(w) = 0 ↔ w = 0`. -/
theorem jointLyapunov_eq_zero_iff {K d : ℕ} {w : JointState K d} :
    jointLyapunov w = 0 ↔ w = 0 := by rw [jointLyapunov_eq_half_norm_sq]; simp

/-- Filter form of radial unboundedness: `V(w) → +∞` along `Bornology.cobounded`. -/
theorem tendsto_jointLyapunov_cobounded {K d : ℕ} :
    Filter.Tendsto (jointLyapunov (K := K) (d := d))
      (Bornology.cobounded (JointState K d)) Filter.atTop := by
  have heq : jointLyapunov (K := K) (d := d) = (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) ∘ norm :=
    funext jointLyapunov_eq_half_norm_sq
  rw [heq]
  exact (Filter.Tendsto.const_mul_atTop (by positivity)
    (Filter.tendsto_pow_atTop (by norm_num))).comp tendsto_norm_cobounded_atTop

/-- Quantitative radial unboundedness: for every threshold `R`, there exists `M > 0` such that
`M ≤ ‖w‖` implies `R ≤ jointLyapunov w`. -/
theorem radial_unbounded_jointLyapunov {K d : ℕ} (R : ℝ) :
    ∃ M > 0, ∀ w : JointState K d, M ≤ ‖w‖ → R ≤ jointLyapunov w := by
  let M : ℝ := max 1 (Real.sqrt (2 * max R 0))
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun w hw ↦ ?_⟩
  have hsqrt : Real.sqrt (2 * max R 0) ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hsq : 2 * max R 0 ≤ ‖w‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  rw [jointLyapunov_eq_half_norm_sq]; linarith [le_max_left R 0]

/-- Infinitesimal generator of the coupled `K`-agent diffusion with drift `jointDrift` and
isotropic volatility `σ₀ I_{Kd}`. -/
@[nolint defsWithUnderscore]
noncomputable def coupledGenerator {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (f : JointState K d → ℝ)
    (w : JointState K d) : ℝ :=
  ProbabilityTheory.multivariateDiffusionGenerator
    (fun x ↦ (jointDrift α_self γ A Φ (WithLp.toLp 2 x)).ofLp)
    (fun _ ↦ (σ₀ ^ 2) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ))
    (fun x ↦ f (WithLp.toLp 2 x)) w.ofLp

/-- Definitional expansion of `coupledGenerator`. -/
theorem coupledGenerator_def {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (f : JointState K d → ℝ) :
    coupledGenerator α_self γ A Φ σ₀ f = fun w ↦
      ProbabilityTheory.multivariateDiffusionGenerator
        (fun x ↦ (jointDrift α_self γ A Φ (WithLp.toLp 2 x)).ofLp)
        (fun _ ↦ (σ₀ ^ 2) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ))
        (fun x ↦ f (WithLp.toLp 2 x)) w.ofLp := by rfl

/-- Pointwise evaluation of `coupledGenerator` via `multivariateDiffusionGenerator`. -/
theorem coupledGenerator_apply {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (f : JointState K d → ℝ) (w : JointState K d) :
    coupledGenerator α_self γ A Φ σ₀ f w =
      ProbabilityTheory.multivariateDiffusionGenerator
        (fun x ↦ (jointDrift α_self γ A Φ (WithLp.toLp 2 x)).ofLp)
        (fun _ ↦ (σ₀ ^ 2) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ))
        (fun x ↦ f (WithLp.toLp 2 x)) w.ofLp := by rfl

/-- `coupledGenerator` annihilates constant observables. -/
@[simp] theorem coupledGenerator_const {K d : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ c : ℝ) (w : JointState K d) :
    coupledGenerator α_self γ A Φ σ₀ (fun _ ↦ c) w = 0 := by
  have hconst : ∀ p : Fin K × Fin d,
      ProbabilityTheory.coordPartial p (fun _ : Fin K × Fin d → ℝ ↦ c) = fun _ ↦ 0 :=
    fun p ↦ funext (ProbabilityTheory.coordPartial_const p c)
  simp [coupledGenerator_apply, hconst]

/-- Agent-by-agent coordinate partial decomposition of `coupledGenerator`. -/
theorem coupledGenerator_eq_sum_coordPartial {K d : ℕ} (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (f : JointState K d → ℝ) (w : JointState K d) :
    coupledGenerator α_self γ A Φ σ₀ f w =
      ∑ k : Fin K, ((∑ i : Fin d, (agentDrift α_self γ A Φ w k).ofLp i *
          ProbabilityTheory.coordPartial (k, i) (fun x ↦ f (WithLp.toLp 2 x)) w.ofLp) +
        (σ₀ ^ 2 / 2) * ∑ i : Fin d,
          ProbabilityTheory.coordPartial (k, i)
            (ProbabilityTheory.coordPartial (k, i) (fun x ↦ f (WithLp.toLp 2 x))) w.ofLp) := by
  rw [coupledGenerator_apply, ProbabilityTheory.multivariateDiffusionGenerator_apply,
    Fintype.sum_prod_type]
  have hdiff : (1 / 2 : ℝ) * ∑ p : Fin K × Fin d, ∑ q : Fin K × Fin d,
      ((σ₀ ^ 2) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)) p q *
        ProbabilityTheory.coordPartial p
          (ProbabilityTheory.coordPartial q (fun x ↦ f (WithLp.toLp 2 x))) w.ofLp =
      ∑ k : Fin K, (σ₀ ^ 2 / 2) * ∑ i : Fin d,
        ProbabilityTheory.coordPartial (k, i)
          (ProbabilityTheory.coordPartial (k, i) (fun x ↦ f (WithLp.toLp 2 x))) w.ofLp := by
    have hdiag : ∀ p : Fin K × Fin d, (∑ q : Fin K × Fin d,
        ((σ₀ ^ 2) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)) p q *
          ProbabilityTheory.coordPartial p
            (ProbabilityTheory.coordPartial q (fun x ↦ f (WithLp.toLp 2 x))) w.ofLp) =
        σ₀ ^ 2 * ProbabilityTheory.coordPartial p
          (ProbabilityTheory.coordPartial p (fun x ↦ f (WithLp.toLp 2 x))) w.ofLp := fun p ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
      have h0 : ∀ q ∈ Finset.univ.erase p,
          (σ₀ ^ 2 * if p = q then (1 : ℝ) else 0) *
            ProbabilityTheory.coordPartial p
              (ProbabilityTheory.coordPartial q (fun x ↦ f (WithLp.toLp 2 x))) w.ofLp = 0 :=
        fun q hq ↦ by simp [Ne.symm (Finset.ne_of_mem_erase hq)]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, add_zero]
    simp only [hdiag, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdiff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (∑ i : Fin d, (jointDrift α_self γ A Φ w).ofLp (k, i) *
      ProbabilityTheory.coordPartial (k, i) (fun x ↦ f (WithLp.toLp 2 x)) w.ofLp) =
      ∑ i : Fin d, (agentDrift α_self γ A Φ w k).ofLp i *
        ProbabilityTheory.coordPartial (k, i) (fun x ↦ f (WithLp.toLp 2 x)) w.ofLp := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← agentSlice_apply, agentSlice_jointDrift]
  rw [h1]

/-- First coordinate partial derivative of `jointLyapunov` equals the coordinate `x p`. -/
theorem coordPartial_jointLyapunov {K d : ℕ} (p : Fin K × Fin d) (x : Fin K × Fin d → ℝ) :
    ProbabilityTheory.coordPartial p (fun y ↦ jointLyapunov (WithLp.toLp 2 y)) x = x p := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  let rest : ℝ := ∑ q ∈ Finset.univ.erase p, (x q) ^ 2
  have hfun : (fun t : ℝ ↦ jointLyapunov (WithLp.toLp 2 (Function.update x p t))) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ 2 + rest) := by
    ext t
    rw [jointLyapunov_eq_half_norm_sq, EuclideanSpace.norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [Function.update_self, Real.norm_eq_abs, sq_abs]
    congr 2; exact Finset.sum_congr rfl fun q hq ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ 2 + rest))
      ((1 / 2 : ℝ) * (2 * (x p) ^ (2 - 1) * 1)) (x p) :=
    (((hasDerivAt_id (x p)).pow 2).add_const rest).const_mul (1 / 2 : ℝ)
  rw [hd.deriv]; ring

/-- Second coordinate partial derivative of `jointLyapunov` equals the Kronecker delta. -/
theorem coordPartial_coordPartial_jointLyapunov {K d : ℕ} (p q : Fin K × Fin d)
    (x : Fin K × Fin d → ℝ) :
    ProbabilityTheory.coordPartial p
      (ProbabilityTheory.coordPartial q (fun y ↦ jointLyapunov (WithLp.toLp 2 y))) x =
        if q = p then 1 else 0 := by
  have heq : ProbabilityTheory.coordPartial q (fun y ↦ jointLyapunov (WithLp.toLp 2 y)) =
      fun y ↦ y q := funext (coordPartial_jointLyapunov q)
  rw [heq, ProbabilityTheory.coordPartial_eval]

/-- Exact infinitesimal generator action on the joint quadratic Lyapunov function `V`:
`L V(W) = -2 α_self V(W) + γ ∑_{k,j} A_{kj} ⟪W^k, Φ - W^j⟫ + (1 / 2) K d σ₀ ^ 2`. -/
theorem coupledGenerator_jointLyapunov {K d : ℕ} (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w : JointState K d) :
    coupledGenerator α_self γ A Φ σ₀ jointLyapunov w =
      -2 * α_self * jointLyapunov w +
        γ * (∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ) +
        (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
  rw [coupledGenerator_eq_sum_coordPartial]
  simp only [coordPartial_jointLyapunov, coordPartial_coordPartial_jointLyapunov, ↓reduceIte,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Finset.sum_add_distrib]
  have hdrift : ∀ k : Fin K,
      (∑ i : Fin d, (agentDrift α_self γ A Φ w k).ofLp i * w.ofLp (k, i)) =
        -α_self * ‖agentSlice w k‖ ^ 2 +
          γ * ∑ j : Fin K, A k j * ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ := fun k ↦ by
    have hin : (∑ i : Fin d, (agentDrift α_self γ A Φ w k).ofLp i * w.ofLp (k, i)) =
        ⟪agentSlice w k, agentDrift α_self γ A Φ w k⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [hin, agentDrift_apply, inner_add_right, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_smul_right, inner_sum]
    simp only [inner_smul_right]; ring
  simp only [hdrift, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hv : ∑ k : Fin K, ‖agentSlice w k‖ ^ 2 = 2 * jointLyapunov w := by
    rw [jointLyapunov_eq_half_norm_sq, norm_sq_eq_sum_agentSlice]; ring
  rw [hv]; ring

/-- Row-stochastic simplification of the meta-parameter coupling sum:
`γ ∑_{k,j} A_{kj} ⟪W^k, Φ⟫ = γ ∑_k ⟪W^k, Φ⟫`. -/
theorem sum_admissible_inner_phi {K d : ℕ} (γ : ℝ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) :
    γ * (∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, Φ⟫_ℝ) =
      γ * ∑ k : Fin K, ⟪agentSlice w k, Φ⟫_ℝ := by
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, hA.row_sum_eq_one k, one_mul]

/-- Cross-agent inner-product sum as the Kronecker quadratic form `wᵀ (A ⊗ I_d) w`. -/
theorem sum_inner_agentSlice_eq_dotProduct_kronecker {K d : ℕ}
    (A : Matrix (Fin K) (Fin K) ℝ) (w : JointState K d) :
    ∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, agentSlice w j⟫_ℝ =
      w.ofLp ⬝ᵥ (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlhs : ∀ j : Fin K, A k j * ⟪agentSlice w k, agentSlice w j⟫_ℝ =
      ∑ i : Fin d, w.ofLp (k, i) * (A k j * w.ofLp (j, i)) := fun j ↦ by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [agentSlice_apply, RCLike.inner_apply, conj_trivial]; ring
  simp only [hlhs, mulVec_kronecker_one, Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact decomposition of the cross-agent coupling term into the linear `Φ` pairing and the
Kronecker quadratic form `wᵀ (A ⊗ I_d) w`. -/
theorem couplingTerm_eq {K d : ℕ} (γ : ℝ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (Φ : EuclideanSpace ℝ (Fin d)) (w : JointState K d) :
    γ * (∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ) =
      γ * (∑ k : Fin K, ⟪agentSlice w k, Φ⟫_ℝ) -
        γ * (w.ofLp ⬝ᵥ (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp) := by
  have hsub : (∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ) =
      (∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, Φ⟫_ℝ) -
        (∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, agentSlice w j⟫_ℝ) := by
    simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  rw [hsub, mul_sub, sum_admissible_inner_phi γ hA Φ w,
    sum_inner_agentSlice_eq_dotProduct_kronecker]

/-! ### Coupling Bound, Generator Upper Bound, and Per-Epoch Tautology -/

/-- Coordinatewise decomposition of `wᵀ (A ⊗ I_d) w` across `i : Fin d`. -/
theorem dotProduct_kronecker_one_eq_sum_coord {K d : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (w : JointState K d) :
    w.ofLp ⬝ᵥ (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp =
      ∑ i : Fin d, (fun k ↦ w.ofLp (k, i)) ⬝ᵥ A *ᵥ (fun k ↦ w.ofLp (k, i)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin K, ∀ i : Fin d,
      w.ofLp (k, i) * ((A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp) (k, i) =
        w.ofLp (k, i) * (A *ᵥ fun j ↦ w.ofLp (j, i)) k := fun k i ↦ by
    rw [mulVec_kronecker_one, Matrix.mulVec, dotProduct]
  simp only [hterm]
  rw [Finset.sum_comm]
  rfl

/-- The Kronecker quadratic form `wᵀ (A ⊗ I_d) w` depends only on `symPart A`. -/
theorem dotProduct_kronecker_one_symPart {K d : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (w : JointState K d) :
    w.ofLp ⬝ᵥ (symPart A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp =
      w.ofLp ⬝ᵥ (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp := by
  rw [dotProduct_kronecker_one_eq_sum_coord, dotProduct_kronecker_one_eq_sum_coord]
  exact Finset.sum_congr rfl fun i _ ↦ dotProduct_mulVec_symPart A (fun k ↦ w.ofLp (k, i))

/-- Symmetric-part Rayleigh lower bound `minSymEigenvalue A * ‖w‖ ^ 2 ≤ wᵀ (A ⊗ I_d) w`. -/
theorem minSymEigenvalue_mul_norm_sq_le_kronecker {K d : ℕ} (hK : 0 < K)
    (A : Matrix (Fin K) (Fin K) ℝ) (w : JointState K d) :
    minSymEigenvalue A * ‖w‖ ^ 2 ≤
      w.ofLp ⬝ᵥ (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp := by
  rw [dotProduct_kronecker_one_eq_sum_coord, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnorm_i : (∑ k : Fin K, ‖w.ofLp (k, i)‖ ^ 2) =
      (fun k ↦ w.ofLp (k, i)) ⬝ᵥ (fun k ↦ w.ofLp (k, i)) := by
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hnorm_i]; exact minSymEigenvalue_mul_dotProduct_self_le hK A (fun k ↦ w.ofLp (k, i))

/-- Cauchy–Schwarz upper bound `∑_k ⟪W^k, Φ⟫ ≤ Φ_max * √K * ‖W‖`. -/
theorem sum_inner_phi_le {K d : ℕ} {Φ_max : ℝ} {Φ : EuclideanSpace ℝ (Fin d)}
    (hΦ : ‖Φ‖ ≤ Φ_max) (w : JointState K d) :
    ∑ k : Fin K, ⟪agentSlice w k, Φ⟫_ℝ ≤ Φ_max * Real.sqrt (K : ℝ) * ‖w‖ := by
  let u₀ : JointState K d := kronVec (fun _ ↦ 1) Φ
  have hin : ∑ k : Fin K, ⟪agentSlice w k, Φ⟫_ℝ = ⟪w, u₀⟫_ℝ := by
    rw [inner_eq_sum_agentSlice]; simp [u₀]
  have hu₀ : ‖u₀‖ = Real.sqrt (K : ℝ) * ‖Φ‖ := by
    have hsq : ‖u₀‖ ^ 2 = (Real.sqrt (K : ℝ) * ‖Φ‖) ^ 2 := by
      rw [norm_sq_kronVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; simp [dotProduct]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ∑ k : Fin K, ⟪agentSlice w k, Φ⟫_ℝ = ⟪w, u₀⟫_ℝ := hin
    _ ≤ ‖w‖ * ‖u₀‖ := real_inner_le_norm w u₀
    _ = ‖w‖ * (Real.sqrt (K : ℝ) * ‖Φ‖) := by rw [hu₀]
    _ ≤ ‖w‖ * (Real.sqrt (K : ℝ) * Φ_max) := by gcongr
    _ = Φ_max * Real.sqrt (K : ℝ) * ‖w‖ := by ring

/-- Coupling term upper bound:
`γ ∑_{k,j} A_{kj} ⟪W^k, Φ - W^j⟫ ≤ γ Φ_max √K ‖W‖ - γ minSymEigenvalue A ‖W‖ ^ 2`. -/
theorem couplingTerm_le {K d : ℕ} (hK : 0 < K) {γ Φ_max : ℝ} (hγ : 0 ≤ γ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max) (w : JointState K d) :
    γ * (∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ) ≤
      γ * Φ_max * Real.sqrt (K : ℝ) * ‖w‖ - γ * minSymEigenvalue A * ‖w‖ ^ 2 := by
  rw [couplingTerm_eq γ hA Φ w]
  have hphi := mul_le_mul_of_nonneg_left (sum_inner_phi_le hΦ w) hγ
  have hquad := mul_le_mul_of_nonneg_left (minSymEigenvalue_mul_norm_sq_le_kronecker hK A w) hγ
  linarith

/-- On `starAdjacency 5` with `0 < d`, the Kronecker quadratic form attains `-(5 / 4) * ‖w‖ ^ 2`,
strictly below the spectral-radius bound `-1 * ‖w‖ ^ 2`. -/
theorem exists_jointState_starAdjacency_five_quadratic {d : ℕ} (hd : 0 < d) :
    ∃ w : JointState 5 d, w ≠ 0 ∧
      w.ofLp ⬝ᵥ (starAdjacency 5 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp =
        -(5 / 4 : ℝ) * ‖w‖ ^ 2 ∧
      w.ofLp ⬝ᵥ (starAdjacency 5 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp <
        -1 * ‖w‖ ^ 2 := by
  obtain ⟨v, hv_ne, hv_eq, hv_lt⟩ := exists_vec_starAdjacency_five_quadratic_lt_neg_norm_sq
  let i₀ : Fin d := ⟨0, hd⟩
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let w : JointState 5 d := kronVec v u
  have hu_norm : ‖u‖ ^ 2 = 1 := by simp [u]
  have hw_norm : ‖w‖ ^ 2 = v ⬝ᵥ v := by rw [norm_sq_kronVec, hu_norm, mul_one]
  have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne <| funext fun k ↦ by
    have hk : (agentSlice w k).ofLp i₀ = 0 := by rw [h0]; simp
    simpa [w, u] using hk
  have hquad : w.ofLp ⬝ᵥ (starAdjacency 5 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp =
      v ⬝ᵥ starAdjacency 5 *ᵥ v := by
    rw [← sum_inner_agentSlice_eq_dotProduct_kronecker]
    have hinner : ∀ k j : Fin 5, ⟪agentSlice w k, agentSlice w j⟫_ℝ = v k * v j := fun k j ↦ by
      rw [agentSlice_kronVec, agentSlice_kronVec, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu_norm]
      ring
    simp only [hinner, dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨w, hw_ne, by rw [hquad, hv_eq, hw_norm], by rw [hquad, hw_norm]; exact hv_lt⟩

/-- Intermediate Young-inequality generator upper bound with `2 * ε` rate slack and `4 * ε`
denominator. -/
theorem coupledGenerator_jointLyapunov_le_two_eps {K d : ℕ} (hK : 0 < K)
    {α_self γ Φ_max σ₀ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max) (w : JointState K d) :
    coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ≤
      -(2 * α_self + 2 * γ * minSymEigenvalue A - 2 * ε) * jointLyapunov w +
        ((1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 +
          γ ^ 2 * Φ_max ^ 2 * (K : ℝ) / (4 * ε)) := by
  have hgen := coupledGenerator_jointLyapunov α_self γ A Φ σ₀ w
  have hcoup := couplingTerm_le hK hγ hA hΦ w
  let b : ℝ := γ * Φ_max * Real.sqrt (K : ℝ)
  have hb_sq : b ^ 2 = γ ^ 2 * Φ_max ^ 2 * (K : ℝ) := by
    dsimp [b]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  have hyoung : b * ‖w‖ ≤ ε * ‖w‖ ^ 2 + b ^ 2 / (4 * ε) := by
    have hpos : 0 < 4 * ε := by positivity
    rw [← sub_nonneg]
    have hsq : ε * ‖w‖ ^ 2 + b ^ 2 / (4 * ε) - b * ‖w‖ =
        (2 * ε * ‖w‖ - b) ^ 2 / (4 * ε) := by field_simp [hpos.ne']; ring
    rw [hsq]; exact div_nonneg (sq_nonneg _) hpos.le
  rw [hb_sq] at hyoung
  have hv1 : ε * ‖w‖ ^ 2 = 2 * ε * jointLyapunov w := by
    rw [jointLyapunov_eq_half_norm_sq]; ring
  have hv2 : γ * minSymEigenvalue A * ‖w‖ ^ 2 =
      2 * γ * minSymEigenvalue A * jointLyapunov w := by
    rw [jointLyapunov_eq_half_norm_sq]; ring
  have hexp : -(2 * α_self + 2 * γ * minSymEigenvalue A - 2 * ε) * jointLyapunov w =
      -2 * α_self * jointLyapunov w - 2 * γ * minSymEigenvalue A * jointLyapunov w +
        2 * ε * jointLyapunov w := by ring
  linarith

/-- Sharp repaired generator upper bound substituting `2 * ε ↦ ε`, yielding denominator `2 * ε`
in the additive constant. -/
theorem coupledGenerator_jointLyapunov_le {K d : ℕ} (hK : 0 < K)
    {α_self γ Φ_max σ₀ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max) (w : JointState K d) :
    coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ≤
      -(2 * α_self + 2 * γ * minSymEigenvalue A - ε) * jointLyapunov w +
        ((1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 +
          γ ^ 2 * Φ_max ^ 2 * (K : ℝ) / (2 * ε)) := by
  have h := coupledGenerator_jointLyapunov_le_two_eps (α_self := α_self) (σ₀ := σ₀) (d := d)
    hK hγ (half_pos hε) hA hΦ w
  have h1 : 2 * (ε / 2) = ε := by ring
  have h2 : 4 * (ε / 2) = 2 * ε := by ring
  rwa [h1, h2] at h

/-- Explicit genuine-carrier counterexample refuting the un-repaired `4 * ε` denominator under
all standing and local stability assumptions (`K = 5, d = 1`, `A = completeAdjacency 5`,
`α_self = 100, σ₀ = 1, γ = 1 < gammaCert`, `‖Φ‖ ≤ Φ_max = 1`,
`0 < ε = 20 < 2 * (α_self + γ * minSymEigenvalue A)`). -/
theorem counterexample_corollary_gen_upper_four_eps :
    let A := completeAdjacency 5
    let α_self : ℝ := 100
    let σ₀ : ℝ := 1
    let γ : ℝ := 1
    let Φ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Φ_max : ℝ := 1
    let ε : ℝ := 20
    let w : JointState 5 1 := kronVec (fun _ ↦ (1 / 20 : ℝ)) (EuclideanSpace.single 0 1)
    IsAdmissibleAdjacency A ∧ 0 < α_self ∧ 0 < σ₀ ∧ 0 ≤ γ ∧ γ < gammaCert α_self A ∧
      ‖Φ‖ ≤ Φ_max ∧ 0 < ε ∧ ε < 2 * (α_self + γ * minSymEigenvalue A) ∧
      -(2 * α_self + 2 * γ * minSymEigenvalue A - ε) * jointLyapunov w +
        ((1 / 2 : ℝ) * (5 : ℝ) * (1 : ℝ) * σ₀ ^ 2 + γ ^ 2 * Φ_max ^ 2 * (5 : ℝ) / (4 * ε)) <
        coupledGenerator α_self γ A Φ σ₀ jointLyapunov w := by
  intro A α_self σ₀ γ Φ Φ_max ε w
  have hA : IsAdmissibleAdjacency A := isAdmissibleAdjacency_completeAdjacency (by norm_num)
  have hmin : minSymEigenvalue A = -1 / 4 := minSymEigenvalue_completeAdjacency_five
  have hcert : gammaCert α_self A = 400 := by rw [gammaCert_def, hmin]; norm_num [α_self]
  have hΦ : ‖Φ‖ ≤ Φ_max := by simp [Φ, Φ_max]
  have hwV : jointLyapunov w = 1 / 160 := by
    rw [jointLyapunov_eq_half_norm_sq, norm_sq_kronVec]; simp [dotProduct]; norm_num
  have hinner : ∀ k j : Fin 5, ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ = 19 / 400 := fun k j ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [w, Φ]; norm_num
  have hcoup : ∑ k : Fin 5, ∑ j : Fin 5, A k j * ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ =
      19 / 80 := by
    simp only [hinner, ← Finset.sum_mul, hA.row_sum_eq_one, one_mul, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    norm_num
  have hLV : coupledGenerator α_self γ A Φ σ₀ jointLyapunov w = 476 / 320 := by
    rw [coupledGenerator_jointLyapunov, hwV, hcoup]; norm_num [α_self, γ, σ₀]
  refine ⟨hA, by norm_num [α_self], by norm_num [σ₀], by norm_num [γ],
    by rw [hcert]; norm_num [γ], hΦ, by norm_num [ε], by rw [hmin]; norm_num [α_self, γ, ε], ?_⟩
  rw [hmin, hwV, hLV]; norm_num [α_self, γ, σ₀, Φ_max, ε]

/-- Certified effective Lyapunov decay rate `2 * (α_self + γ * minSymEigenvalue A) - ε₀`. -/
@[nolint defsWithUnderscore]
noncomputable def lyapunovEffectiveRate {K : ℕ} (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (ε₀ : ℝ) : ℝ :=
  2 * (α_self + γ * minSymEigenvalue A) - ε₀

/-- Definitional expansion of `lyapunovEffectiveRate`. -/
theorem lyapunovEffectiveRate_def {K : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (ε₀ : ℝ) :
    lyapunovEffectiveRate α_self γ A ε₀ = 2 * (α_self + γ * minSymEigenvalue A) - ε₀ := by rfl

/-- For an admissible matrix on `K ≥ 2` agents, `lyapunovEffectiveRate` equals
`2 * (α_self - γ * |minSymEigenvalue A|) - ε₀`. -/
theorem lyapunovEffectiveRate_eq_sub_abs {K : ℕ} (hK : 2 ≤ K) (α_self γ : ℝ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) (ε₀ : ℝ) :
    lyapunovEffectiveRate α_self γ A ε₀ = 2 * (α_self - γ * |minSymEigenvalue A|) - ε₀ := by
  rw [lyapunovEffectiveRate_def, abs_of_neg (minSymEigenvalue_neg hK hA)]; ring

/-- Repaired Foster–Lyapunov additive drift constant
`(1 / 2) * K * d * σ₀ ^ 2 + γ ^ 2 * Φ_max ^ 2 * K / (2 * ε₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def lyapunovDriftConstant (K d : ℕ) (γ Φ_max σ₀ ε₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 + γ ^ 2 * Φ_max ^ 2 * (K : ℝ) / (2 * ε₀)

/-- Definitional expansion of `lyapunovDriftConstant`. -/
theorem lyapunovDriftConstant_def (K d : ℕ) (γ Φ_max σ₀ ε₀ : ℝ) :
    lyapunovDriftConstant K d γ Φ_max σ₀ ε₀ =
      (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 +
        γ ^ 2 * Φ_max ^ 2 * (K : ℝ) / (2 * ε₀) := by rfl

private lemma couplingTerm_lt_of_ne_zero {K d : ℕ} (hK : 0 < K) {γ Φ_max : ℝ}
    (hγ : 0 < γ) (hΦ_pos : 0 < Φ_max) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max)
    {w : JointState K d} (hw : w ≠ 0) :
    γ * (∑ k : Fin K, ∑ j : Fin K, A k j * ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ) <
      γ * Φ_max * Real.sqrt (K : ℝ) * ‖w‖ - γ * minSymEigenvalue A * ‖w‖ ^ 2 := by
  apply lt_of_le_of_ne (couplingTerm_le hK hγ.le hA hΦ w); intro heq
  rw [couplingTerm_eq γ hA Φ w] at heq
  have hmul1 := mul_le_mul_of_nonneg_left (sum_inner_phi_le hΦ w) hγ.le
  have hmul2 := mul_le_mul_of_nonneg_left (minSymEigenvalue_mul_norm_sq_le_kronecker hK A w) hγ.le
  have heq1 : ∑ k : Fin K, ⟪agentSlice w k, Φ⟫_ℝ = Φ_max * Real.sqrt (K : ℝ) * ‖w‖ := by nlinarith
  have heq2 : w.ofLp ⬝ᵥ (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp =
      minSymEigenvalue A * ‖w‖ ^ 2 := by nlinarith
  let u₀ : JointState K d := kronVec (fun _ ↦ 1) Φ
  have hin : ∑ k : Fin K, ⟪agentSlice w k, Φ⟫_ℝ = ⟪w, u₀⟫_ℝ := by
    rw [inner_eq_sum_agentSlice]; simp [u₀]
  have hu₀_norm : ‖u₀‖ = Real.sqrt (K : ℝ) * ‖Φ‖ := by
    have hsq : ‖u₀‖ ^ 2 = (Real.sqrt (K : ℝ) * ‖Φ‖) ^ 2 := by
      rw [norm_sq_kronVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; simp [dotProduct]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hcs1 : ⟪w, u₀⟫_ℝ ≤ ‖w‖ * ‖u₀‖ := real_inner_le_norm w u₀
  have hcs2 : ‖w‖ * ‖u₀‖ ≤ Φ_max * Real.sqrt (K : ℝ) * ‖w‖ := by
    rw [hu₀_norm]; nlinarith [mul_le_mul_of_nonneg_left hΦ (mul_nonneg hw_pos.le hsqrtK_pos.le)]
  have hin_eq : ⟪w, u₀⟫_ℝ = ‖w‖ * ‖u₀‖ := by linarith [hin, heq1]
  have hu₀_pos : 0 < ‖u₀‖ := by
    have hmul_pos : 0 < ‖w‖ * ‖u₀‖ := by rw [← hin_eq, ← hin, heq1]; positivity
    exact (mul_pos_iff_of_pos_left hw_pos).mp hmul_pos
  have hsmul : ‖u₀‖ • w = ‖w‖ • u₀ := inner_eq_norm_mul_iff_real.mp hin_eq
  have hw_eq : w = (‖w‖ / ‖u₀‖) • u₀ := by
    calc w = (‖u₀‖⁻¹ * ‖u₀‖) • w := by rw [inv_mul_cancel₀ hu₀_pos.ne', one_smul]
      _ = ‖u₀‖⁻¹ • (‖w‖ • u₀) := by rw [mul_smul, hsmul]
      _ = (‖w‖ / ‖u₀‖) • u₀ := by rw [smul_smul, div_eq_inv_mul, mul_comm]
  have hu₀_eig : (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u₀.ofLp = u₀.ofLp := by
    have hu₀_lp : u₀.ofLp = (kronVec (1 : Fin K → ℝ) Φ).ofLp := rfl
    rw [hu₀_lp, mulVec_kronecker_one_kronVec, hA.mulVec_ones]
  have hw_eig : (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp = w.ofLp := by
    have hlp : w.ofLp = (‖w‖ / ‖u₀‖) • u₀.ofLp := congr_arg WithLp.ofLp hw_eq
    rw [hlp, Matrix.mulVec_smul, hu₀_eig]
  have hquad_eq : w.ofLp ⬝ᵥ (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp = ‖w‖ ^ 2 := by
    rw [hw_eig, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hpos_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
  have hmin1 : minSymEigenvalue A = 1 := by nlinarith [heq2, hquad_eq]
  linarith [minSymEigenvalue_neg (hA.two_le hK) hA]

/-- Pointwise Foster–Lyapunov upper bound holds at every state `w : JointState K d` with positive
effective decay rate when `0 < ε₀ < 2 * (α_self + γ * minSymEigenvalue A)`. -/
theorem prop_tautology_le {K d : ℕ} (hK : 0 < K) {α_self γ Φ_max σ₀ ε₀ : ℝ}
    {A : Matrix (Fin K) (Fin K) ℝ} (hγ : 0 ≤ γ) (hε₀ : 0 < ε₀)
    (hε_lt : ε₀ < 2 * (α_self + γ * minSymEigenvalue A)) (hA : IsAdmissibleAdjacency A)
    {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max) :
    0 < lyapunovEffectiveRate α_self γ A ε₀ ∧
      ∀ w : JointState K d,
        coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ≤
          -lyapunovEffectiveRate α_self γ A ε₀ * jointLyapunov w +
            lyapunovDriftConstant K d γ Φ_max σ₀ ε₀ := by
  refine ⟨by rw [lyapunovEffectiveRate_def]; linarith, fun w ↦ ?_⟩
  rw [lyapunovEffectiveRate_def, lyapunovDriftConstant_def]
  have h := coupledGenerator_jointLyapunov_le (α_self := α_self) (σ₀ := σ₀) (d := d)
    hK hγ hε₀ hA hΦ w
  have hexp : -(2 * (α_self + γ * minSymEigenvalue A) - ε₀) * jointLyapunov w =
      -(2 * α_self + 2 * γ * minSymEigenvalue A - ε₀) * jointLyapunov w := by ring
  linarith

/-- Exact strictness characterization for the pointwise per-epoch Lyapunov inequality: under the
standing assumptions, strict `<` holds at `w` if and only if `w ≠ 0 ∨ 0 < γ * Φ_max`. -/
theorem prop_tautology_lt_iff {K d : ℕ} (hK : 0 < K) {α_self γ Φ_max σ₀ ε₀ : ℝ}
    (hγ : 0 ≤ γ) (hε₀ : 0 < ε₀) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max)
    (w : JointState K d) :
    coupledGenerator α_self γ A Φ σ₀ jointLyapunov w <
      -lyapunovEffectiveRate α_self γ A ε₀ * jointLyapunov w +
        lyapunovDriftConstant K d γ Φ_max σ₀ ε₀ ↔ w ≠ 0 ∨ 0 < γ * Φ_max := by
  have hΦ_nn : 0 ≤ Φ_max := (norm_nonneg Φ).trans hΦ
  constructor
  · intro hlt; by_contra hnot; push Not at hnot; obtain ⟨hw0, hprod⟩ := hnot
    have hprod0 : γ * Φ_max = 0 := le_antisymm hprod (mul_nonneg hγ hΦ_nn)
    have hsq0 : γ ^ 2 * Φ_max ^ 2 = 0 := by rw [← mul_pow, hprod0, zero_pow two_ne_zero]
    subst hw0
    rw [coupledGenerator_jointLyapunov, lyapunovEffectiveRate_def, lyapunovDriftConstant_def,
      jointLyapunov_zero, hsq0] at hlt
    simp [agentSlice_zero] at hlt
  · intro hor; rw [lyapunovEffectiveRate_def, lyapunovDriftConstant_def]
    by_cases hw : w = 0
    · subst hw; have hprod : 0 < γ * Φ_max := hor.resolve_left (by simp)
      have hpos : 0 < γ ^ 2 * Φ_max ^ 2 * (K : ℝ) / (2 * ε₀) := by
        have hsq : 0 < γ ^ 2 * Φ_max ^ 2 := by rw [← mul_pow]; exact pow_pos hprod 2
        have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
        positivity
      rw [coupledGenerator_jointLyapunov, jointLyapunov_zero]
      simp only [agentSlice_zero, inner_zero_left, mul_zero, Finset.sum_const_zero]
      linarith
    · by_cases hγ0 : γ = 0
      · subst hγ0
        have hv_pos : 0 < ε₀ * jointLyapunov w := mul_pos hε₀ (jointLyapunov_pos_of_ne_zero hw)
        rw [coupledGenerator_jointLyapunov]
        have hexp : -(2 * (α_self + 0 * minSymEigenvalue A) - ε₀) * jointLyapunov w =
            -2 * α_self * jointLyapunov w + ε₀ * jointLyapunov w := by ring
        have h0c : 0 * ∑ k : Fin K, ∑ j : Fin K,
            A k j * ⟪agentSlice w k, Φ - agentSlice w j⟫_ℝ = 0 := zero_mul _
        have h0d : (0 : ℝ) ^ 2 * Φ_max ^ 2 * (K : ℝ) / (2 * ε₀) = 0 := by ring
        linarith
      · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
        by_cases hΦ0 : Φ_max = 0
        · subst hΦ0
          have hv_pos : 0 < ε₀ * jointLyapunov w := mul_pos hε₀ (jointLyapunov_pos_of_ne_zero hw)
          have hgen := coupledGenerator_jointLyapunov α_self γ A Φ σ₀ w
          have hcoup := couplingTerm_le hK hγ hA hΦ w
          have hv2 : γ * minSymEigenvalue A * ‖w‖ ^ 2 =
              2 * γ * minSymEigenvalue A * jointLyapunov w := by
            rw [jointLyapunov_eq_half_norm_sq]; ring
          have hexp : -(2 * (α_self + γ * minSymEigenvalue A) - ε₀) * jointLyapunov w =
              -2 * α_self * jointLyapunov w - 2 * γ * minSymEigenvalue A * jointLyapunov w +
                ε₀ * jointLyapunov w := by ring
          have h0a : γ * 0 * Real.sqrt (K : ℝ) * ‖w‖ = 0 := by ring
          have h0b : γ ^ 2 * (0 : ℝ) ^ 2 * (K : ℝ) / (2 * ε₀) = 0 := by ring
          linarith
        · have hΦ_pos : 0 < Φ_max := lt_of_le_of_ne hΦ_nn (Ne.symm hΦ0)
          have hgen := coupledGenerator_jointLyapunov α_self γ A Φ σ₀ w
          have hcoup := couplingTerm_lt_of_ne_zero hK hγ_pos hΦ_pos hA hΦ hw
          let b : ℝ := γ * Φ_max * Real.sqrt (K : ℝ)
          have hb_sq : b ^ 2 = γ ^ 2 * Φ_max ^ 2 * (K : ℝ) := by
            dsimp [b]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
          have hyoung : b * ‖w‖ ≤ (ε₀ / 2) * ‖w‖ ^ 2 + b ^ 2 / (2 * ε₀) := by
            have hpos : 0 < 2 * ε₀ := by positivity
            rw [← sub_nonneg]
            have hsq : (ε₀ / 2) * ‖w‖ ^ 2 + b ^ 2 / (2 * ε₀) - b * ‖w‖ =
                (ε₀ * ‖w‖ - b) ^ 2 / (2 * ε₀) := by field_simp [hpos.ne']; ring
            rw [hsq]; exact div_nonneg (sq_nonneg _) hpos.le
          rw [hb_sq] at hyoung
          have hv1 : (ε₀ / 2) * ‖w‖ ^ 2 = ε₀ * jointLyapunov w := by
            rw [jointLyapunov_eq_half_norm_sq]; ring
          have hv2 : γ * minSymEigenvalue A * ‖w‖ ^ 2 =
              2 * γ * minSymEigenvalue A * jointLyapunov w := by
            rw [jointLyapunov_eq_half_norm_sq]; ring
          have hexp : -(2 * (α_self + γ * minSymEigenvalue A) - ε₀) * jointLyapunov w =
              -2 * α_self * jointLyapunov w - 2 * γ * minSymEigenvalue A * jointLyapunov w +
                ε₀ * jointLyapunov w := by ring
          linarith

/-- Forward strict per-epoch Lyapunov inequality whenever `w ≠ 0 ∨ 0 < γ * Φ_max`. -/
theorem prop_tautology_lt {K d : ℕ} (hK : 0 < K) {α_self γ Φ_max σ₀ ε₀ : ℝ}
    (hγ : 0 ≤ γ) (hε₀ : 0 < ε₀) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max)
    {w : JointState K d} (hstrict : w ≠ 0 ∨ 0 < γ * Φ_max) :
    coupledGenerator α_self γ A Φ σ₀ jointLyapunov w <
      -lyapunovEffectiveRate α_self γ A ε₀ * jointLyapunov w +
        lyapunovDriftConstant K d γ Φ_max σ₀ ε₀ :=
  (prop_tautology_lt_iff hK hγ hε₀ hA hΦ w).mpr hstrict

/-- Explicit counterexample at the origin `w = 0` when `γ = 0, Φ = 0, Φ_max = 0` (`K = 5, d = 1`,
`A = completeAdjacency 5`, `α_self = 1, σ₀ = 1, ε₀ = 1`), where equality holds and strict `<`
fails under all standing and local hypotheses. -/
theorem counterexample_prop_tautology_strict_at_zero :
    let A := completeAdjacency 5
    let α_self : ℝ := 1
    let σ₀ : ℝ := 1
    let γ : ℝ := 0
    let Φ : EuclideanSpace ℝ (Fin 1) := 0
    let Φ_max : ℝ := 0
    let ε₀ : ℝ := 1
    IsAdmissibleAdjacency A ∧ 0 < α_self ∧ 0 < σ₀ ∧ 0 ≤ γ ∧ γ < gammaCert α_self A ∧
      ‖Φ‖ ≤ Φ_max ∧ 0 < ε₀ ∧ ε₀ < 2 * (α_self + γ * minSymEigenvalue A) ∧
      coupledGenerator α_self γ A Φ σ₀ jointLyapunov (0 : JointState 5 1) =
        -lyapunovEffectiveRate α_self γ A ε₀ * jointLyapunov (0 : JointState 5 1) +
          lyapunovDriftConstant 5 1 γ Φ_max σ₀ ε₀ := by
  intro A α_self σ₀ γ Φ Φ_max ε₀
  have hA : IsAdmissibleAdjacency A := isAdmissibleAdjacency_completeAdjacency (by norm_num)
  have hmin : minSymEigenvalue A = -1 / 4 := minSymEigenvalue_completeAdjacency_five
  have hcert : gammaCert α_self A = 4 := by rw [gammaCert_def, hmin]; norm_num [α_self]
  refine ⟨hA, by norm_num [α_self], by norm_num [σ₀], by norm_num [γ],
    by rw [hcert]; norm_num [γ], by simp [Φ, Φ_max], by norm_num [ε₀],
    by rw [hmin]; norm_num [α_self, γ, ε₀], ?_⟩
  rw [coupledGenerator_jointLyapunov, lyapunovEffectiveRate_def, lyapunovDriftConstant_def,
    jointLyapunov_zero]
  simp [γ, Φ_max, σ₀, ε₀, agentSlice_zero]

/-- Perverse monotonicity along `Bornology.cobounded`: the Lyapunov check slack
`L V(W) + α_eff V(W) - β` diverges to `-∞` as `‖W‖ → ∞`. -/
theorem tendsto_generator_slack_cobounded_atBot {K d : ℕ} (hK : 0 < K)
    {α_self γ Φ_max σ₀ ε₀ : ℝ} (hγ : 0 ≤ γ) (hε₀ : 0 < ε₀)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max) (β : ℝ) :
    Filter.Tendsto
      (fun w : JointState K d ↦
        coupledGenerator α_self γ A Φ σ₀ jointLyapunov w +
          lyapunovEffectiveRate α_self γ A ε₀ * jointLyapunov w - β)
      (Bornology.cobounded (JointState K d)) Filter.atBot := by
  let C₂ : ℝ := lyapunovDriftConstant K d γ Φ_max σ₀ (ε₀ / 2) - β
  have hbound : ∀ w : JointState K d,
      coupledGenerator α_self γ A Φ σ₀ jointLyapunov w +
        lyapunovEffectiveRate α_self γ A ε₀ * jointLyapunov w - β ≤
      -(ε₀ / 2) * jointLyapunov w + C₂ := fun w ↦ by
    have hle := coupledGenerator_jointLyapunov_le (α_self := α_self) (σ₀ := σ₀) (d := d)
      hK hγ (half_pos hε₀) hA hΦ w
    dsimp [C₂]
    rw [lyapunovEffectiveRate_def, lyapunovDriftConstant_def]
    have h2 : 2 * (ε₀ / 2) = ε₀ := by ring
    rw [h2] at hle ⊢
    have hexp : -(2 * α_self + 2 * γ * minSymEigenvalue A - ε₀ / 2) * jointLyapunov w +
        (2 * (α_self + γ * minSymEigenvalue A) - ε₀) * jointLyapunov w =
        -(ε₀ / 2) * jointLyapunov w := by ring
    linarith
  have hbot : Filter.Tendsto (fun w : JointState K d ↦ -(ε₀ / 2) * jointLyapunov w + C₂)
      (Bornology.cobounded (JointState K d)) Filter.atBot := by
    have hpos : Filter.Tendsto (fun w : JointState K d ↦ (ε₀ / 2) * jointLyapunov w)
        (Bornology.cobounded (JointState K d)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (half_pos hε₀) tendsto_jointLyapunov_cobounded
    have hmul : Filter.Tendsto (fun w : JointState K d ↦ -(ε₀ / 2) * jointLyapunov w)
        (Bornology.cobounded (JointState K d)) Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp hpos).congr fun w ↦ by dsimp; ring
    exact Filter.Tendsto.atBot_add hmul tendsto_const_nhds
  exact Filter.tendsto_atBot_mono hbound hbot

/-- Quantitative perverse monotonicity: for every threshold `M : ℝ`, there exists `R > 0` such
that `R ≤ ‖w‖` forces `L V(w) + α_eff V(w) - β ≤ M`. -/
theorem generator_slack_le_of_norm_ge {K d : ℕ} (hK : 0 < K)
    {α_self γ Φ_max σ₀ ε₀ : ℝ} (hγ : 0 ≤ γ) (hε₀ : 0 < ε₀)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max) (β M : ℝ) :
    ∃ R > 0, ∀ w : JointState K d, R ≤ ‖w‖ →
      coupledGenerator α_self γ A Φ σ₀ jointLyapunov w +
        lyapunovEffectiveRate α_self γ A ε₀ * jointLyapunov w - β ≤ M := by
  let C₂ : ℝ := lyapunovDriftConstant K d γ Φ_max σ₀ (ε₀ / 2) - β
  obtain ⟨R, hR_pos, hR⟩ := radial_unbounded_jointLyapunov (K := K) (d := d)
    ((C₂ - M) / (ε₀ / 2))
  refine ⟨R, hR_pos, fun w hw ↦ ?_⟩
  have hle := coupledGenerator_jointLyapunov_le (α_self := α_self) (σ₀ := σ₀) (d := d)
    hK hγ (half_pos hε₀) hA hΦ w
  have hv := (div_le_iff₀ (half_pos hε₀)).mp (hR w hw)
  dsimp [C₂] at hv
  rw [lyapunovEffectiveRate_def]
  rw [lyapunovDriftConstant_def] at hv
  have h2 : 2 * (ε₀ / 2) = ε₀ := by ring
  rw [h2] at hle hv
  have hexp : -(2 * α_self + 2 * γ * minSymEigenvalue A - ε₀ / 2) * jointLyapunov w +
      (2 * (α_self + γ * minSymEigenvalue A) - ε₀) * jointLyapunov w =
      -(ε₀ / 2) * jointLyapunov w := by ring
  have hv_comm : jointLyapunov w * (ε₀ / 2) = (ε₀ / 2) * jointLyapunov w := by ring
  linarith

end Papers.arxiv_2608_09087
