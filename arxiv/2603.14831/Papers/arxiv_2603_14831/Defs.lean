module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Bosca, Robert Ghrist, "Neural
   Networks as Local-to-Global Computations", arXiv:2603.14831,
   https://arxiv.org/abs/2603.14831v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cellular.GraphSheaf
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Papers.arxiv_2603_14831.LossAndPotentials

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Feedforward ReLU Networks, CPWA Polyhedral Regions, and Neural Cellular Sheaves

Formalizes the neural network and cellular sheaf architecture of `arXiv:2603.14831`, encoding a
`k`-hidden-layer feedforward ReLU network as global sections and coordinate-restricted diffusion
on a path cellular sheaf.

## Main declarations

- `Papers.arxiv_2603_14831.ReLUNetwork`, `ReLUNetwork.layerPostAct`, `ReLUNetwork.layerPreAct`,
  `ReLUNetwork.forwardPreOut`, `ReLUNetwork.forwardEval`, `ReLUNetwork.continuous_forwardPreOut`:
  feedforward ReLU network parameters and forward pass.
- `Papers.arxiv_2603_14831.ActPattern`, `patternOfPreAct`, `reluDiagMatrix`,
  `ReLUNetwork.activationRegion`, `ReLUNetwork.closedActivationRegion`,
  `ReLUNetwork.convex_closedActivationRegion`, `ReLUNetwork.isClosed_closedActivationRegion`,
  `ReLUNetwork.eqOn_closedActivationRegion_forwardPreOut`: activation patterns, convex polyhedral
  partition, and continuous piecewise affine (`CPWA`) structure.
- `Papers.arxiv_2603_14831.NeuralVertex`, `NeuralEdge`, `neuralGraph`,
  `neuralGraph_isLoopless`, `VertexStalkIdx`, `EdgeStalkIdx`, `vertexStalk`, `edgeStalk`: neural
  path graph and stalk bundles.
- `Papers.arxiv_2603_14831.extVec`, `onesVec`, `extWeightMatrix`, `toEuclideanLinear`,
  `extWeightLinear`, `projFirstLinear`, `reluLinear`, `neuralSheaf`, `stateNeuralSheaf`:
  extended operators, ReLU projections, frozen and state-dependent neural sheaves.
- `Papers.arxiv_2603_14831.FreeCoords`, `freeInclude`, `extractFreeCoords`, `freeSubspace`,
  `freeCoordsEquiv`, `boundaryCochain`, `embedState`, `ReducedFreeCoords`, `reducedFreeInclude`,
  `extractReducedFreeCoords`, `reducedFreeSubspace`, `reducedFreeCoordsEquiv`,
  `reducedBoundaryCochain`, `reducedEmbedState`: free and boundary coordinate splittings.
- `Papers.arxiv_2603_14831.forwardPassFreeCoords`, `forwardPassReducedFreeCoords`,
  `forwardPassCochain`, `coboundary_forwardPassCochain_eq_zero`,
  `eq_forwardPassFreeCoords_of_coboundary_stateNeuralSheaf_eq_zero`: forward-pass cocycle
  characterization on the state-dependent neural sheaf.

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  - `\label{subsec:NNs}`, `\label{eq:output-layer}`:
    `ReLUNetwork`, `ReLUNetwork.layerPostAct`, `ReLUNetwork.layerPreAct`,
    `ReLUNetwork.forwardPreOut`, `ReLUNetwork.forwardEval`.
  - `\label{rem:CPWA}`: `ActPattern`, `ReLUNetwork.activationRegion`,
    `ReLUNetwork.closedActivationRegion`, `ReLUNetwork.iUnion_activationRegion`,
    `ReLUNetwork.pairwise_disjoint_activationRegion`, `ReLUNetwork.convex_closedActivationRegion`,
    `ReLUNetwork.isClosed_closedActivationRegion`,
    `ReLUNetwork.eqOn_closedActivationRegion_forwardPreOut`,
    `ReLUNetwork.continuous_forwardPreOut`.
  - `\label{subsec:networks-to-sheaves}`,
    `\label{eq:output-edge}`: `extVec`, `onesVec`, `extWeightMatrix`, `extWeightLinear`,
    `reluDiagMatrix`, `reluLinear`, `projFirstLinear`, `NeuralVertex`, `NeuralEdge`,
    `neuralGraph`, `vertexStalk`, `edgeStalk`, `neuralSheaf`.
  - `\label{subsec:harmonic-extension}`,
    `\label{rem:reduced-system}`: `FreeCoords`, `freeSubspace`, `boundaryCochain`,
    `embedState`, `ReducedFreeCoords`, `reducedFreeSubspace`, `reducedBoundaryCochain`,
    `reducedEmbedState`, `stateNeuralSheaf`, `forwardPassCochain`,
    `coboundary_forwardPassCochain_eq_zero`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Function Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2603_14831

/-! ## 1. Feedforward ReLU Networks -/

/-- A `k`-hidden-layer feedforward ReLU neural network with layer dimensions `widths 0 .. k+1`,
weight matrices `weights ℓ`, and bias vectors `biases ℓ`. -/
@[ext] structure ReLUNetwork (k : ℕ) : Type where
  /-- Layer dimensions `n_0, n_1, ..., n_{k+1}`. -/
  widths : Fin (k + 2) → ℕ
  /-- Weight matrix `W^{(ℓ+1)} ∈ ℝ^{n_{ℓ+1} × n_ℓ}` for each layer `ℓ : Fin (k + 1)`. -/
  weights : ∀ ℓ : Fin (k + 1), Matrix (Fin (widths ℓ.succ)) (Fin (widths ℓ.castSucc)) ℝ
  /-- Bias vector `b^{(ℓ+1)} ∈ ℝ^{n_{ℓ+1}}` for each layer `ℓ : Fin (k + 1)`. -/
  biases : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ))

namespace ReLUNetwork

private noncomputable def layerPostActAux {k : ℕ} (N : ReLUNetwork k)
    (x : EuclideanSpace ℝ (Fin (N.widths 0))) :
    ∀ m : ℕ, (hm : m < k + 1) → EuclideanSpace ℝ (Fin (N.widths ⟨m, Nat.lt_succ_of_lt hm⟩))
  | 0, _ => x
  | m + 1, hm =>
      let hm0 : m < k + 1 := Nat.lt_trans (Nat.lt_succ_self m) hm
      let ℓ : Fin (k + 1) := ⟨m, hm0⟩
      reluVec (WithLp.toLp 2 (N.weights ℓ *ᵥ (layerPostActAux N x m hm0).ofLp) + N.biases ℓ)

/-- Post-activation vector `a^{(ℓ)}` at layer `ℓ : Fin (k + 1)` (`a^{(0)} = x`). -/
noncomputable def layerPostAct {k : ℕ} (N : ReLUNetwork k)
    (x : EuclideanSpace ℝ (Fin (N.widths 0))) (ℓ : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc)) := layerPostActAux N x ℓ.val ℓ.isLt

/-- Pre-activation vector `z^{(ℓ+1)} = W^{(ℓ+1)} a^{(ℓ)} + b^{(ℓ+1)}` for `ℓ : Fin (k + 1)`. -/
noncomputable def layerPreAct {k : ℕ} (N : ReLUNetwork k)
    (x : EuclideanSpace ℝ (Fin (N.widths 0))) (ℓ : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (N.widths ℓ.succ)) :=
  WithLp.toLp 2 (N.weights ℓ *ᵥ (N.layerPostAct x ℓ).ofLp) + N.biases ℓ

/-- Pre-output network evaluation `z^{(k+1)}(x)` prior to final activation `φ`. -/
noncomputable def forwardPreOut {k : ℕ} (N : ReLUNetwork k)
    (x : EuclideanSpace ℝ (Fin (N.widths 0))) :
    EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) := N.layerPreAct x (Fin.last k)

/-- Full forward-pass network output `φ(z^{(k+1)}(x))`. -/
noncomputable def forwardEval {k : ℕ} (N : ReLUNetwork k)
    (φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (x : EuclideanSpace ℝ (Fin (N.widths 0))) :
    EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) := φ (N.forwardPreOut x)

section EvalEqs
variable {k : ℕ} (N : ReLUNetwork k) (x : EuclideanSpace ℝ (Fin (N.widths 0)))

theorem layerPreAct_eq (ℓ : Fin (k + 1)) :
    N.layerPreAct x ℓ = WithLp.toLp 2 (N.weights ℓ *ᵥ (N.layerPostAct x ℓ).ofLp) + N.biases ℓ := by
  rfl
theorem forwardPreOut_eq : N.forwardPreOut x = N.layerPreAct x (Fin.last k) := by rfl
@[simp] theorem layerPostAct_zero : N.layerPostAct x 0 = x := by rfl
@[simp] theorem layerPostAct_succ (j : Fin k) :
    N.layerPostAct x j.succ = reluVec (N.layerPreAct x j.castSucc) := by rfl
@[simp] theorem forwardEval_eq
    (φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    N.forwardEval φ x = φ (N.forwardPreOut x) := by rfl

end EvalEqs

/-- Forward pass with the identity output activation equals `N.forwardPreOut`. -/
theorem forwardEval_id {k : ℕ} (N : ReLUNetwork k) :
    N.forwardEval id = N.forwardPreOut := by funext x; rfl

end ReLUNetwork

/-! ## 2. Extended Vectors, Linear Operators, and ReLU Matrices -/

section LinearOperators

/-- Concatenated extended vector `(a, c) ∈ ℝ^{m + n}` represented on `Fin m ⊕ Fin n`. -/
noncomputable def extVec {m n : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim a.ofLp c.ofLp)

theorem extVec_def {m n : ℕ} (a : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    extVec a c = WithLp.toLp 2 (Sum.elim a.ofLp c.ofLp) := by rfl
@[simp, grind =] theorem extVec_inl {m n : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (i : Fin m) : (extVec a c).ofLp (Sum.inl i) = a.ofLp i := by
  rfl
@[simp, grind =] theorem extVec_inr {m n : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (j : Fin n) : (extVec a c).ofLp (Sum.inr j) = c.ofLp j := by
  rfl
@[simp] theorem extVec_add {m n : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin m))
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) :
    extVec (a₁ + a₂) (c₁ + c₂) = extVec a₁ c₁ + extVec a₂ c₂ := by ext (i | j) <;> simp
@[simp] theorem extVec_smul {m n : ℕ} (r : ℝ) (a : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) : extVec (r • a) (r • c) = r • extVec a c := by
  ext (i | j) <;> simp
@[simp] theorem extVec_zero {m n : ℕ} :
    extVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext (i | j) <;> simp

/-- Inner product of concatenated vectors splits across the two coordinate blocks. -/
theorem inner_extVec {m n : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin m))
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (extVec a₁ c₁) (extVec a₂ c₂) = inner ℝ a₁ a₂ + inner ℝ c₁ c₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    extVec_inl, extVec_inr]

/-- Squared Euclidean norm of `extVec a c` equals `‖a‖² + ‖c‖²`. -/
theorem norm_sq_extVec {m n : ℕ} (a : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    ‖extVec a c‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, extVec_inl, extVec_inr]

/-- All-ones vector `1_n ∈ ℝ^n`. -/
noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)

theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ ↦ 1) := by rfl
@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : (onesVec n).ofLp i = 1 := by rfl

/-- Linear operator induced by a matrix `A : Matrix κ ι ℝ` on Euclidean spaces. -/
noncomputable def toEuclideanLinear {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun v := WithLp.toLp 2 (A *ᵥ v.ofLp)
  map_add' _ _ := by ext i; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext i; simp [Matrix.mulVec_smul]

theorem toEuclideanLinear_def {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) :
    toEuclideanLinear A =
      { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
        map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] } := by rfl
@[simp, grind =] theorem toEuclideanLinear_apply {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    (toEuclideanLinear A v).ofLp = A *ᵥ v.ofLp := by rfl
@[simp] theorem toEuclideanLinear_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    toEuclideanLinear (1 : Matrix ι ι ℝ) = LinearMap.id := by ext v i; simp
@[simp] theorem toEuclideanLinear_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix μ κ ℝ) (B : Matrix κ ι ℝ) :
    toEuclideanLinear (A * B) = (toEuclideanLinear A).comp (toEuclideanLinear B) := by
  ext v i; simp [Matrix.mulVec_mulVec]

/-- Adjoint of `toEuclideanLinear A` is `toEuclideanLinear Aᵀ`. -/
@[simp] theorem toEuclideanLinear_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) :
    (toEuclideanLinear A).toContinuousLinearMap.adjoint =
      (toEuclideanLinear Aᵀ).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, toEuclideanLinear_apply]
  have hdot : y.ofLp ⬝ᵥ (Aᵀ *ᵥ x.ofLp) = (A *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa [dotProduct, mul_comm] using hdot.symm

/-- Extended weight matrix `W̄ = (W | diag(b)) ∈ ℝ^{n × (m + n)}`. -/
noncomputable def extWeightMatrix {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.of (fun i ↦ Sum.elim (W i) (Matrix.diagonal b.ofLp i))

theorem extWeightMatrix_def {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    extWeightMatrix W b = Matrix.of (fun i ↦ Sum.elim (W i) (Matrix.diagonal b.ofLp i)) := by rfl
@[simp] theorem extWeightMatrix_apply_inl {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    extWeightMatrix W b i (Sum.inl j) = W i j := by rfl
@[simp] theorem extWeightMatrix_apply_inr {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    extWeightMatrix W b i (Sum.inr k) = if i = k then b.ofLp i else 0 := by
  simp [extWeightMatrix_def, Matrix.diagonal_apply]

/-- Linear restriction map induced by the extended weight matrix `W̄ = (W | diag(b))`. -/
noncomputable def extWeightLinear {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  toEuclideanLinear (extWeightMatrix W b)

theorem extWeightLinear_def {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    extWeightLinear W b = toEuclideanLinear (extWeightMatrix W b) := by rfl
theorem extWeightLinear_apply_extVec {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    extWeightLinear W b (extVec a c) =
      WithLp.toLp 2 (W *ᵥ a.ofLp) + WithLp.toLp 2 (fun i ↦ b.ofLp i * c.ofLp i) := by
  ext i; rw [extWeightLinear_def, toEuclideanLinear_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, extWeightMatrix_apply_inl,
    extWeightMatrix_apply_inr, extVec_inl, extVec_inr, PiLp.add_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp

@[simp] theorem extWeightLinear_extVec_ones {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m)) :
    extWeightLinear W b (extVec a (onesVec n)) = WithLp.toLp 2 (W *ᵥ a.ofLp) + b := by
  rw [extWeightLinear_apply_extVec]; ext i; simp

@[simp] theorem extWeightLinear_extVec_zero {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m)) :
    extWeightLinear W b (extVec a 0) = WithLp.toLp 2 (W *ᵥ a.ofLp) := by
  rw [extWeightLinear_apply_extVec]; ext i; simp

/-- Adjoint of `extWeightLinear W b` applied to `z` is `(Wᵀ z, b ⊙ z)`. -/
theorem extWeightLinear_adjoint_apply {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b z : EuclideanSpace ℝ (Fin n)) :
    (extWeightLinear W b).toContinuousLinearMap.adjoint z =
      extVec (toEuclideanLinear Wᵀ z) (WithLp.toLp 2 (fun i ↦ b.ofLp i * z.ofLp i)) := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearMap.coe_toContinuousLinearMap']
  let va : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ v.ofLp (Sum.inl j))
  let vc : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inr i))
  have hv : v = extVec va vc := by ext (j | i) <;> rfl
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [inner_extVec, extWeightLinear_apply_extVec, inner_add_left]
  have h1 : inner ℝ va (toEuclideanLinear Wᵀ z) = inner ℝ (WithLp.toLp 2 (W *ᵥ va.ofLp)) z := by
    change inner ℝ va ((toEuclideanLinear Wᵀ).toContinuousLinearMap z) = _
    rw [← toEuclideanLinear_adjoint, ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [h1]; congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Projection `P_m = (I_m | 0) : ℝ^{m + n} → ℝ^m` onto the first coordinate block. -/
noncomputable def projFirstLinear {m n : ℕ} :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inl i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

theorem projFirstLinear_def {m n : ℕ} :
    (projFirstLinear (m := m) (n := n)) =
      { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inl i))
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp } := by rfl
@[simp, grind =] theorem projFirstLinear_apply {m n : ℕ} (v : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (i : Fin m) : (projFirstLinear v).ofLp i = v.ofLp (Sum.inl i) := by rfl
@[simp] theorem projFirstLinear_extVec {m n : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) : projFirstLinear (extVec a c) = a := by ext i; simp

/-- Adjoint of `projFirstLinear` embeds `a` as `(a, 0)`. -/
@[simp] theorem projFirstLinear_adjoint_apply {m n : ℕ} (a : EuclideanSpace ℝ (Fin m)) :
    (projFirstLinear (m := m) (n := n)).toContinuousLinearMap.adjoint a = extVec a 0 := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearMap.coe_toContinuousLinearMap']
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    extVec_inl, extVec_inr, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- Diagonal `0/1` ReLU indicator matrix `R^s = diag(s)` for `s : Fin m → Bool`. -/
noncomputable def reluDiagMatrix {m : ℕ} (s : Fin m → Bool) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j ↦ if s j then 1 else 0)

theorem reluDiagMatrix_def {m : ℕ} (s : Fin m → Bool) :
    reluDiagMatrix s = Matrix.diagonal (fun j ↦ if s j then 1 else 0) := by rfl
@[simp] theorem reluDiagMatrix_mul_self {m : ℕ} (s : Fin m → Bool) :
    reluDiagMatrix s * reluDiagMatrix s = reluDiagMatrix s := by
  rw [reluDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; cases s i <;> simp
@[simp] theorem reluDiagMatrix_transpose {m : ℕ} (s : Fin m → Bool) :
    (reluDiagMatrix s)ᵀ = reluDiagMatrix s := by rw [reluDiagMatrix_def, Matrix.diagonal_transpose]

/-- Linear ReLU projection map `R^s : ℝ^m → ℝ^m` associated with `s : Fin m → Bool`. -/
noncomputable def reluLinear {m : ℕ} (s : Fin m → Bool) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  toEuclideanLinear (reluDiagMatrix s)

theorem reluLinear_def {m : ℕ} (s : Fin m → Bool) :
    reluLinear s = toEuclideanLinear (reluDiagMatrix s) := by rfl
@[simp, grind =] theorem reluLinear_apply {m : ℕ} (s : Fin m → Bool)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (reluLinear s z).ofLp i = if s i then z.ofLp i else 0 := by
  rw [reluLinear_def, toEuclideanLinear_apply, reluDiagMatrix_def, Matrix.mulVec_diagonal]
  cases s i <;> simp
@[simp] theorem reluLinear_comp_self {m : ℕ} (s : Fin m → Bool) :
    (reluLinear s).comp (reluLinear s) = reluLinear s := by
  rw [reluLinear_def, ← toEuclideanLinear_mul, reluDiagMatrix_mul_self]
@[simp] theorem reluLinear_adjoint {m : ℕ} (s : Fin m → Bool) :
    (reluLinear s).toContinuousLinearMap.adjoint = (reluLinear s).toContinuousLinearMap := by
  rw [reluLinear_def, toEuclideanLinear_adjoint, reluDiagMatrix_transpose]

/-- If `s` matches the weak sign of `z`, then `reluLinear s z = reluVec z`. -/
theorem reluLinear_eq_reluVec_of_sign {m : ℕ} (s : Fin m → Bool) (z : EuclideanSpace ℝ (Fin m))
    (hz : ∀ j : Fin m, if s j then 0 ≤ z.ofLp j else z.ofLp j ≤ 0) :
    reluLinear s z = reluVec z := by
  ext j; have hj := hz j
  cases hs : s j <;> simp only [hs, ↓reduceIte] at hj
  · simp [hs, reluScalar_def, max_eq_right hj]
  · simp [hs, reluScalar_def, max_eq_left hj]

@[simp] theorem reluLinear_decide_eq_reluVec {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    reluLinear (fun j ↦ decide (0 ≤ z.ofLp j)) z = reluVec z := by
  refine reluLinear_eq_reluVec_of_sign _ z fun j ↦ ?_
  by_cases hj : 0 ≤ z.ofLp j <;> simp [hj, le_of_not_ge]

end LinearOperators

/-! ## 3. Activation Patterns and CPWA Polyhedral Partition -/

section CPWARegions

/-- Boolean ReLU activation pattern across all `k` hidden layers `1 .. k`. -/
abbrev ActPattern {k : ℕ} (widths : Fin (k + 2) → ℕ) : Type :=
  ∀ ℓ : Fin k, Fin (widths ℓ.castSucc.succ) → Bool

/-- Sign pattern `z_j ≥ 0` induced by hidden pre-activation vectors `z`. -/
noncomputable def patternOfPreAct {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) : ActPattern widths :=
  fun ℓ j ↦ decide (0 ≤ (z ℓ).ofLp j)

theorem patternOfPreAct_def {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) :
    patternOfPreAct z = fun ℓ j ↦ decide (0 ≤ (z ℓ).ofLp j) := by rfl
@[simp, grind =] theorem patternOfPreAct_apply {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)))
    (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)) :
    patternOfPreAct z ℓ j = decide (0 ≤ (z ℓ).ofLp j) := by rfl

namespace ReLUNetwork

private noncomputable def affineLayerPostActAux {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) :
    ∀ m : ℕ, (hm : m < k + 1) →
      EuclideanSpace ℝ (Fin (N.widths 0)) →ᴬ[ℝ]
        EuclideanSpace ℝ (Fin (N.widths ⟨m, Nat.lt_succ_of_lt hm⟩))
  | 0, _ => ContinuousAffineMap.id ℝ _
  | m + 1, hm =>
      let hmk : m < k := Nat.lt_of_succ_lt_succ hm
      let hm0 : m < k + 1 := Nat.lt_succ_of_lt hmk
      let ℓ : Fin (k + 1) := ⟨m, hm0⟩
      (reluLinear (σ ⟨m, hmk⟩)).toContinuousLinearMap.toContinuousAffineMap.comp
        ((toEuclideanLinear (N.weights ℓ)).toContinuousLinearMap.toContinuousAffineMap.comp
          (affineLayerPostActAux N σ m hm0) + ContinuousAffineMap.const ℝ _ (N.biases ℓ))

/-- Continuous affine map giving post-activation `a^{(ℓ)}` on the `σ`-region. -/
noncomputable def affineLayerPostAct {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (ℓ : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (N.widths 0)) →ᴬ[ℝ] EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc)) :=
  affineLayerPostActAux N σ ℓ.val ℓ.isLt

/-- Continuous affine map giving pre-activation `z^{(ℓ+1)}` on the `σ`-region. -/
noncomputable def affineLayerPreAct {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (ℓ : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (N.widths 0)) →ᴬ[ℝ] EuclideanSpace ℝ (Fin (N.widths ℓ.succ)) :=
  (toEuclideanLinear (N.weights ℓ)).toContinuousLinearMap.toContinuousAffineMap.comp
    (N.affineLayerPostAct σ ℓ) + ContinuousAffineMap.const ℝ _ (N.biases ℓ)

/-- Continuous affine map representing `forwardPreOut` on the polyhedral region `σ`. -/
noncomputable def affineForwardPreOut {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    EuclideanSpace ℝ (Fin (N.widths 0)) →ᴬ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) := N.affineLayerPreAct σ (Fin.last k)

section AffineEqs
variable {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)

@[simp] theorem affineLayerPostAct_zero :
    N.affineLayerPostAct σ 0 = ContinuousAffineMap.id ℝ _ := by rfl
@[simp] theorem affineLayerPostAct_succ (j : Fin k) :
    N.affineLayerPostAct σ j.succ =
      (reluLinear (σ j)).toContinuousLinearMap.toContinuousAffineMap.comp
        (N.affineLayerPreAct σ j.castSucc) := by rfl
theorem affineLayerPreAct_apply (ℓ : Fin (k + 1)) (x : EuclideanSpace ℝ (Fin (N.widths 0))) :
    N.affineLayerPreAct σ ℓ x =
      WithLp.toLp 2 (N.weights ℓ *ᵥ (N.affineLayerPostAct σ ℓ x).ofLp) + N.biases ℓ := by rfl
theorem affineForwardPreOut_eq (x : EuclideanSpace ℝ (Fin (N.widths 0))) :
    N.affineForwardPreOut σ x = N.affineLayerPreAct σ (Fin.last k) x := by rfl

end AffineEqs

/-- Half-open polyhedral activation region where hidden pre-activations realize `σ`. -/
def activationRegion {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    Set (EuclideanSpace ℝ (Fin (N.widths 0))) :=
  {x | ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
    if σ ℓ j then 0 ≤ (N.layerPreAct x ℓ.castSucc).ofLp j
    else (N.layerPreAct x ℓ.castSucc).ofLp j < 0}

/-- Closed convex polyhedral activation region associated with pattern `σ`. -/
def closedActivationRegion {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    Set (EuclideanSpace ℝ (Fin (N.widths 0))) :=
  {x | ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
    if σ ℓ j then 0 ≤ (N.layerPreAct x ℓ.castSucc).ofLp j
    else (N.layerPreAct x ℓ.castSucc).ofLp j ≤ 0}

theorem mem_activationRegion_iff {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (x : EuclideanSpace ℝ (Fin (N.widths 0))) :
    x ∈ N.activationRegion σ ↔ ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
      if σ ℓ j then 0 ≤ (N.layerPreAct x ℓ.castSucc).ofLp j
      else (N.layerPreAct x ℓ.castSucc).ofLp j < 0 := Iff.rfl
theorem mem_closedActivationRegion_iff {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (x : EuclideanSpace ℝ (Fin (N.widths 0))) :
    x ∈ N.closedActivationRegion σ ↔ ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
      if σ ℓ j then 0 ≤ (N.layerPreAct x ℓ.castSucc).ofLp j
      else (N.layerPreAct x ℓ.castSucc).ofLp j ≤ 0 := Iff.rfl
theorem activationRegion_eq_preimage_patternOfPreAct {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) :
    N.activationRegion σ = {x | patternOfPreAct (fun ℓ ↦ N.layerPreAct x ℓ.castSucc) = σ} := by
  ext x; simp only [mem_activationRegion_iff, Set.mem_ofPred_eq, funext_iff, patternOfPreAct_apply]
  refine forall₂_congr fun ℓ j ↦ ?_; cases h : σ ℓ j <;> simp
theorem activationRegion_subset_closedActivationRegion {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) : N.activationRegion σ ⊆ N.closedActivationRegion σ := by
  intro x hx ℓ j; have h := hx ℓ j
  cases hs : σ ℓ j <;> simp only [hs, ↓reduceIte] at h ⊢
  · exact h.le
  · exact h
theorem iUnion_activationRegion {k : ℕ} (N : ReLUNetwork k) :
    (⋃ σ : ActPattern N.widths, N.activationRegion σ) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨patternOfPreAct (fun ℓ ↦ N.layerPreAct x ℓ.castSucc), ?_⟩
  rw [activationRegion_eq_preimage_patternOfPreAct]; rfl
theorem pairwise_disjoint_activationRegion {k : ℕ} (N : ReLUNetwork k) :
    Pairwise (Disjoint on N.activationRegion) := by
  intro σ₁ σ₂ hne; change Disjoint (N.activationRegion σ₁) (N.activationRegion σ₂)
  rw [Set.disjoint_left]; intro x h1 h2
  rw [activationRegion_eq_preimage_patternOfPreAct] at h1 h2
  exact hne (h1.symm.trans h2)
theorem iUnion_closedActivationRegion {k : ℕ} (N : ReLUNetwork k) :
    (⋃ σ : ActPattern N.widths, N.closedActivationRegion σ) = Set.univ :=
  Set.eq_univ_of_univ_subset <| N.iUnion_activationRegion ▸
    Set.iUnion_mono fun σ ↦ N.activationRegion_subset_closedActivationRegion σ

private def affineClosedPrefix {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) (m : ℕ) :
    Set (EuclideanSpace ℝ (Fin (N.widths 0))) :=
  {x | ∀ (ℓ : Fin k), ℓ.val < m → ∀ j : Fin (N.widths ℓ.castSucc.succ),
    if σ ℓ j then 0 ≤ (N.affineLayerPreAct σ ℓ.castSucc x).ofLp j
    else (N.affineLayerPreAct σ ℓ.castSucc x).ofLp j ≤ 0}

private lemma layer_eq_affine_of_closedPrefix {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) :
    ∀ (m : ℕ) (hm : m < k + 1) (x : EuclideanSpace ℝ (Fin (N.widths 0))),
      x ∈ affineClosedPrefix N σ m →
      N.layerPostAct x ⟨m, hm⟩ = N.affineLayerPostAct σ ⟨m, hm⟩ x
  | 0, _, _, _ => rfl
  | m + 1, hm, x, hx => by
      have hm' : m < k := Nat.lt_of_succ_lt_succ hm
      let j : Fin k := ⟨m, hm'⟩
      have hpost : N.layerPostAct x j.castSucc = N.affineLayerPostAct σ j.castSucc x :=
        layer_eq_affine_of_closedPrefix N σ m (Nat.lt_succ_of_lt hm') x
          (fun ℓ hℓ ↦ hx ℓ (Nat.lt_succ_of_lt hℓ))
      have hpre : N.layerPreAct x j.castSucc = N.affineLayerPreAct σ j.castSucc x := by
        rw [layerPreAct_eq, affineLayerPreAct_apply, hpost]
      change N.layerPostAct x j.succ = N.affineLayerPostAct σ j.succ x
      rw [layerPostAct_succ, affineLayerPostAct_succ, hpre]
      exact (reluLinear_eq_reluVec_of_sign (σ j) _ (hx j (Nat.lt_succ_self m))).symm

private lemma closedActivationRegion_eq_affineClosedPrefix {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) : N.closedActivationRegion σ = affineClosedPrefix N σ k := by
  ext x; constructor
  · intro hx
    have hstep : ∀ m : ℕ, m ≤ k → x ∈ affineClosedPrefix N σ m := by
      intro m; induction m with
      | zero => intro _ ℓ hℓ; exact absurd hℓ (Nat.not_lt_zero _)
      | succ m ih =>
          intro hm; have hpm := ih (Nat.le_of_succ_le hm); intro ℓ hℓ j
          have hpost : N.layerPostAct x ℓ.castSucc = N.affineLayerPostAct σ ℓ.castSucc x :=
            layer_eq_affine_of_closedPrefix N σ ℓ.val (Nat.lt_succ_of_lt ℓ.isLt) x
              (fun ℓ₂ hℓ₂ ↦ hpm ℓ₂ (Nat.lt_of_lt_of_le hℓ₂ (Nat.lt_succ_iff.mp hℓ)))
          have hpre : N.layerPreAct x ℓ.castSucc = N.affineLayerPreAct σ ℓ.castSucc x := by
            rw [layerPreAct_eq, affineLayerPreAct_apply, hpost]
          simpa [hpre] using hx ℓ j
    exact hstep k le_rfl
  · intro hx ℓ j
    have hpost : N.layerPostAct x ℓ.castSucc = N.affineLayerPostAct σ ℓ.castSucc x :=
      layer_eq_affine_of_closedPrefix N σ ℓ.val (Nat.lt_succ_of_lt ℓ.isLt) x
        (fun ℓ₂ _ ↦ hx ℓ₂ ℓ₂.isLt)
    have hpre : N.layerPreAct x ℓ.castSucc = N.affineLayerPreAct σ ℓ.castSucc x := by
      rw [layerPreAct_eq, affineLayerPreAct_apply, hpost]
    simpa [hpre] using hx ℓ ℓ.isLt j

private lemma closedActivationRegion_eq_iInter {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) :
    N.closedActivationRegion σ =
      ⋂ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
        ((EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousAffineMap.comp
          (N.affineLayerPreAct σ ℓ.castSucc)) ⁻¹'
          (if σ ℓ j then Set.Ici 0 else Set.Iic 0) := by
  rw [closedActivationRegion_eq_affineClosedPrefix]; ext x
  simp only [affineClosedPrefix, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
    ContinuousAffineMap.comp_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
    EuclideanSpace.coe_proj, Fin.isLt, true_imp_iff]
  refine forall₂_congr fun ℓ j ↦ ?_; cases σ ℓ j <;> simp

/-- On each `closedActivationRegion N σ`, `forwardPreOut` equals `affineForwardPreOut N σ`. -/
theorem eqOn_closedActivationRegion_forwardPreOut {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) :
    Set.EqOn N.forwardPreOut (N.affineForwardPreOut σ) (N.closedActivationRegion σ) := by
  intro x hx; rw [closedActivationRegion_eq_affineClosedPrefix] at hx
  have hpost : N.layerPostAct x (Fin.last k) = N.affineLayerPostAct σ (Fin.last k) x :=
    layer_eq_affine_of_closedPrefix N σ k (Nat.lt_succ_self k) x hx
  rw [forwardPreOut_eq, affineForwardPreOut_eq, layerPreAct_eq, affineLayerPreAct_apply, hpost]

/-- Each closed activation region is a convex polyhedral set in `ℝ^{n_0}`. -/
theorem convex_closedActivationRegion {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    Convex ℝ (N.closedActivationRegion σ) := by
  rw [closedActivationRegion_eq_iInter]
  refine convex_iInter fun ℓ ↦ convex_iInter fun j ↦ ?_
  change Convex ℝ (((EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousAffineMap.comp
    (N.affineLayerPreAct σ ℓ.castSucc)).toAffineMap ⁻¹' _)
  refine Convex.affine_preimage _ ?_
  cases σ ℓ j <;> simp [convex_Ici, convex_Iic]

/-- Each half-open activation region is convex in `ℝ^{n_0}`. -/
theorem convex_activationRegion {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    Convex ℝ (N.activationRegion σ) := by
  have heq : N.activationRegion σ =
      ⋂ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
        ((EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousAffineMap.comp
          (N.affineLayerPreAct σ ℓ.castSucc)).toAffineMap ⁻¹'
          (if σ ℓ j then Set.Ici 0 else Set.Iio 0) := by
    ext x
    simp only [mem_activationRegion_iff, Set.mem_iInter, Set.mem_preimage,
      ContinuousAffineMap.coe_toAffineMap, ContinuousAffineMap.comp_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, EuclideanSpace.coe_proj]
    constructor
    · intro hx ℓ j
      have hx' := N.activationRegion_subset_closedActivationRegion σ hx
      rw [closedActivationRegion_eq_affineClosedPrefix] at hx'
      have hpost : N.layerPostAct x ℓ.castSucc = N.affineLayerPostAct σ ℓ.castSucc x :=
        layer_eq_affine_of_closedPrefix N σ ℓ.val (Nat.lt_succ_of_lt ℓ.isLt) x
          (fun ℓ₂ _ ↦ hx' ℓ₂ ℓ₂.isLt)
      have hpre : N.layerPreAct x ℓ.castSucc = N.affineLayerPreAct σ ℓ.castSucc x := by
        rw [layerPreAct_eq, affineLayerPreAct_apply, hpost]
      have hxj := hx ℓ j; rw [hpre] at hxj
      cases hs : σ ℓ j
      · rw [hs] at hxj; simp only [Bool.false_eq_true, ↓reduceIte] at hxj ⊢; exact hxj
      · rw [hs] at hxj; simp only [↓reduceIte] at hxj ⊢; exact hxj
    · intro hx
      have hcl : x ∈ affineClosedPrefix N σ k := fun ℓ _ j ↦ by
        have hxj := hx ℓ j
        cases hs : σ ℓ j
        · rw [hs] at hxj; simp only [Bool.false_eq_true, ↓reduceIte] at hxj ⊢; exact hxj.le
        · rw [hs] at hxj; simp only [↓reduceIte] at hxj ⊢; exact hxj
      intro ℓ j
      have hpost : N.layerPostAct x ℓ.castSucc = N.affineLayerPostAct σ ℓ.castSucc x :=
        layer_eq_affine_of_closedPrefix N σ ℓ.val (Nat.lt_succ_of_lt ℓ.isLt) x
          (fun ℓ₂ _ ↦ hcl ℓ₂ ℓ₂.isLt)
      have hpre : N.layerPreAct x ℓ.castSucc = N.affineLayerPreAct σ ℓ.castSucc x := by
        rw [layerPreAct_eq, affineLayerPreAct_apply, hpost]
      have hxj := hx ℓ j; rw [hpre]
      cases hs : σ ℓ j
      · rw [hs] at hxj; simp only [Bool.false_eq_true, ↓reduceIte] at hxj ⊢; exact hxj
      · rw [hs] at hxj; simp only [↓reduceIte] at hxj ⊢; exact hxj
  rw [heq]; refine convex_iInter fun ℓ ↦ convex_iInter fun j ↦ Convex.affine_preimage _ ?_
  cases σ ℓ j <;> simp [convex_Ici, convex_Iio]

/-- Each closed activation region is closed in `ℝ^{n_0}`. -/
theorem isClosed_closedActivationRegion {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    IsClosed (N.closedActivationRegion σ) := by
  rw [closedActivationRegion_eq_iInter]
  refine isClosed_iInter fun ℓ ↦ isClosed_iInter fun j ↦
    IsClosed.preimage (ContinuousAffineMap.continuous _) ?_
  cases σ ℓ j <;> simp [isClosed_Ici, isClosed_Iic]

/-- Continuity of each layer post-activation map `x ↦ a^{(ℓ)}(x)`. -/
theorem continuous_layerPostAct {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin (k + 1)) :
    Continuous (fun x ↦ N.layerPostAct x ℓ) := by
  induction ℓ using Fin.induction with
  | zero => exact continuous_id
  | succ j ih =>
      have heq : (fun x ↦ N.layerPostAct x j.succ) =
          fun x ↦ reluVec (WithLp.toLp 2 (N.weights j.castSucc *ᵥ
            (N.layerPostAct x j.castSucc).ofLp) + N.biases j.castSucc) := by
        funext x; rw [layerPostAct_succ, layerPreAct_eq]
      rw [heq]
      have hlin : Continuous (fun v : EuclideanSpace ℝ (Fin (N.widths j.castSucc.castSucc)) ↦
          WithLp.toLp 2 (N.weights j.castSucc *ᵥ v.ofLp) + N.biases j.castSucc) :=
        ((toEuclideanLinear (N.weights j.castSucc)).toContinuousLinearMap.continuous).add
          continuous_const
      exact continuous_reluVec.comp (hlin.comp ih)

/-- Continuity of each layer pre-activation map `x ↦ z^{(ℓ+1)}(x)`. -/
theorem continuous_layerPreAct {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin (k + 1)) :
    Continuous (fun x ↦ N.layerPreAct x ℓ) := by
  have heq : (fun x ↦ N.layerPreAct x ℓ) =
      fun x ↦ toEuclideanLinear (N.weights ℓ) (N.layerPostAct x ℓ) + N.biases ℓ := by
    funext x; rw [layerPreAct_eq]; rfl
  rw [heq]
  exact ((toEuclideanLinear (N.weights ℓ)).toContinuousLinearMap.continuous.comp
    (N.continuous_layerPostAct ℓ)).add continuous_const

/-- Continuity of the global ReLU network pre-output function `x ↦ N.forwardPreOut x`. -/
theorem continuous_forwardPreOut {k : ℕ} (N : ReLUNetwork k) : Continuous N.forwardPreOut :=
  N.continuous_layerPreAct (Fin.last k)

end ReLUNetwork
end CPWARegions

/-! ## 4. Neural Path Graph, Stalks, and Neural Cellular Sheaves -/

section NeuralGraphAndSheaf

/-- Vertices of the neural path graph for a `k`-hidden-layer network. -/
inductive NeuralVertex (k : ℕ) : Type
  | vx | vz (ℓ : Fin (k + 1)) | va (ℓ : Fin k) | vy
  deriving DecidableEq

/-- Edges of the neural path graph: weight edges `ew`, activation edges `ea`, and output `ey`. -/
inductive NeuralEdge (k : ℕ) : Type
  | ew (ℓ : Fin (k + 1)) | ea (ℓ : Fin k) | ey
  deriving DecidableEq

/-- Equivalence packaging `NeuralVertex k` as a disjoint sum of finite types. -/
def neuralVertexEquiv (k : ℕ) : NeuralVertex k ≃ Unit ⊕ Fin (k + 1) ⊕ Fin k ⊕ Unit where
  toFun
    | .vx => Sum.inl () | .vz ℓ => Sum.inr (Sum.inl ℓ)
    | .va ℓ => Sum.inr (Sum.inr (Sum.inl ℓ)) | .vy => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl () => .vx | Sum.inr (Sum.inl ℓ) => .vz ℓ
    | Sum.inr (Sum.inr (Sum.inl ℓ)) => .va ℓ | Sum.inr (Sum.inr (Sum.inr ())) => .vy
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ℓ | ℓ | ⟨⟩ <;> rfl

/-- Equivalence packaging `NeuralEdge k` as a disjoint sum of finite types. -/
def neuralEdgeEquiv (k : ℕ) : NeuralEdge k ≃ Fin (k + 1) ⊕ Fin k ⊕ Unit where
  toFun | .ew ℓ => Sum.inl ℓ | .ea ℓ => Sum.inr (Sum.inl ℓ) | .ey => Sum.inr (Sum.inr ())
  invFun | Sum.inl ℓ => .ew ℓ | Sum.inr (Sum.inl ℓ) => .ea ℓ | Sum.inr (Sum.inr ()) => .ey
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ℓ | ℓ | ⟨⟩ <;> rfl

instance instFintypeNeuralVertex (k : ℕ) : Fintype (NeuralVertex k) :=
  Fintype.ofEquiv _ (neuralVertexEquiv k).symm

instance instFintypeNeuralEdge (k : ℕ) : Fintype (NeuralEdge k) :=
  Fintype.ofEquiv _ (neuralEdgeEquiv k).symm

private lemma sum_neuralVertex {k : ℕ} {M : Type*} [AddCommMonoid M] (f : NeuralVertex k → M) :
    ∑ v : NeuralVertex k, f v =
      f .vx + (∑ ℓ : Fin (k + 1), f (.vz ℓ)) + (∑ ℓ : Fin k, f (.va ℓ)) + f .vy := by
  rw [Fintype.sum_equiv (neuralVertexEquiv k) f
    (fun s ↦ match s with
      | Sum.inl () => f .vx | Sum.inr (Sum.inl ℓ) => f (.vz ℓ)
      | Sum.inr (Sum.inr (Sum.inl ℓ)) => f (.va ℓ) | Sum.inr (Sum.inr (Sum.inr ())) => f .vy)
    (fun v ↦ by cases v <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, add_assoc]

private lemma sum_neuralEdge {k : ℕ} {M : Type*} [AddCommMonoid M] (f : NeuralEdge k → M) :
    ∑ e : NeuralEdge k, f e =
      (∑ ℓ : Fin (k + 1), f (.ew ℓ)) + (∑ ℓ : Fin k, f (.ea ℓ)) + f .ey := by
  rw [Fintype.sum_equiv (neuralEdgeEquiv k) f
    (fun s ↦ match s with
      | Sum.inl ℓ => f (.ew ℓ) | Sum.inr (Sum.inl ℓ) => f (.ea ℓ)
      | Sum.inr (Sum.inr ()) => f .ey)
    (fun e ↦ by cases e <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, add_assoc]

/-- Oriented path graph `v_x — v_{z^{(1)}} — v_{a^{(1)}} — ... — v_{z^{(k+1)}} — v_y`. -/
@[expose] def neuralGraph (k : ℕ) : OrientedGraph (NeuralVertex k) (NeuralEdge k) where
  src | .ew ℓ => Fin.cases .vx .va ℓ | .ea ℓ => .vz ℓ.castSucc | .ey => .vz (Fin.last k)
  tgt | .ew ℓ => .vz ℓ | .ea ℓ => .va ℓ | .ey => .vy

@[simp] theorem neuralGraph_src_ew_zero (k : ℕ) : (neuralGraph k).src (.ew 0) = .vx := by rfl
@[simp] theorem neuralGraph_src_ew_succ (k : ℕ) (j : Fin k) :
    (neuralGraph k).src (.ew j.succ) = .va j := by rfl
@[simp] theorem neuralGraph_src_ea (k : ℕ) (ℓ : Fin k) :
    (neuralGraph k).src (.ea ℓ) = .vz ℓ.castSucc := by rfl
@[simp] theorem neuralGraph_src_ey (k : ℕ) :
    (neuralGraph k).src .ey = .vz (Fin.last k) := by rfl
@[simp] theorem neuralGraph_tgt_ew (k : ℕ) (ℓ : Fin (k + 1)) :
    (neuralGraph k).tgt (.ew ℓ) = .vz ℓ := by rfl
@[simp] theorem neuralGraph_tgt_ea (k : ℕ) (ℓ : Fin k) :
    (neuralGraph k).tgt (.ea ℓ) = .va ℓ := by rfl
@[simp] theorem neuralGraph_tgt_ey (k : ℕ) : (neuralGraph k).tgt .ey = .vy := by rfl

/-- The neural path graph has no self-loops. -/
theorem neuralGraph_isLoopless (k : ℕ) : (neuralGraph k).IsLoopless := by
  rw [OrientedGraph.isLoopless_iff]; intro e h
  cases e with
  | ew ℓ => refine Fin.cases (fun h' ↦ by cases h') (fun _ h' ↦ by cases h') ℓ h
  | ea _ => cases h
  | ey => cases h

/-- Coordinate index type for each vertex stalk of the neural sheaf. -/
abbrev VertexStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) : NeuralVertex k → Type
  | .vx => Fin (widths 0) ⊕ Fin (widths 1)
  | .vz ℓ => Fin (widths ℓ.succ)
  | .va ℓ => Fin (widths ℓ.castSucc.succ) ⊕ Fin (widths ℓ.succ.succ)
  | .vy => Fin (widths (Fin.last (k + 1)))

/-- Coordinate index type for each edge stalk of the neural sheaf. -/
abbrev EdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) : NeuralEdge k → Type
  | .ew ℓ => Fin (widths ℓ.succ)
  | .ea ℓ => Fin (widths ℓ.castSucc.succ)
  | .ey => Fin (widths (Fin.last (k + 1)))

instance instFintypeVertexStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (v : NeuralVertex k) :
    Fintype (VertexStalkIdx widths v) :=
  match v with
  | .vx => inferInstanceAs (Fintype (Fin (widths 0) ⊕ Fin (widths 1)))
  | .vz ℓ => inferInstanceAs (Fintype (Fin (widths ℓ.succ)))
  | .va ℓ => inferInstanceAs (Fintype (Fin (widths ℓ.castSucc.succ) ⊕ Fin (widths ℓ.succ.succ)))
  | .vy => inferInstanceAs (Fintype (Fin (widths (Fin.last (k + 1)))))
instance instDecidableEqVertexStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (v : NeuralVertex k) :
    DecidableEq (VertexStalkIdx widths v) :=
  match v with
  | .vx => inferInstanceAs (DecidableEq (Fin (widths 0) ⊕ Fin (widths 1)))
  | .vz ℓ => inferInstanceAs (DecidableEq (Fin (widths ℓ.succ)))
  | .va ℓ => inferInstanceAs
      (DecidableEq (Fin (widths ℓ.castSucc.succ) ⊕ Fin (widths ℓ.succ.succ)))
  | .vy => inferInstanceAs (DecidableEq (Fin (widths (Fin.last (k + 1)))))
instance instFintypeEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (e : NeuralEdge k) :
    Fintype (EdgeStalkIdx widths e) :=
  match e with
  | .ew ℓ => inferInstanceAs (Fintype (Fin (widths ℓ.succ)))
  | .ea ℓ => inferInstanceAs (Fintype (Fin (widths ℓ.castSucc.succ)))
  | .ey => inferInstanceAs (Fintype (Fin (widths (Fin.last (k + 1)))))
instance instDecidableEqEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (e : NeuralEdge k) :
    DecidableEq (EdgeStalkIdx widths e) :=
  match e with
  | .ew ℓ => inferInstanceAs (DecidableEq (Fin (widths ℓ.succ)))
  | .ea ℓ => inferInstanceAs (DecidableEq (Fin (widths ℓ.castSucc.succ)))
  | .ey => inferInstanceAs (DecidableEq (Fin (widths (Fin.last (k + 1)))))
/-- Vertex stalks `F(v)` of the neural sheaf (`EuclideanSpace` blocks). -/
abbrev vertexStalk {k : ℕ} (widths : Fin (k + 2) → ℕ) (v : NeuralVertex k) : Type :=
  EuclideanSpace ℝ (VertexStalkIdx widths v)
/-- Edge stalks `F(e)` of the neural sheaf. -/
abbrev edgeStalk {k : ℕ} (widths : Fin (k + 2) → ℕ) (e : NeuralEdge k) : Type :=
  EuclideanSpace ℝ (EdgeStalkIdx widths e)

/-- Frozen neural cellular sheaf `F_σ` for activation pattern `σ` and linear output map `φOut`. -/
noncomputable def neuralSheaf {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    Sheaf (neuralGraph k) (vertexStalk N.widths) (edgeStalk N.widths) where
  srcMap
    | .ew ℓ =>
        Fin.cases (motive := fun ℓ : Fin (k + 1) ↦
          vertexStalk N.widths ((neuralGraph k).src (.ew ℓ)) →ₗ[ℝ]
            edgeStalk N.widths (.ew ℓ))
          (extWeightLinear (N.weights 0) (N.biases 0))
          (fun j ↦ extWeightLinear (N.weights j.succ) (N.biases j.succ)) ℓ
    | .ea ℓ => reluLinear (σ ℓ)
    | .ey => φOut
  tgtMap | .ew _ => LinearMap.id | .ea _ => projFirstLinear | .ey => LinearMap.id

section NeuralSheafSimp
variable {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
variable (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
  EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))

@[simp] theorem neuralSheaf_ew_zero_srcMap :
    (neuralSheaf N σ φOut).srcMap (.ew 0) =
      extWeightLinear (N.weights 0) (N.biases 0) := by rfl
@[simp] theorem neuralSheaf_ew_succ_srcMap (j : Fin k) :
    (neuralSheaf N σ φOut).srcMap (.ew j.succ) =
      extWeightLinear (N.weights j.succ) (N.biases j.succ) := by rfl
@[simp] theorem neuralSheaf_ew_tgtMap (ℓ : Fin (k + 1)) :
    (neuralSheaf N σ φOut).tgtMap (.ew ℓ) = LinearMap.id := by rfl
@[simp] theorem neuralSheaf_ea_srcMap (ℓ : Fin k) :
    (neuralSheaf N σ φOut).srcMap (.ea ℓ) = reluLinear (σ ℓ) := by rfl
@[simp] theorem neuralSheaf_ea_tgtMap (ℓ : Fin k) :
    (neuralSheaf N σ φOut).tgtMap (.ea ℓ) = projFirstLinear := by rfl
@[simp] theorem neuralSheaf_ey_srcMap : (neuralSheaf N σ φOut).srcMap .ey = φOut := by rfl
@[simp] theorem neuralSheaf_ey_tgtMap :
    (neuralSheaf N σ φOut).tgtMap .ey = LinearMap.id := by rfl

end NeuralSheafSimp
end NeuralGraphAndSheaf

/-! ## 5. Free and Boundary Coordinate Decompositions -/

section FreeAndBoundaryCoordinates

/-- Free coordinates `ω = (z^{(1)}, a^{(1)}, ..., a^{(k)}, z^{(k+1)}, yHat)` identified
canonically with `OneCochain (edgeStalk widths)`. -/
abbrev FreeCoords {k : ℕ} (widths : Fin (k + 2) → ℕ) : Type := OneCochain (edgeStalk widths)

/-- Assemble `FreeCoords` from `(z, a, yHat)`. -/
noncomputable def mkFreeCoords {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ)))
    (a : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)))
    (yHat : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))) : FreeCoords widths :=
  WithLp.toLp 2 fun | .ew ℓ => z ℓ | .ea ℓ => a ℓ | .ey => yHat

section FreeCoordDefs
variable {k : ℕ} (widths : Fin (k + 2) → ℕ)

@[simp] theorem mkFreeCoords_ew {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ)))
    (a : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)))
    (yHat : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))) (ℓ : Fin (k + 1)) :
    mkFreeCoords z a yHat (.ew ℓ) = z ℓ := by rfl
@[simp] theorem mkFreeCoords_ea {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ)))
    (a : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)))
    (yHat : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))) (ℓ : Fin k) :
    mkFreeCoords z a yHat (.ea ℓ) = a ℓ := by rfl
@[simp] theorem mkFreeCoords_ey {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ)))
    (a : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)))
    (yHat : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))) :
    mkFreeCoords z a yHat .ey = yHat := by rfl

/-- Continuous projection extracting `z^{(ℓ+1)}` from `FreeCoords`. -/
noncomputable def freeZCLM (ℓ : Fin (k + 1)) :
    FreeCoords widths →L[ℝ] EuclideanSpace ℝ (Fin (widths ℓ.succ)) :=
  PiLp.proj 2 (edgeStalk widths) (.ew ℓ)
/-- Continuous projection extracting `a^{(ℓ+1)}` from `FreeCoords`. -/
noncomputable def freeACLM (ℓ : Fin k) :
    FreeCoords widths →L[ℝ] EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)) :=
  PiLp.proj 2 (edgeStalk widths) (.ea ℓ)
/-- Continuous projection extracting `yHat` from `FreeCoords`. -/
noncomputable def freeYHatCLM :
    FreeCoords widths →L[ℝ] EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) :=
  PiLp.proj 2 (edgeStalk widths) .ey

@[simp] theorem freeZCLM_apply (ℓ : Fin (k + 1)) (ω : FreeCoords widths) :
    freeZCLM widths ℓ ω = ω (.ew ℓ) := by rfl
@[simp] theorem freeACLM_apply (ℓ : Fin k) (ω : FreeCoords widths) :
    freeACLM widths ℓ ω = ω (.ea ℓ) := by rfl
@[simp] theorem freeYHatCLM_apply (ω : FreeCoords widths) :
    freeYHatCLM widths ω = ω .ey := by rfl

/-- Canonical isometric embedding of `FreeCoords` into `ZeroCochain (vertexStalk widths)`. -/
noncomputable def freeInclude :
    FreeCoords widths →ₗᵢ[ℝ] ZeroCochain (vertexStalk widths) where
  toLinearMap :=
    { toFun := fun ω ↦ WithLp.toLp 2 fun
        | .vx => 0 | .vz ℓ => ω (.ew ℓ) | .va ℓ => extVec (ω (.ea ℓ)) 0 | .vy => ω .ey
      map_add' := fun _ _ ↦ by
        ext v : 1; cases v
        · simp [PiLp.add_apply]
        · simp [PiLp.add_apply]
        · refine PiLp.ext fun s ↦ ?_; rcases s with i | j <;> simp [PiLp.add_apply]
        · simp [PiLp.add_apply]
      map_smul' := fun _ _ ↦ by
        ext v : 1; cases v
        · simp [PiLp.smul_apply]
        · simp [PiLp.smul_apply]
        · refine PiLp.ext fun s ↦ ?_; rcases s with i | j <;> simp [PiLp.smul_apply]
        · simp [PiLp.smul_apply] }
  norm_map' ω := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [ZeroCochain.norm_sq_eq_sum, OneCochain.norm_sq_eq_sum, sum_neuralVertex, sum_neuralEdge]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp [norm_sq_extVec]

@[simp] theorem freeInclude_vx (ω : FreeCoords widths) : freeInclude widths ω .vx = 0 := by rfl
@[simp] theorem freeInclude_vz (ω : FreeCoords widths) (ℓ : Fin (k + 1)) :
    freeInclude widths ω (.vz ℓ) = ω (.ew ℓ) := by rfl
@[simp] theorem freeInclude_va (ω : FreeCoords widths) (ℓ : Fin k) :
    freeInclude widths ω (.va ℓ) = extVec (ω (.ea ℓ)) 0 := by rfl
@[simp] theorem freeInclude_vy (ω : FreeCoords widths) :
    freeInclude widths ω .vy = ω .ey := by rfl

/-- Orthogonal projection from `ZeroCochain (vertexStalk widths)` onto `FreeCoords widths`. -/
noncomputable def extractFreeCoords :
    ZeroCochain (vertexStalk widths) →L[ℝ] FreeCoords widths :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkFreeCoords (fun ℓ ↦ x (.vz ℓ)) (fun ℓ ↦ projFirstLinear (x (.va ℓ)))
        (x .vy)
      map_add' := fun _ _ ↦ by ext e : 1; cases e <;> simp [PiLp.add_apply]
      map_smul' := fun _ _ ↦ by ext e : 1; cases e <;> simp [PiLp.smul_apply] }

@[simp] theorem extractFreeCoords_ew (x : ZeroCochain (vertexStalk widths)) (ℓ : Fin (k + 1)) :
    extractFreeCoords widths x (.ew ℓ) = x (.vz ℓ) := by rfl
@[simp] theorem extractFreeCoords_ea (x : ZeroCochain (vertexStalk widths)) (ℓ : Fin k) :
    extractFreeCoords widths x (.ea ℓ) = projFirstLinear (x (.va ℓ)) := by rfl
@[simp] theorem extractFreeCoords_ey (x : ZeroCochain (vertexStalk widths)) :
    extractFreeCoords widths x .ey = x .vy := by rfl
@[simp] theorem extractFreeCoords_freeInclude (ω : FreeCoords widths) :
    extractFreeCoords widths (freeInclude widths ω) = ω := by
  ext e : 1; cases e <;> simp

/-- Submodule `C⁰_Ω` of free coordinates inside `ZeroCochain (vertexStalk widths)`. -/
noncomputable def freeSubspace : Submodule ℝ (ZeroCochain (vertexStalk widths)) :=
  LinearMap.range (freeInclude widths).toLinearMap
/-- Isometric equivalence between `FreeCoords widths` and `freeSubspace widths`. -/
noncomputable def freeCoordsEquiv : FreeCoords widths ≃ₗᵢ[ℝ] freeSubspace widths :=
  (freeInclude widths).equivRange
theorem coe_freeCoordsEquiv (ω : FreeCoords widths) :
    ((freeCoordsEquiv widths ω : freeSubspace widths) : ZeroCochain (vertexStalk widths)) =
      freeInclude widths ω := by rfl
end FreeCoordDefs

private lemma inner_freeInclude {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : FreeCoords widths) (u : ZeroCochain (vertexStalk widths)) :
    inner ℝ (freeInclude widths ω) u =
      (∑ ℓ : Fin (k + 1), inner ℝ (ω (.ew ℓ)) (u (.vz ℓ))) +
      (∑ ℓ : Fin k, inner ℝ (ω (.ea ℓ)) (projFirstLinear (u (.va ℓ)))) +
      inner ℝ (ω .ey) (u .vy) := by
  rw [ZeroCochain.inner_eq_sum, sum_neuralVertex]
  simp only [freeInclude_vx, inner_zero_left, zero_add, freeInclude_vz, freeInclude_va,
    freeInclude_vy]
  have hsum : (∑ ℓ : Fin k, inner ℝ (extVec (ω (.ea ℓ)) 0) (u (.va ℓ))) =
      ∑ ℓ : Fin k, inner ℝ (ω (.ea ℓ)) (projFirstLinear (u (.va ℓ))) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← projFirstLinear_adjoint_apply, ContinuousLinearMap.adjoint_inner_left]; rfl
  rw [hsum]

theorem mem_freeSubspace_iff {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) :
    x ∈ freeSubspace widths ↔ x .vx = 0 ∧ ∀ (ℓ : Fin k) (j : Fin (widths ℓ.succ.succ)),
      (x (.va ℓ)).ofLp (Sum.inr j) = 0 := by
  constructor
  · rintro ⟨ω, rfl⟩; exact ⟨rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨hx, ha⟩; refine ⟨extractFreeCoords widths x, ?_⟩
    ext v : 1; cases v with
    | vx => exact hx.symm | vz _ => rfl | vy => rfl
    | va ℓ => exact PiLp.ext fun | .inl _ => rfl | .inr j => (ha ℓ j).symm

theorem mem_orthogonal_freeSubspace_iff {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (u : ZeroCochain (vertexStalk widths)) :
    u ∈ (freeSubspace widths)ᗮ ↔
      (∀ ℓ : Fin (k + 1), u (.vz ℓ) = 0) ∧
      (∀ (ℓ : Fin k) (i : Fin (widths ℓ.castSucc.succ)), (u (.va ℓ)).ofLp (Sum.inl i) = 0) ∧
      u .vy = 0 := by
  rw [Submodule.mem_orthogonal]; constructor
  · intro hu; refine ⟨fun ℓ ↦ ?_, fun ℓ i ↦ ?_, ?_⟩
    · let z0 : ∀ m : Fin (k + 1), EuclideanSpace ℝ (Fin (widths m.succ)) :=
        fun m ↦ if h : m = ℓ then h ▸ u (.vz ℓ) else 0
      let ω : FreeCoords widths := mkFreeCoords z0 (fun _ ↦ 0) 0
      have h0 := hu (freeInclude widths ω) ⟨ω, rfl⟩
      rw [inner_freeInclude] at h0
      have hz_sum : (∑ m : Fin (k + 1), inner ℝ (ω (.ew m)) (u (.vz m))) =
          inner ℝ (u (.vz ℓ)) (u (.vz ℓ)) := by
        rw [Finset.sum_eq_single ℓ (fun m _ hm ↦ by simp [ω, z0, hm])
          (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
        simp [ω, z0]
      simp only [hz_sum, ω, mkFreeCoords_ea, inner_zero_left, Finset.sum_const_zero, add_zero,
        mkFreeCoords_ey] at h0
      exact inner_self_eq_zero.mp h0
    · let a0 : ∀ m : Fin k, EuclideanSpace ℝ (Fin (widths m.castSucc.succ)) :=
        fun m ↦ if h : m = ℓ then h ▸ projFirstLinear (u (.va ℓ)) else 0
      let ω : FreeCoords widths := mkFreeCoords (fun _ ↦ 0) a0 0
      have h0 := hu (freeInclude widths ω) ⟨ω, rfl⟩
      rw [inner_freeInclude] at h0
      have ha_sum : (∑ m : Fin k, inner ℝ (ω (.ea m)) (projFirstLinear (u (.va m)))) =
          inner ℝ (projFirstLinear (u (.va ℓ))) (projFirstLinear (u (.va ℓ))) := by
        rw [Finset.sum_eq_single ℓ (fun m _ hm ↦ by simp [ω, a0, hm])
          (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
        simp [ω, a0]
      simp only [ha_sum, ω, mkFreeCoords_ew, inner_zero_left, Finset.sum_const_zero, zero_add,
        mkFreeCoords_ey, add_zero] at h0
      have hp : projFirstLinear (u (.va ℓ)) = 0 := inner_self_eq_zero.mp h0
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)) ↦ v.ofLp i) hp
    · let ω : FreeCoords widths := mkFreeCoords (fun _ ↦ 0) (fun _ ↦ 0) (u .vy)
      have h0 := hu (freeInclude widths ω) ⟨ω, rfl⟩
      rw [inner_freeInclude] at h0
      simp only [ω, mkFreeCoords_ew, inner_zero_left, Finset.sum_const_zero, mkFreeCoords_ea,
        add_zero, zero_add, mkFreeCoords_ey] at h0
      exact inner_self_eq_zero.mp h0
  · rintro ⟨hz, ha, hy⟩ _ ⟨ω, rfl⟩
    change inner ℝ (freeInclude widths ω) u = 0
    rw [inner_freeInclude]
    have ha' : ∀ ℓ : Fin k, projFirstLinear (u (.va ℓ)) = 0 := fun ℓ ↦ by ext i; exact ha ℓ i
    simp [hz, ha', hy]

theorem starProjection_freeSubspace_eq {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (x : ZeroCochain (vertexStalk widths)) :
    (freeSubspace widths).starProjection x = freeInclude widths (extractFreeCoords widths x) := by
  have hmem : freeInclude widths (extractFreeCoords widths x) ∈ freeSubspace widths :=
    ⟨extractFreeCoords widths x, rfl⟩
  have horth : x - freeInclude widths (extractFreeCoords widths x) ∈ (freeSubspace widths)ᗮ := by
    rw [mem_orthogonal_freeSubspace_iff]
    exact ⟨fun ℓ ↦ by simp [PiLp.sub_apply], fun ℓ i ↦ by simp [PiLp.sub_apply],
      by simp [PiLp.sub_apply]⟩
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

section BoundaryAndEmbed
variable {k : ℕ} (widths : Fin (k + 2) → ℕ) (xIn : EuclideanSpace ℝ (Fin (widths 0)))

/-- Boundary `0`-cochain holding `xIn` at `v_x` and ones blocks at `v_x` and `v_{a^{(ℓ)}}`. -/
noncomputable def boundaryCochain : ZeroCochain (vertexStalk widths) :=
  WithLp.toLp 2 fun
    | .vx => extVec xIn (onesVec (widths 1)) | .vz _ => 0
    | .va ℓ => extVec 0 (onesVec (widths ℓ.succ.succ)) | .vy => 0

@[simp] theorem boundaryCochain_vx :
    boundaryCochain widths xIn .vx = extVec xIn (onesVec (widths 1)) := by rfl
@[simp] theorem boundaryCochain_vz (ℓ : Fin (k + 1)) :
    boundaryCochain widths xIn (.vz ℓ) = 0 := by rfl
@[simp] theorem boundaryCochain_va (ℓ : Fin k) :
    boundaryCochain widths xIn (.va ℓ) = extVec 0 (onesVec (widths ℓ.succ.succ)) := by rfl
@[simp] theorem boundaryCochain_vy : boundaryCochain widths xIn .vy = 0 := by rfl

theorem boundaryCochain_mem_orthogonal_freeSubspace :
    boundaryCochain widths xIn ∈ (freeSubspace widths)ᗮ := by
  rw [mem_orthogonal_freeSubspace_iff]; exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Full `0`-cochain embedding `u ⊕ ω` combining boundary data `xIn` with free state `ω`. -/
noncomputable def embedState (ω : FreeCoords widths) : ZeroCochain (vertexStalk widths) :=
  boundaryCochain widths xIn + freeInclude widths ω

@[simp] theorem embedState_vx (ω : FreeCoords widths) :
    embedState widths xIn ω .vx = extVec xIn (onesVec (widths 1)) := by
  rw [embedState, PiLp.add_apply, boundaryCochain_vx, freeInclude_vx, add_zero]
@[simp] theorem embedState_vz (ω : FreeCoords widths) (ℓ : Fin (k + 1)) :
    embedState widths xIn ω (.vz ℓ) = ω (.ew ℓ) := by
  rw [embedState, PiLp.add_apply, boundaryCochain_vz, freeInclude_vz, zero_add]
@[simp] theorem embedState_va (ω : FreeCoords widths) (ℓ : Fin k) :
    embedState widths xIn ω (.va ℓ) = extVec (ω (.ea ℓ)) (onesVec (widths ℓ.succ.succ)) := by
  rw [embedState, PiLp.add_apply, boundaryCochain_va, freeInclude_va, ← extVec_add, zero_add,
    add_zero]
@[simp] theorem embedState_vy (ω : FreeCoords widths) :
    embedState widths xIn ω .vy = ω .ey := by
  rw [embedState, PiLp.add_apply, boundaryCochain_vy, freeInclude_vy, zero_add]
@[simp] theorem extractFreeCoords_embedState (ω : FreeCoords widths) :
    extractFreeCoords widths (embedState widths xIn ω) = ω := by
  ext e : 1; cases e <;> simp

end BoundaryAndEmbed
end FreeAndBoundaryCoordinates

/-! ## 6. Reduced Free Coordinates (Omitting `yHat` / Pinning Output) -/

section ReducedCoordinates

/-- Edges corresponding to the reduced free coordinates `(z^{(1)}, a^{(1)}, ..., z^{(k+1)})`. -/
inductive ReducedEdge (k : ℕ) : Type
  | rw (ℓ : Fin (k + 1)) | ra (ℓ : Fin k)
  deriving DecidableEq

/-- Equivalence packaging `ReducedEdge k` as `Fin (k + 1) ⊕ Fin k`. -/
def reducedEdgeEquiv (k : ℕ) : ReducedEdge k ≃ Fin (k + 1) ⊕ Fin k where
  toFun | .rw ℓ => Sum.inl ℓ | .ra ℓ => Sum.inr ℓ
  invFun | Sum.inl ℓ => .rw ℓ | Sum.inr ℓ => .ra ℓ
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ℓ | ℓ <;> rfl

instance instFintypeReducedEdge (k : ℕ) : Fintype (ReducedEdge k) :=
  Fintype.ofEquiv _ (reducedEdgeEquiv k).symm

/-- Inclusion of `ReducedEdge k` into `NeuralEdge k`. -/
abbrev ReducedEdge.toNeuralEdge {k : ℕ} : ReducedEdge k → NeuralEdge k
  | .rw ℓ => .ew ℓ | .ra ℓ => .ea ℓ

private lemma sum_reducedEdge {k : ℕ} {M : Type*} [AddCommMonoid M] (f : ReducedEdge k → M) :
    ∑ e : ReducedEdge k, f e = (∑ ℓ : Fin (k + 1), f (.rw ℓ)) + ∑ ℓ : Fin k, f (.ra ℓ) := by
  rw [Fintype.sum_equiv (reducedEdgeEquiv k) f
    (fun s ↦ match s with | Sum.inl ℓ => f (.rw ℓ) | Sum.inr ℓ => f (.ra ℓ))
    (fun e ↦ by cases e <;> rfl)]
  simp only [Fintype.sum_sum_type]

/-- Reduced free coordinates `(z^{(1)}, a^{(1)}, ..., a^{(k)}, z^{(k+1)})` omitting `yHat`. -/
abbrev ReducedFreeCoords {k : ℕ} (widths : Fin (k + 2) → ℕ) : Type :=
  PiLp 2 (fun e : ReducedEdge k ↦ edgeStalk widths e.toNeuralEdge)

/-- Assemble `ReducedFreeCoords` from `(z, a)`. -/
noncomputable def mkReducedFreeCoords {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ)))
    (a : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) : ReducedFreeCoords widths :=
  WithLp.toLp 2 fun | .rw ℓ => z ℓ | .ra ℓ => a ℓ

@[simp] theorem mkReducedFreeCoords_rw {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ)))
    (a : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) (ℓ : Fin (k + 1)) :
    mkReducedFreeCoords z a (.rw ℓ) = z ℓ := by rfl
@[simp] theorem mkReducedFreeCoords_ra {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (z : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ)))
    (a : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ))) (ℓ : Fin k) :
    mkReducedFreeCoords z a (.ra ℓ) = a ℓ := by rfl

section ReducedDefs
variable {k : ℕ} (widths : Fin (k + 2) → ℕ)

/-- Continuous projection extracting the reduced coordinates from `FreeCoords`. -/
noncomputable def reducedPartCLM : FreeCoords widths →L[ℝ] ReducedFreeCoords widths :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ω ↦ mkReducedFreeCoords (fun ℓ ↦ ω (.ew ℓ)) (fun ℓ ↦ ω (.ea ℓ))
      map_add' := fun _ _ ↦ by ext e : 1; cases e <;> simp [PiLp.add_apply]
      map_smul' := fun _ _ ↦ by ext e : 1; cases e <;> simp [PiLp.smul_apply] }

/-- Assemble `(ω_red, yHat)` into `FreeCoords`. -/
noncomputable def joinFreeCoords {widths : Fin (k + 2) → ℕ} (ω : ReducedFreeCoords widths)
    (yHat : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))) : FreeCoords widths :=
  mkFreeCoords (fun ℓ ↦ ω (.rw ℓ)) (fun ℓ ↦ ω (.ra ℓ)) yHat

@[simp] theorem reducedPartCLM_rw (ω : FreeCoords widths) (ℓ : Fin (k + 1)) :
    reducedPartCLM widths ω (.rw ℓ) = ω (.ew ℓ) := by rfl
@[simp] theorem reducedPartCLM_ra (ω : FreeCoords widths) (ℓ : Fin k) :
    reducedPartCLM widths ω (.ra ℓ) = ω (.ea ℓ) := by rfl
@[simp] theorem joinFreeCoords_ew {widths : Fin (k + 2) → ℕ} (ω : ReducedFreeCoords widths)
    (yHat : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))) (ℓ : Fin (k + 1)) :
    joinFreeCoords ω yHat (.ew ℓ) = ω (.rw ℓ) := by rfl
@[simp] theorem joinFreeCoords_ea {widths : Fin (k + 2) → ℕ} (ω : ReducedFreeCoords widths)
    (yHat : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))) (ℓ : Fin k) :
    joinFreeCoords ω yHat (.ea ℓ) = ω (.ra ℓ) := by rfl
@[simp] theorem joinFreeCoords_ey {widths : Fin (k + 2) → ℕ} (ω : ReducedFreeCoords widths)
    (yHat : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))) :
    joinFreeCoords ω yHat .ey = yHat := by rfl

theorem norm_sq_freeCoords_eq {widths : Fin (k + 2) → ℕ} (ω : FreeCoords widths) :
    ‖ω‖ ^ 2 = ‖reducedPartCLM widths ω‖ ^ 2 + ‖ω .ey‖ ^ 2 := by
  rw [OneCochain.norm_sq_eq_sum, PiLp.norm_sq_eq_of_L2, sum_neuralEdge, sum_reducedEdge]; simp

/-- Canonical isometric embedding of `ReducedFreeCoords` into `ZeroCochain (vertexStalk widths)`.
-/
noncomputable def reducedFreeInclude :
    ReducedFreeCoords widths →ₗᵢ[ℝ] ZeroCochain (vertexStalk widths) where
  toLinearMap :=
    { toFun := fun ω ↦ WithLp.toLp 2 fun
        | .vx => 0 | .vz ℓ => ω (.rw ℓ) | .va ℓ => extVec (ω (.ra ℓ)) 0 | .vy => 0
      map_add' := fun _ _ ↦ by
        ext v : 1; cases v
        · simp [PiLp.add_apply]
        · simp [PiLp.add_apply]
        · refine PiLp.ext fun s ↦ ?_; rcases s with i | j <;> simp [PiLp.add_apply]
        · simp [PiLp.add_apply]
      map_smul' := fun _ _ ↦ by
        ext v : 1; cases v
        · simp [PiLp.smul_apply]
        · simp [PiLp.smul_apply]
        · refine PiLp.ext fun s ↦ ?_; rcases s with i | j <;> simp [PiLp.smul_apply]
        · simp [PiLp.smul_apply] }
  norm_map' ω := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [ZeroCochain.norm_sq_eq_sum, PiLp.norm_sq_eq_of_L2, sum_neuralVertex, sum_reducedEdge]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp [norm_sq_extVec]

@[simp] theorem reducedFreeInclude_vx (ω : ReducedFreeCoords widths) :
    reducedFreeInclude widths ω .vx = 0 := by rfl
@[simp] theorem reducedFreeInclude_vz (ω : ReducedFreeCoords widths) (ℓ : Fin (k + 1)) :
    reducedFreeInclude widths ω (.vz ℓ) = ω (.rw ℓ) := by rfl
@[simp] theorem reducedFreeInclude_va (ω : ReducedFreeCoords widths) (ℓ : Fin k) :
    reducedFreeInclude widths ω (.va ℓ) = extVec (ω (.ra ℓ)) 0 := by rfl
@[simp] theorem reducedFreeInclude_vy (ω : ReducedFreeCoords widths) :
    reducedFreeInclude widths ω .vy = 0 := by rfl

/-- Orthogonal projection from `ZeroCochain (vertexStalk widths)` onto `ReducedFreeCoords`. -/
noncomputable def extractReducedFreeCoords :
    ZeroCochain (vertexStalk widths) →L[ℝ] ReducedFreeCoords widths :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkReducedFreeCoords (fun ℓ ↦ x (.vz ℓ))
        (fun ℓ ↦ projFirstLinear (x (.va ℓ)))
      map_add' := fun _ _ ↦ by ext e : 1; cases e <;> simp [PiLp.add_apply]
      map_smul' := fun _ _ ↦ by ext e : 1; cases e <;> simp [PiLp.smul_apply] }

@[simp] theorem extractReducedFreeCoords_rw (x : ZeroCochain (vertexStalk widths))
    (ℓ : Fin (k + 1)) : extractReducedFreeCoords widths x (.rw ℓ) = x (.vz ℓ) := by rfl
@[simp] theorem extractReducedFreeCoords_ra (x : ZeroCochain (vertexStalk widths)) (ℓ : Fin k) :
    extractReducedFreeCoords widths x (.ra ℓ) = projFirstLinear (x (.va ℓ)) := by rfl
@[simp] theorem extractReducedFreeCoords_reducedFreeInclude (ω : ReducedFreeCoords widths) :
    extractReducedFreeCoords widths (reducedFreeInclude widths ω) = ω := by
  ext e : 1; cases e <;> simp

/-- Submodule of reduced free coordinates inside `ZeroCochain (vertexStalk widths)`. -/
noncomputable def reducedFreeSubspace : Submodule ℝ (ZeroCochain (vertexStalk widths)) :=
  LinearMap.range (reducedFreeInclude widths).toLinearMap
/-- Isometric equivalence between `ReducedFreeCoords widths` and `reducedFreeSubspace widths`. -/
noncomputable def reducedFreeCoordsEquiv :
    ReducedFreeCoords widths ≃ₗᵢ[ℝ] reducedFreeSubspace widths :=
  (reducedFreeInclude widths).equivRange

theorem mem_reducedFreeSubspace_iff {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) :
    x ∈ reducedFreeSubspace widths ↔ x .vx = 0 ∧
      (∀ (ℓ : Fin k) (j : Fin (widths ℓ.succ.succ)), (x (.va ℓ)).ofLp (Sum.inr j) = 0) ∧
      x .vy = 0 := by
  constructor
  · rintro ⟨ω, rfl⟩; exact ⟨rfl, fun _ _ ↦ rfl, rfl⟩
  · rintro ⟨hx, ha, hy⟩; refine ⟨extractReducedFreeCoords widths x, ?_⟩
    ext v : 1; cases v with
    | vx => exact hx.symm | vz _ => rfl | vy => exact hy.symm
    | va ℓ => exact PiLp.ext fun | .inl _ => rfl | .inr j => (ha ℓ j).symm

section ReducedBoundary
variable (xIn : EuclideanSpace ℝ (Fin (widths 0)))
  (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))

/-- Boundary `0`-cochain holding input `xIn`, ones blocks, and pinned output target `yTarget`. -/
noncomputable def reducedBoundaryCochain : ZeroCochain (vertexStalk widths) :=
  WithLp.toLp 2 fun
    | .vx => extVec xIn (onesVec (widths 1)) | .vz _ => 0
    | .va ℓ => extVec 0 (onesVec (widths ℓ.succ.succ)) | .vy => yTarget

@[simp] theorem reducedBoundaryCochain_vx :
    reducedBoundaryCochain widths xIn yTarget .vx = extVec xIn (onesVec (widths 1)) := by rfl
@[simp] theorem reducedBoundaryCochain_vz (ℓ : Fin (k + 1)) :
    reducedBoundaryCochain widths xIn yTarget (.vz ℓ) = 0 := by rfl
@[simp] theorem reducedBoundaryCochain_va (ℓ : Fin k) :
    reducedBoundaryCochain widths xIn yTarget (.va ℓ) =
      extVec 0 (onesVec (widths ℓ.succ.succ)) := by rfl
@[simp] theorem reducedBoundaryCochain_vy :
    reducedBoundaryCochain widths xIn yTarget .vy = yTarget := by rfl
theorem reducedBoundaryCochain_mem_orthogonal :
    reducedBoundaryCochain widths xIn yTarget ∈ (reducedFreeSubspace widths)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro x ⟨ω, rfl⟩
  rw [ZeroCochain.inner_eq_sum, sum_neuralVertex]; simp [inner_extVec]

/-- Full `0`-cochain combining pinned `(xIn, yTarget)` with reduced free coordinates `ω`. -/
noncomputable def reducedEmbedState (ω : ReducedFreeCoords widths) :
    ZeroCochain (vertexStalk widths) :=
  reducedBoundaryCochain widths xIn yTarget + reducedFreeInclude widths ω

@[simp] theorem reducedEmbedState_vx (ω : ReducedFreeCoords widths) :
    reducedEmbedState widths xIn yTarget ω .vx = extVec xIn (onesVec (widths 1)) := by
  rw [reducedEmbedState, PiLp.add_apply, reducedBoundaryCochain_vx, reducedFreeInclude_vx,
    add_zero]
@[simp] theorem reducedEmbedState_vz (ω : ReducedFreeCoords widths) (ℓ : Fin (k + 1)) :
    reducedEmbedState widths xIn yTarget ω (.vz ℓ) = ω (.rw ℓ) := by
  rw [reducedEmbedState, PiLp.add_apply, reducedBoundaryCochain_vz, reducedFreeInclude_vz,
    zero_add]
@[simp] theorem reducedEmbedState_va (ω : ReducedFreeCoords widths) (ℓ : Fin k) :
    reducedEmbedState widths xIn yTarget ω (.va ℓ) =
      extVec (ω (.ra ℓ)) (onesVec (widths ℓ.succ.succ)) := by
  rw [reducedEmbedState, PiLp.add_apply, reducedBoundaryCochain_va, reducedFreeInclude_va,
    ← extVec_add, zero_add, add_zero]
@[simp] theorem reducedEmbedState_vy (ω : ReducedFreeCoords widths) :
    reducedEmbedState widths xIn yTarget ω .vy = yTarget := by
  rw [reducedEmbedState, PiLp.add_apply, reducedBoundaryCochain_vy, reducedFreeInclude_vy,
    add_zero]
theorem reducedEmbedState_eq_embedState (ω : ReducedFreeCoords widths) :
    reducedEmbedState widths xIn yTarget ω =
      embedState widths xIn (joinFreeCoords ω yTarget) := by
  ext v : 1; cases v <;> simp

end ReducedBoundary
end ReducedDefs
end ReducedCoordinates

/-! ## 7. State-Dependent Neural Sheaf, Coboundary Formulas, and Forward-Pass Section -/

section StateDependentAndForwardPass

/-- Activation pattern induced by the `z^{(ℓ+1)}` stalks of a `0`-cochain `x`. -/
noncomputable def patternOfCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) : ActPattern widths :=
  patternOfPreAct (fun ℓ ↦ x (.vz ℓ.castSucc))
/-- Activation pattern induced by `FreeCoords`. -/
noncomputable def patternOfFreeCoords {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ω : FreeCoords widths) : ActPattern widths :=
  patternOfPreAct (fun ℓ ↦ ω (.ew ℓ.castSucc))
/-- Activation pattern induced by `ReducedFreeCoords`. -/
noncomputable def patternOfReduced {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ω : ReducedFreeCoords widths) : ActPattern widths :=
  patternOfPreAct (fun ℓ ↦ ω (.rw ℓ.castSucc))

@[simp] theorem patternOfCochain_embedState {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0))) (ω : FreeCoords widths) :
    patternOfCochain (embedState widths xIn ω) = patternOfFreeCoords ω := by
  ext ℓ j; simp [patternOfCochain, patternOfFreeCoords]
@[simp] theorem patternOfCochain_reducedEmbedState {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (ω : ReducedFreeCoords widths) :
    patternOfCochain (reducedEmbedState widths xIn yTarget ω) = patternOfReduced ω := by
  ext ℓ j; simp [patternOfCochain, patternOfReduced]

/-- State-dependent neural cellular sheaf `F_x` whose activation pattern is determined by `x`. -/
noncomputable def stateNeuralSheaf {k : ℕ} (N : ReLUNetwork k)
    (x : ZeroCochain (vertexStalk N.widths))
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    Sheaf (neuralGraph k) (vertexStalk N.widths) (edgeStalk N.widths) :=
  neuralSheaf N (patternOfCochain x) φOut
theorem stateNeuralSheaf_def {k : ℕ} (N : ReLUNetwork k)
    (x : ZeroCochain (vertexStalk N.widths))
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    stateNeuralSheaf N x φOut = neuralSheaf N (patternOfCochain x) φOut := by rfl

section CoboundaryFormulas
variable {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
variable (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
  EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))

theorem coboundary_neuralSheaf_ew_zero (x : ZeroCochain (vertexStalk N.widths)) :
    ((neuralSheaf N σ φOut).coboundary x) (.ew 0) =
      x (.vz 0) - extWeightLinear (N.weights 0) (N.biases 0) (x .vx) := by
  rw [Sheaf.coboundary_apply]; rfl
theorem coboundary_neuralSheaf_ew_succ (x : ZeroCochain (vertexStalk N.widths)) (j : Fin k) :
    ((neuralSheaf N σ φOut).coboundary x) (.ew j.succ) =
      x (.vz j.succ) - extWeightLinear (N.weights j.succ) (N.biases j.succ) (x (.va j)) := by
  rw [Sheaf.coboundary_apply]; rfl
theorem coboundary_neuralSheaf_ea (x : ZeroCochain (vertexStalk N.widths)) (ℓ : Fin k) :
    ((neuralSheaf N σ φOut).coboundary x) (.ea ℓ) =
      projFirstLinear (x (.va ℓ)) - reluLinear (σ ℓ) (x (.vz ℓ.castSucc)) := by
  rw [Sheaf.coboundary_apply]; rfl
theorem coboundary_neuralSheaf_ey (x : ZeroCochain (vertexStalk N.widths)) :
    ((neuralSheaf N σ φOut).coboundary x) .ey = x .vy - φOut (x (.vz (Fin.last k))) := by
  rw [Sheaf.coboundary_apply]; rfl

theorem coboundary_neuralSheaf_embedState_ew_zero (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (ω : FreeCoords N.widths) :
    ((neuralSheaf N σ φOut).coboundary (embedState N.widths xIn ω)) (.ew 0) =
      ω (.ew 0) - (WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0) := by
  rw [coboundary_neuralSheaf_ew_zero, embedState_vz]
  exact congrArg (ω (.ew 0) - ·)
    ((congrArg (extWeightLinear (N.weights 0) (N.biases 0))
      (embedState_vx N.widths xIn ω)).trans
      (extWeightLinear_extVec_ones (N.weights 0) (N.biases 0) xIn))
theorem coboundary_neuralSheaf_embedState_ew_succ (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (ω : FreeCoords N.widths) (j : Fin k) :
    ((neuralSheaf N σ φOut).coboundary (embedState N.widths xIn ω)) (.ew j.succ) =
      ω (.ew j.succ) -
        (WithLp.toLp 2 (N.weights j.succ *ᵥ (ω (.ea j)).ofLp) + N.biases j.succ) := by
  rw [coboundary_neuralSheaf_ew_succ, embedState_vz, embedState_va, extWeightLinear_extVec_ones]
theorem coboundary_neuralSheaf_embedState_ea (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (ω : FreeCoords N.widths) (ℓ : Fin k) :
    ((neuralSheaf N σ φOut).coboundary (embedState N.widths xIn ω)) (.ea ℓ) =
      ω (.ea ℓ) - reluLinear (σ ℓ) (ω (.ew ℓ.castSucc)) := by
  rw [coboundary_neuralSheaf_ea, embedState_va, embedState_vz, projFirstLinear_extVec]
theorem coboundary_neuralSheaf_embedState_ey (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (ω : FreeCoords N.widths) :
    ((neuralSheaf N σ φOut).coboundary (embedState N.widths xIn ω)) .ey =
      ω .ey - φOut (ω (.ew (Fin.last k))) := by
  rw [coboundary_neuralSheaf_ey, embedState_vy, embedState_vz]

theorem coboundary_stateNeuralSheaf_embedState_ea (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (ω : FreeCoords N.widths) (ℓ : Fin k) :
    ((stateNeuralSheaf N (embedState N.widths xIn ω) φOut).coboundary
        (embedState N.widths xIn ω)) (.ea ℓ) =
      ω (.ea ℓ) - reluVec (ω (.ew ℓ.castSucc)) := by
  rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ea, patternOfCochain_embedState]
  have hp : patternOfFreeCoords ω ℓ = fun j ↦ decide (0 ≤ (ω (.ew ℓ.castSucc)).ofLp j) := rfl
  rw [hp, reluLinear_decide_eq_reluVec]

end CoboundaryFormulas

/-- Forward-pass values packed into `FreeCoords`. -/
noncomputable def forwardPassFreeCoords {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) : FreeCoords N.widths :=
  mkFreeCoords (N.layerPreAct xIn) (fun ℓ ↦ N.layerPostAct xIn ℓ.succ) (N.forwardPreOut xIn)

/-- Forward-pass values packed into `ReducedFreeCoords`. -/
noncomputable def forwardPassReducedFreeCoords {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) : ReducedFreeCoords N.widths :=
  mkReducedFreeCoords (N.layerPreAct xIn) (fun ℓ ↦ N.layerPostAct xIn ℓ.succ)

/-- Full forward-pass `0`-cochain `boundaryCochain xIn + freeInclude (forwardPassFreeCoords xIn)`.
-/
noncomputable def forwardPassCochain {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) : ZeroCochain (vertexStalk N.widths) :=
  embedState N.widths xIn (forwardPassFreeCoords N xIn)

@[simp] theorem forwardPassFreeCoords_ew {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ℓ : Fin (k + 1)) :
    forwardPassFreeCoords N xIn (.ew ℓ) = N.layerPreAct xIn ℓ := by rfl
@[simp] theorem forwardPassFreeCoords_ea {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ℓ : Fin k) :
    forwardPassFreeCoords N xIn (.ea ℓ) = N.layerPostAct xIn ℓ.succ := by rfl
@[simp] theorem forwardPassFreeCoords_ey {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    forwardPassFreeCoords N xIn .ey = N.forwardPreOut xIn := by rfl

/-- The forward-pass `0`-cochain is a cocycle (`δ = 0`) of the state-dependent neural sheaf. -/
theorem coboundary_forwardPassCochain_eq_zero {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    (stateNeuralSheaf N (forwardPassCochain N xIn) LinearMap.id).coboundary
        (forwardPassCochain N xIn) = 0 := by
  ext e : 1; rw [PiLp.zero_apply]; cases e with
  | ew ℓ =>
      refine Fin.cases ?_ ?_ ℓ
      · rw [stateNeuralSheaf_def, forwardPassCochain, coboundary_neuralSheaf_embedState_ew_zero,
          forwardPassFreeCoords_ew, ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero,
          sub_self]
      · intro j
        rw [stateNeuralSheaf_def, forwardPassCochain, coboundary_neuralSheaf_embedState_ew_succ,
          forwardPassFreeCoords_ew, forwardPassFreeCoords_ea, ReLUNetwork.layerPreAct_eq, sub_self]
  | ea ℓ =>
      rw [forwardPassCochain, coboundary_stateNeuralSheaf_embedState_ea, forwardPassFreeCoords_ea,
        forwardPassFreeCoords_ew, ReLUNetwork.layerPostAct_succ, sub_self]
  | ey =>
      rw [stateNeuralSheaf_def, forwardPassCochain, coboundary_neuralSheaf_embedState_ey,
        forwardPassFreeCoords_ey, forwardPassFreeCoords_ew, LinearMap.id_apply,
        ReLUNetwork.forwardPreOut_eq, sub_self]

/-- The forward-pass `0`-cochain is a global section of its induced neural sheaf. -/
theorem forwardPassCochain_mem_globalSections {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    forwardPassCochain N xIn ∈
      (stateNeuralSheaf N (forwardPassCochain N xIn) LinearMap.id).globalSections :=
  (Sheaf.mem_globalSections_iff _ _).mpr (coboundary_forwardPassCochain_eq_zero N xIn)

/-- Uniqueness of the self-consistent forward-pass global section: any `ω` whose embedded cochain
annihilates the state-dependent coboundary equals `forwardPassFreeCoords N xIn`. -/
theorem eq_forwardPassFreeCoords_of_coboundary_stateNeuralSheaf_eq_zero {k : ℕ}
    (N : ReLUNetwork k) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths)
    (hδ : (stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).coboundary
      (embedState N.widths xIn ω) = 0) :
    ω = forwardPassFreeCoords N xIn := by
  have hew : ∀ ℓ : Fin (k + 1), ω (.ew ℓ) = N.layerPreAct xIn ℓ := by
    intro ℓ; induction ℓ using Fin.induction with
    | zero =>
        have h0 := congrArg (fun c : OneCochain (edgeStalk N.widths) ↦ c (.ew 0)) hδ
        rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_zero, PiLp.zero_apply,
          sub_eq_zero] at h0
        rw [h0, ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero]
    | succ j ih =>
        have hea := congrArg (fun c : OneCochain (edgeStalk N.widths) ↦ c (.ea j)) hδ
        rw [coboundary_stateNeuralSheaf_embedState_ea, PiLp.zero_apply, sub_eq_zero] at hea
        have hew' := congrArg (fun c : OneCochain (edgeStalk N.widths) ↦ c (.ew j.succ)) hδ
        rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_succ, PiLp.zero_apply,
          sub_eq_zero] at hew'
        rw [hew', hea, ih]
        conv_rhs => rw [ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_succ]
  ext e : 1; cases e with
  | ew ℓ => exact hew ℓ
  | ea ℓ =>
      have hea := congrArg (fun c : OneCochain (edgeStalk N.widths) ↦ c (.ea ℓ)) hδ
      rw [coboundary_stateNeuralSheaf_embedState_ea, PiLp.zero_apply, sub_eq_zero] at hea
      rw [hea, hew ℓ.castSucc, forwardPassFreeCoords_ea, ReLUNetwork.layerPostAct_succ]
  | ey =>
      have hey := congrArg (fun c : OneCochain (edgeStalk N.widths) ↦ c .ey) hδ
      rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ey, PiLp.zero_apply,
        sub_eq_zero, LinearMap.id_apply] at hey
      rw [hey, hew (Fin.last k), forwardPassFreeCoords_ey, ReLUNetwork.forwardPreOut_eq]

end StateDependentAndForwardPass

end Papers.arxiv_2603_14831
