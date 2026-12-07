module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiahua Jiang and Carmeliza Navasca, "Proximal Gradient-based Low Rank Tensor Decomposition for
State Dependent Riccati Equation", arXiv:2605.21885, https://arxiv.org/abs/2605.21885. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Papers.arxiv_2605_21885.OptimalControl
public import Papers.arxiv_2605_21885.TensorCP

import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Semi-Discrete 1D Allen-Cahn Dynamics, Snapshot Tensors, POD Galerkin ROM, and SDRERO

Formalization of Section 4 (Numerical Approach: Section 4.1 Uncontrolled State Dynamics, Section 4.2
Construction of Tensor Data, and Section 4.4 Reduced Order Model & Algorithm 3)
of Jiang and Navasca (2026), `arXiv:2605.21885`:

1. **Semi-discrete 1D Allen-Cahn full-order model (Eq. (14), Eq. (15), Eq. (16))**:
   `ReducedOrderModel.discreteDiffusion1D`, `ReducedOrderModel.allenCahnReactionDiag`,
   `ReducedOrderModel.allenCahnMatrix`, `ReducedOrderModel.allenCahnFullDyn`,
   symmetry `ReducedOrderModel.isSymm_allenCahnMatrix`, homogeneous Neumann finite-difference
   action `ReducedOrderModel.allenCahnMatrix_mulVec_apply`, diffusion energy dissipation
   `ReducedOrderModel.dotProduct_discreteDiffusion1D_mulVec_nonpos`, and uniform equilibria at
   `0` and `±1`.
2. **Third-order snapshot tensor construction (Section 4.2)**:
   `ReducedOrderModel.snapshotTensor`, frontal-slice extraction
   `ReducedOrderModel.snapshotTensor_idx3`, and mode-3 matricization identity
   `ReducedOrderModel.mat3_snapshotTensor_apply`.
3. **POD basis and Galerkin reduced-order model (Section 4.4, lines 344-349)**:
   `ReducedOrderModel.podFactorProd`, `ReducedOrderModel.rank_podFactorProd_le`,
   `ReducedOrderModel.galerkinMatrix`, `ReducedOrderModel.galerkinInputMatrix`,
   `ReducedOrderModel.galerkinCostMatrix`, exact Galerkin residual orthogonality
   `ReducedOrderModel.galerkin_residual_orthogonal`, Euclidean inner-product invariance
   `ReducedOrderModel.galerkin_dotProduct_eq`, quadratic running-cost invariance
   `ReducedOrderModel.galerkin_runningCost_eq`, and positive-definiteness preservation
   `ReducedOrderModel.posDef_galerkinCostMatrix`.
4. **Reduced-order SDRE forward-Euler rollout (Algorithm 3, lines 350-369)**:
   `ReducedOrderModel.sdreroFeedbackGain`, `ReducedOrderModel.sdreroEulerStep`,
   `ReducedOrderModel.sdreroRollout`, `ReducedOrderModel.sdreroTerminalCost`, discrete-time
   Lyapunov energy contraction `ReducedOrderModel.sdrero_euler_step_lyapunov_decay`, and concrete
   `3 × 2` end-to-end reduced-order SDRE witnesses.

## Main declarations

* `ReducedOrderModel.discreteDiffusion1D`, `ReducedOrderModel.allenCahnReactionDiag`,
  `ReducedOrderModel.allenCahnMatrix`, `ReducedOrderModel.allenCahnFullDyn`,
  `ReducedOrderModel.isSymm_allenCahnMatrix`, `ReducedOrderModel.allenCahnMatrix_mulVec_apply`,
  `ReducedOrderModel.dotProduct_discreteDiffusion1D_mulVec_nonpos`,
  `ReducedOrderModel.allenCahnMatrix_mulVec_zero`, `ReducedOrderModel.allenCahnMatrix_mulVec_one`,
  `ReducedOrderModel.allenCahnMatrix_mulVec_neg_one`.
* `ReducedOrderModel.snapshotTensor`, `ReducedOrderModel.snapshotTensor_idx3`,
  `ReducedOrderModel.mat3_snapshotTensor_apply`.
* `ReducedOrderModel.podFactorProd`, `ReducedOrderModel.rank_podFactorProd_le`,
  `ReducedOrderModel.galerkinMatrix`, `ReducedOrderModel.galerkinInputMatrix`,
  `ReducedOrderModel.galerkinCostMatrix`, `ReducedOrderModel.galerkin_residual_orthogonal`,
  `ReducedOrderModel.galerkin_dotProduct_eq`, `ReducedOrderModel.galerkin_runningCost_eq`,
  `ReducedOrderModel.posDef_galerkinCostMatrix`, `ReducedOrderModel.isSymm_galerkinMatrix`.
* `ReducedOrderModel.sdreroFeedbackGain`, `ReducedOrderModel.sdreroEulerStep`,
  `ReducedOrderModel.sdreroRollout`, `ReducedOrderModel.sdreroTerminalCost`,
  `ReducedOrderModel.sdrero_euler_step_lyapunov_decay`,
  `ReducedOrderModel.exists_allenCahn_galerkin_sdrero_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.21885`, dated 2026-05-21):
* Section 4.1, Eq. (14) (lines 269-273) & Section 4.4, Eq. (16)
  (lines 328-343): `ReducedOrderModel.discreteDiffusion1D`,
  `ReducedOrderModel.allenCahnReactionDiag`, `ReducedOrderModel.allenCahnMatrix`,
  `ReducedOrderModel.allenCahnFullDyn`, `ReducedOrderModel.allenCahnMatrix_mulVec_apply`,
  `ReducedOrderModel.dotProduct_discreteDiffusion1D_mulVec_nonpos`.
* Section 4.2, Eq. (15) (lines 275-282): `ReducedOrderModel.snapshotTensor`,
  `ReducedOrderModel.snapshotTensor_idx3`, `ReducedOrderModel.mat3_snapshotTensor_apply`.
* Section 4.4, POD & Reduced Order Model (lines 344-349):
  `ReducedOrderModel.podFactorProd`, `ReducedOrderModel.rank_podFactorProd_le`,
  `ReducedOrderModel.galerkinMatrix`, `ReducedOrderModel.galerkinInputMatrix`,
  `ReducedOrderModel.galerkin_residual_orthogonal`, `ReducedOrderModel.posDef_galerkinCostMatrix`.
* Section 4.4, Algorithm 3 (lines 350-369):
  `ReducedOrderModel.sdreroFeedbackGain`, `ReducedOrderModel.sdreroEulerStep`,
  `ReducedOrderModel.sdreroRollout`, `ReducedOrderModel.sdreroTerminalCost`,
  `ReducedOrderModel.sdrero_euler_step_lyapunov_decay`.

See `README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2605_21885.ReducedOrderModel

open scoped Matrix

/-! ### 1. Semi-Discrete 1D Allen-Cahn Operator (Eq. (14), Eq. (16)) -/

section SemiDiscreteAllenCahn

/-- Homogeneous-Neumann 1D discrete diffusion operator `-(ν / h^2) • Matrix.neumannLaplacian1D d`,
realizing the boundary conditions `v_0 = v_1` and `v_{d-1} = v_{d-2}` (line 273). -/
noncomputable def discreteDiffusion1D (ν h : ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  -(ν / h ^ 2) • Matrix.neumannLaplacian1D d

theorem discreteDiffusion1D_def (ν h : ℝ) (d : ℕ) :
    discreteDiffusion1D ν h d = -(ν / h ^ 2) • Matrix.neumannLaplacian1D d := (rfl)

/-- Diagonal nonlinear reaction matrix `(1 / (2 * ξ^2)) • (1 - diag(v_i^2))` in Eq. (16)
(lines 330-341). -/
noncomputable def allenCahnReactionDiag {d : ℕ} (ξ : ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / (2 * ξ ^ 2)) •
    ((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal fun i ↦ v i ^ 2)

theorem allenCahnReactionDiag_def {d : ℕ} (ξ : ℝ) (v : Fin d → ℝ) :
    allenCahnReactionDiag ξ v =
      (1 / (2 * ξ ^ 2)) •
        ((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal fun i ↦ v i ^ 2) :=
  (rfl)

/-- State-dependent semi-discrete 1D Allen-Cahn system matrix
`A(v) = -(ν / h^2) Δ_N + (1 / (2 ξ^2)) (I_d - D_d(v))` from Eq. (16). -/
noncomputable def allenCahnMatrix {d : ℕ} (ν ξ h : ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  discreteDiffusion1D ν h d + allenCahnReactionDiag ξ v

theorem allenCahnMatrix_def {d : ℕ} (ν ξ h : ℝ) (v : Fin d → ℝ) :
    allenCahnMatrix ν ξ h v = discreteDiffusion1D ν h d + allenCahnReactionDiag ξ v := (rfl)

/-- Full-order controlled semi-discrete Allen-Cahn vector field
`A(v) *ᵥ v + B *ᵥ u` (Eq. (15), Eq. (16)). -/
noncomputable def allenCahnFullDyn {d m : ℕ} (ν ξ h : ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (v : Fin d → ℝ) (u : Fin m → ℝ) : Fin d → ℝ :=
  allenCahnMatrix ν ξ h v *ᵥ v + B *ᵥ u

theorem allenCahnFullDyn_def {d m : ℕ} (ν ξ h : ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (v : Fin d → ℝ) (u : Fin m → ℝ) :
    allenCahnFullDyn ν ξ h B v u = allenCahnMatrix ν ξ h v *ᵥ v + B *ᵥ u := (rfl)

/-- `allenCahnMatrix ν ξ h v` is symmetric for every state `v : Fin d → ℝ`. -/
theorem isSymm_allenCahnMatrix {d : ℕ} (ν ξ h : ℝ) (v : Fin d → ℝ) :
    (allenCahnMatrix ν ξ h v).IsSymm := by
  rw [allenCahnMatrix_def, discreteDiffusion1D_def, allenCahnReactionDiag_def]
  exact ((Matrix.isSymm_neumannLaplacian1D d).smul _).add
    ((Matrix.isSymm_one.sub (Matrix.isSymm_diagonal _)).smul _)

/-- Diffusion energy dissipation: for `0 ≤ ν`, `v ⬝ᵥ (discreteDiffusion1D ν h d *ᵥ v) ≤ 0`. -/
theorem dotProduct_discreteDiffusion1D_mulVec_nonpos {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (h : ℝ)
    (v : Fin d → ℝ) : v ⬝ᵥ (discreteDiffusion1D ν h d *ᵥ v) ≤ 0 := by
  rw [discreteDiffusion1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_neumannLaplacian1D_mulVec]
  have hsum : 0 ≤ ∑ i : Fin (d - 1), (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoef : 0 ≤ ν / h ^ 2 := div_nonneg hν (sq_nonneg h)
  nlinarith

/-- Entrywise action of `allenCahnMatrix ν ξ h v *ᵥ v`, exhibiting the interior second-difference
stencil, homogeneous Neumann boundary stencils, and cubic reaction
`-(1 / (2 ξ^2)) v_i (v_i^2 - 1)`. -/
theorem allenCahnMatrix_mulVec_apply {d : ℕ} (ν ξ h : ℝ) (v : Fin d → ℝ) (i : Fin d) :
    (allenCahnMatrix ν ξ h v *ᵥ v) i =
      -(ν / h ^ 2) * (Matrix.neumannLaplacian1D d *ᵥ v) i -
        (1 / (2 * ξ ^ 2)) * (v i * (v i ^ 2 - 1)) := by
  rw [allenCahnMatrix_def, Matrix.add_mulVec, Pi.add_apply, discreteDiffusion1D_def,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, allenCahnReactionDiag_def,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.one_mulVec, Matrix.mulVec_diagonal]
  ring

/-- The zero state `0` is an exact equilibrium of `allenCahnMatrix ν ξ h`. -/
theorem allenCahnMatrix_mulVec_zero {d : ℕ} (ν ξ h : ℝ) :
    allenCahnMatrix ν ξ h (0 : Fin d → ℝ) *ᵥ 0 = 0 := by
  ext i; simp [allenCahnMatrix_mulVec_apply]

/-- The uniform phase `v ≡ 1` is an exact equilibrium of `allenCahnMatrix ν ξ h`. -/
theorem allenCahnMatrix_mulVec_one {d : ℕ} (ν ξ h : ℝ) :
    allenCahnMatrix ν ξ h (Function.const (Fin d) 1) *ᵥ Function.const (Fin d) 1 = 0 := by
  ext i
  rw [allenCahnMatrix_mulVec_apply, Matrix.neumannLaplacian1D_mulVec_const_eq_zero]
  simp [Function.const_apply]

/-- The uniform phase `v ≡ -1` is an exact equilibrium of `allenCahnMatrix ν ξ h`. -/
theorem allenCahnMatrix_mulVec_neg_one {d : ℕ} (ν ξ h : ℝ) :
    allenCahnMatrix ν ξ h (Function.const (Fin d) (-1)) *ᵥ Function.const (Fin d) (-1) = 0 := by
  ext i
  rw [allenCahnMatrix_mulVec_apply, Matrix.neumannLaplacian1D_mulVec_const_eq_zero]
  simp [Function.const_apply]

end SemiDiscreteAllenCahn

/-! ### 2. Snapshot Tensor Assembly (Section 4.2) -/

section SnapshotTensor

variable {I J K : ℕ}

/-- Assembles a third-order snapshot tensor `T : TensorCP.Tensor3 I J K` whose `(i, j, k)` entry is
`snapshots k j i`, where `snapshots k j : Fin I → ℝ` is the spatial profile at time step `j` for
parameter sample `k` (Section 4.2, lines 275-282). -/
def snapshotTensor (snapshots : Fin K → Fin J → Fin I → ℝ) : TensorCP.Tensor3 I J K :=
  fun θ ↦ snapshots (θ 2) (θ 1) (θ 0)

theorem snapshotTensor_def (snapshots : Fin K → Fin J → Fin I → ℝ) :
    snapshotTensor snapshots = fun θ ↦ snapshots (θ 2) (θ 1) (θ 0) := (rfl)

@[simp, grind =] theorem snapshotTensor_idx3 (snapshots : Fin K → Fin J → Fin I → ℝ)
    (i : Fin I) (j : Fin J) (k : Fin K) :
    snapshotTensor snapshots (TensorCP.idx3 i j k) = snapshots k j i := (rfl)

/-- Mode-3 matricization of `snapshotTensor snapshots` places vectorized snapshot trajectory `k`
in row `k`. -/
@[grind =] theorem mat3_snapshotTensor_apply (snapshots : Fin K → Fin J → Fin I → ℝ)
    (k : Fin K) (p : Fin J × Fin I) :
    TensorCP.mat3 (snapshotTensor snapshots) k p = snapshots k p.1 p.2 := (rfl)

end SnapshotTensor

/-! ### 3. POD Basis and Galerkin Reduced-Order Model (Section 4.4) -/

section GalerkinROM

variable {I J d r m R : ℕ}

private lemma dotProduct_transpose_mulVec {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (x : q → ℝ) (y : p → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Factor-matrix product `X * Yᵀ : Matrix (Fin I) (Fin J) ℝ` formed from rank-`R` CP spatial and
temporal factor matrices `X : Matrix (Fin I) (Fin R) ℝ` and `Y : Matrix (Fin J) (Fin R) ℝ`
(line 344). -/
def podFactorProd (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) :
    Matrix (Fin I) (Fin J) ℝ :=
  X * Yᵀ

theorem podFactorProd_def (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) :
    podFactorProd X Y = X * Yᵀ := (rfl)

/-- The CP spatial-temporal product `X * Yᵀ` has matrix rank at most the CP rank `R`. -/
theorem rank_podFactorProd_le (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) :
    (podFactorProd X Y).rank ≤ R := by
  calc (podFactorProd X Y).rank
      = (X * Yᵀ).rank := (rfl)
    _ ≤ X.rank := Matrix.rank_mul_le_left X Yᵀ
    _ ≤ R := by simpa using X.rank_le_card_width

/-- Galerkin-projected reduced-order state matrix `A_red(v_red) = Pᵀ * A(P *ᵥ v_red) * P`
(line 348). -/
def galerkinMatrix (P : Matrix (Fin d) (Fin r) ℝ) (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (v_red : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Pᵀ * A (P *ᵥ v_red) * P

theorem galerkinMatrix_def (P : Matrix (Fin d) (Fin r) ℝ)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (v_red : Fin r → ℝ) :
    galerkinMatrix P A v_red = Pᵀ * A (P *ᵥ v_red) * P := (rfl)

/-- Galerkin-projected reduced-order input matrix `B_red(v_red) = Pᵀ * B(P *ᵥ v_red)`
(line 348). -/
def galerkinInputMatrix (P : Matrix (Fin d) (Fin r) ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (v_red : Fin r → ℝ) :
    Matrix (Fin r) (Fin m) ℝ :=
  Pᵀ * B (P *ᵥ v_red)

theorem galerkinInputMatrix_def (P : Matrix (Fin d) (Fin r) ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (v_red : Fin r → ℝ) :
    galerkinInputMatrix P B v_red = Pᵀ * B (P *ᵥ v_red) := (rfl)

/-- Galerkin-projected quadratic state-cost matrix `Q_red = Pᵀ * Q * P`. -/
def galerkinCostMatrix (P : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Pᵀ * Q * P

theorem galerkinCostMatrix_def (P : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    galerkinCostMatrix P Q = Pᵀ * Q * P := (rfl)

/-- Symmetry preservation under Galerkin projection: if `(A (P *ᵥ v_red)).IsSymm`, then
`(galerkinMatrix P A v_red).IsSymm`. -/
theorem isSymm_galerkinMatrix (P : Matrix (Fin d) (Fin r) ℝ)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {v_red : Fin r → ℝ}
    (hA : (A (P *ᵥ v_red)).IsSymm) : (galerkinMatrix P A v_red).IsSymm := by
  rw [galerkinMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- **Positive-definiteness preservation under orthonormal POD projection**: when `Q.PosDef` and
`Pᵀ * P = 1`, `galerkinCostMatrix P Q = Pᵀ * Q * P` is positive definite. -/
theorem posDef_galerkinCostMatrix {P : Matrix (Fin d) (Fin r) ℝ} (hP : Pᵀ * P = 1)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : (galerkinCostMatrix P Q).PosDef := by
  have hsymm : (galerkinCostMatrix P Q).IsSymm :=
    isSymm_galerkinMatrix (A := fun _ ↦ Q) (v_red := 0) P
      (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  have hPx_ne : P *ᵥ x ≠ 0 := by
    intro hzero
    apply hx
    calc x = (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (Pᵀ * P) *ᵥ x := by rw [hP]
      _ = Pᵀ *ᵥ (P *ᵥ x) := (Matrix.mulVec_mulVec x Pᵀ P).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ (galerkinCostMatrix P Q *ᵥ x) =
      star (P *ᵥ x) ⬝ᵥ (Q *ᵥ (P *ᵥ x)) := by
    rw [galerkinCostMatrix_def, star_trivial, star_trivial, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
  rw [hquad]
  exact hQ.dotProduct_mulVec_pos hPx_ne

/-- **Euclidean inner-product and norm invariance under orthonormal POD lifting**: when
`Pᵀ * P = 1`, `(P *ᵥ v_red) ⬝ᵥ (P *ᵥ w_red) = v_red ⬝ᵥ w_red`. -/
theorem galerkin_dotProduct_eq {P : Matrix (Fin d) (Fin r) ℝ} (hP : Pᵀ * P = 1)
    (v_red w_red : Fin r → ℝ) :
    (P *ᵥ v_red) ⬝ᵥ (P *ᵥ w_red) = v_red ⬝ᵥ w_red := by
  calc (P *ᵥ v_red) ⬝ᵥ (P *ᵥ w_red)
      = v_red ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ w_red)) := (dotProduct_transpose_mulVec P v_red (P *ᵥ w_red)).symm
    _ = v_red ⬝ᵥ ((Pᵀ * P) *ᵥ w_red) := by rw [Matrix.mulVec_mulVec]
    _ = v_red ⬝ᵥ w_red := by rw [hP, Matrix.one_mulVec]

/-- Quadratic LQR running cost is invariant under lifting `v = P *ᵥ v_red` with
`Q_red = galerkinCostMatrix P Q`. -/
theorem galerkin_runningCost_eq (P : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (v_red : Fin r → ℝ) (u : Fin m → ℝ) :
    OptimalControl.lqrRunningCost Q R (P *ᵥ v_red) u =
      OptimalControl.lqrRunningCost (galerkinCostMatrix P Q) R v_red u := by
  simp only [OptimalControl.lqrRunningCost_apply, galerkinCostMatrix_def]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]

/-- **Exact Galerkin residual orthogonality (Section 4.4, lines 344-348)**:
if `v_red : ℝ → Fin r → ℝ` satisfies the reduced-order ODE
`v_red'(t) = A_red(v_red(t)) *ᵥ v_red(t) + B_red(v_red(t)) *ᵥ u(t)`, then the lifted full-order
trajectory `v(t) = P *ᵥ v_red(t)` has full-order residual orthogonal to `range P`, i.e.,
`Pᵀ *ᵥ (v'(t) - (A(v(t)) *ᵥ v(t) + B(v(t)) *ᵥ u(t))) = 0`. -/
theorem galerkin_residual_orthogonal {P : Matrix (Fin d) (Fin r) ℝ} (hP : Pᵀ * P = 1)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    {v_red : ℝ → Fin r → ℝ} {dv_red : Fin r → ℝ} {u : Fin m → ℝ} {t : ℝ}
    (hv : HasDerivAt v_red dv_red t)
    (hode : dv_red =
      galerkinMatrix P A (v_red t) *ᵥ v_red t + galerkinInputMatrix P B (v_red t) *ᵥ u) :
    let v : ℝ → Fin d → ℝ := fun s ↦ P *ᵥ v_red s
    HasDerivAt v (P *ᵥ dv_red) t ∧
      Pᵀ *ᵥ (P *ᵥ dv_red - (A (v t) *ᵥ v t + B (v t) *ᵥ u)) = 0 := by
  intro v
  have hv_deriv : HasDerivAt v (P *ᵥ dv_red) t :=
    (Matrix.mulVecLin P).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv
  refine ⟨hv_deriv, ?_⟩
  have hleft : Pᵀ *ᵥ (P *ᵥ dv_red) = dv_red := by
    rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
  have hright : Pᵀ *ᵥ (A (v t) *ᵥ v t + B (v t) *ᵥ u) = dv_red := by
    dsimp only [v]
    rw [hode, galerkinMatrix_def, galerkinInputMatrix_def, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Matrix.mulVec_sub, hleft, hright, sub_self]

end GalerkinROM

/-! ### 4. Reduced-Order SDRE Forward-Euler Rollout (Algorithm 3) -/

section AlgorithmSDRERO

variable {r m : ℕ}

/-- Feedback gain `K_i = -R_i⁻¹ * B_iᵀ * Π_i` (cf. line 186 and Algorithm 3 line 359). -/
noncomputable def sdreroFeedbackGain (B : Matrix (Fin r) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (PiMat : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  -R⁻¹ * Bᵀ * PiMat

theorem sdreroFeedbackGain_def (B : Matrix (Fin r) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (PiMat : Matrix (Fin r) (Fin r) ℝ) :
    sdreroFeedbackGain B R PiMat = -R⁻¹ * Bᵀ * PiMat := (rfl)

/-- One forward-Euler closed-loop state update
`x_{i+1} = (1 + Δt • (A_i + B_i * K_i)) *ᵥ x_i` from Algorithm 3 (line 361). -/
def sdreroEulerStep (Δt : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin r) ℝ) (x : Fin r → ℝ) : Fin r → ℝ :=
  ((1 : Matrix (Fin r) (Fin r) ℝ) + Δt • (A + B * K)) *ᵥ x

theorem sdreroEulerStep_def (Δt : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin r) ℝ) (x : Fin r → ℝ) :
    sdreroEulerStep Δt A B K x = ((1 : Matrix (Fin r) (Fin r) ℝ) + Δt • (A + B * K)) *ᵥ x := (rfl)

/-- Multi-step forward-Euler rollout `(x_0, ..., x_n)` generated by time-dependent reduced
matrices `(A_i, B_i, K_i)`. -/
def sdreroRollout (Δt : ℝ) (A : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (B : ℕ → Matrix (Fin r) (Fin m) ℝ) (K : ℕ → Matrix (Fin m) (Fin r) ℝ)
    (x₀ : Fin r → ℝ) : ℕ → Fin r → ℝ
  | 0 => x₀
  | i + 1 => sdreroEulerStep Δt (A i) (B i) (K i) (sdreroRollout Δt A B K x₀ i)

@[simp, grind =] theorem sdreroRollout_zero (Δt : ℝ) (A : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (B : ℕ → Matrix (Fin r) (Fin m) ℝ) (K : ℕ → Matrix (Fin m) (Fin r) ℝ)
    (x₀ : Fin r → ℝ) : sdreroRollout Δt A B K x₀ 0 = x₀ := (rfl)

@[simp, grind =] theorem sdreroRollout_succ (Δt : ℝ) (A : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (B : ℕ → Matrix (Fin r) (Fin m) ℝ) (K : ℕ → Matrix (Fin m) (Fin r) ℝ)
    (x₀ : Fin r → ℝ) (i : ℕ) :
    sdreroRollout Δt A B K x₀ (i + 1) =
      sdreroEulerStep Δt (A i) (B i) (K i) (sdreroRollout Δt A B K x₀ i) := (rfl)

/-- Terminal quadratic cost `J = xᵀ *ᵥ (Π *ᵥ x)` from Algorithm 3 (line 364). -/
def sdreroTerminalCost (PiMat : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) : ℝ :=
  x ⬝ᵥ (PiMat *ᵥ x)

theorem sdreroTerminalCost_def (PiMat : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) :
    sdreroTerminalCost PiMat x = x ⬝ᵥ (PiMat *ᵥ x) := (rfl)

private lemma dotProduct_mulVec_symm_local {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

/-- **Discrete-time Lyapunov contraction for forward-Euler SDRE steps (Algorithm 3)**:
when `P.IsSymm`, `-(Mᵀ * P + P * M) - c • 1` is positive semidefinite (`c > 0`), and
`0 ≤ Δt` satisfies `Δt • (Mᵀ * P * M) ≤ (c / 2) • 1` in quadratic form, one forward-Euler step
`x' = (1 + Δt • M) *ᵥ x` decreases the quadratic energy by at least `(Δt * c / 2) * (x ⬝ᵥ x)`. -/
theorem sdrero_euler_step_lyapunov_decay {P : Matrix (Fin r) (Fin r) ℝ} (hP : P.IsSymm)
    {M : Matrix (Fin r) (Fin r) ℝ} {c Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hlyap : (-(Mᵀ * P + P * M) - c • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef)
    (hstep : ((c / 2) • (1 : Matrix (Fin r) (Fin r) ℝ) - Δt • (Mᵀ * P * M)).PosSemidef)
    (x : Fin r → ℝ) :
    let x' := ((1 : Matrix (Fin r) (Fin r) ℝ) + Δt • M) *ᵥ x
    x' ⬝ᵥ (P *ᵥ x') ≤ x ⬝ᵥ (P *ᵥ x) - (Δt * c / 2) * (x ⬝ᵥ x) := by
  intro x'
  have hx' : x' = x + Δt • (M *ᵥ x) := by
    dsimp only [x']; rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have h1 : x' ⬝ᵥ (P *ᵥ x') =
      x ⬝ᵥ (P *ᵥ x) + Δt * (2 * (x ⬝ᵥ (P *ᵥ (M *ᵥ x)))) +
        Δt ^ 2 * ((M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x))) := by
    rw [hx', Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_mulVec_symm_local hP (M *ᵥ x) x]
    ring
  have hpsd1 : 0 ≤ star x ⬝ᵥ ((-(Mᵀ * P + P * M) - c • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x) :=
    hlyap.dotProduct_mulVec_nonneg x
  have hlin : 2 * (x ⬝ᵥ (P *ᵥ (M *ᵥ x))) ≤ -c * (x ⬝ᵥ x) := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_neg, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec] at hpsd1
    rw [dotProduct_transpose_mulVec M x (P *ᵥ x),
      dotProduct_mulVec_symm_local hP (M *ᵥ x) x] at hpsd1
    linarith
  have hpsd2 : 0 ≤ star x ⬝ᵥ (((c / 2) • (1 : Matrix (Fin r) (Fin r) ℝ) -
      Δt • (Mᵀ * P * M)) *ᵥ x) :=
    hstep.dotProduct_mulVec_nonneg x
  have hquad : Δt * ((M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x))) ≤ (c / 2) * (x ⬝ᵥ x) := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec] at hpsd2
    rw [dotProduct_transpose_mulVec M x (P *ᵥ (M *ᵥ x))] at hpsd2
    linarith
  rw [h1]
  have hterm1 : Δt * (2 * (x ⬝ᵥ (P *ᵥ (M *ᵥ x)))) ≤ Δt * (-c * (x ⬝ᵥ x)) :=
    mul_le_mul_of_nonneg_left hlin hΔt
  have hterm2 : Δt ^ 2 * ((M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x))) ≤ Δt * ((c / 2) * (x ⬝ᵥ x)) := by
    calc Δt ^ 2 * ((M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)))
        = Δt * (Δt * ((M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)))) := by ring
      _ ≤ Δt * ((c / 2) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hquad hΔt
  linarith

end AlgorithmSDRERO

/-! ### 5. Concrete End-to-End Reduced-Order SDRE Witness -/

section Witnesses

/-- **Concrete `3 × 2` end-to-end reduced-order SDRE witness**:
- Semi-discrete 1D Allen-Cahn matrix `A = allenCahnMatrix 1 1 1 0` on `Fin 3`,
- Orthonormal `3 × 2` POD eigenbasis `P` (`Pᵀ * P = 1`) built from the first two discrete
  Neumann cosine modes `(1/√3, 1/√3, 1/√3)ᵀ` and `(1/√2, 0, -1/√2)ᵀ`,
- Positive-definite reduced cost `Q_red = galerkinCostMatrix P (2 • 1)` and `R_red = 1`,
- Reduced SDRE solution `PiMat = diag(2, 1)`, gain `K_red = sdreroFeedbackGain B_red R_red PiMat`,
  and strict energy contraction of `sdreroEulerStep (1 / 4) A_red B_red K_red` on a nonzero
  initial reduced state `x₀ = ![1, 0]`. -/
theorem exists_allenCahn_galerkin_sdrero_witness :
    ∃ (P : Matrix (Fin 3) (Fin 2) ℝ) (B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 2) ℝ)
      (Q : Matrix (Fin 3) (Fin 3) ℝ) (R PiMat : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ),
      Pᵀ * P = 1 ∧
      (galerkinCostMatrix P Q).PosDef ∧
      R.PosDef ∧
      PiMat.PosDef ∧
      OptimalControl.sdreResidual
        (galerkinMatrix P (allenCahnMatrix 1 1 1))
        (galerkinInputMatrix P B)
        (galerkinCostMatrix P Q) R PiMat 0 = 0 ∧
      x₀ ≠ 0 ∧
      let A_red := galerkinMatrix P (allenCahnMatrix 1 1 1) 0
      let B_red := galerkinInputMatrix P B 0
      let K_red := sdreroFeedbackGain B_red R PiMat
      let x₁ := sdreroEulerStep (1 / 4) A_red B_red K_red x₀
      sdreroTerminalCost PiMat x₁ < sdreroTerminalCost PiMat x₀ := by
  let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then 1 / Real.sqrt 3
    else (if i = 0 then 1 / Real.sqrt 2 else if i = 2 then -(1 / Real.sqrt 2) else 0)
  let B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ P
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let PiMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hP : Pᵀ * P = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
      field_simp [hsqrt2, hsqrt3] <;> norm_num
  have hQred_eq : galerkinCostMatrix P Q = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [galerkinCostMatrix_def]
    dsimp only [Q]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP]
  have hAred_eq : galerkinMatrix P (allenCahnMatrix 1 1 1) 0 =
      Matrix.diagonal ![1 / 2, -(1 / 2)] := by
    rw [galerkinMatrix_def, Matrix.mulVec_zero, allenCahnMatrix_def, discreteDiffusion1D_def,
      allenCahnReactionDiag_def]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [P, Matrix.mul_apply, Matrix.neumannLaplacian1D_apply, Fin.sum_univ_three] <;>
      field_simp [hsqrt2, hsqrt3] <;> norm_num
  have hBred_eq : galerkinInputMatrix P B 0 = 1 := by
    rw [galerkinInputMatrix_def]; exact hP
  have hsdre : OptimalControl.sdreResidual
      (galerkinMatrix P (allenCahnMatrix 1 1 1))
      (galerkinInputMatrix P B)
      (galerkinCostMatrix P Q) R PiMat 0 = 0 := by
    rw [OptimalControl.sdreResidual_def, hAred_eq, hBred_eq, hQred_eq]
    dsimp only [R, PiMat]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [inv_one, Matrix.transpose_one, Matrix.diagonal, Matrix.mul_apply] <;>
      norm_num
  have hx₀ : x₀ ≠ 0 := fun h ↦ by simpa [x₀] using congrFun h 0
  have hQpos : (galerkinCostMatrix P Q).PosDef := by
    open scoped ComplexOrder in
    exact posDef_galerkinCostMatrix hP (Matrix.PosDef.one.smul (by norm_num))
  have hRpos : R.PosDef := by
    open scoped ComplexOrder in
    exact Matrix.PosDef.one
  have hPipos : PiMat.PosDef := by
    open scoped ComplexOrder in
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  refine ⟨P, B, Q, R, PiMat, x₀, hP, hQpos, hRpos, hPipos, hsdre, hx₀, ?_⟩
  dsimp only
  simp [sdreroTerminalCost_def, sdreroEulerStep_def, sdreroFeedbackGain_def, hAred_eq, hBred_eq,
    R, PiMat, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

end Witnesses

end Papers.arxiv_2605_21885.ReducedOrderModel
