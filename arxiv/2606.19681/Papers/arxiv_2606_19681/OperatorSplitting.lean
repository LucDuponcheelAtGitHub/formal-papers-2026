module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Papers.arxiv_2606_19681.EulerianTransport
public import Papers.arxiv_2606_19681.LyapunovSource
public import Papers.arxiv_2606_19681.SemiLagrangian
public import Papers.arxiv_2606_19681.TransportStrangSplitting

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Strang Operator Splitting, Algorithm 1, and Computational Complexity

Formalization of Sections 4.4–4.5 of Shingyu Leung's preprint *A Moment-Based Eulerian Method for
Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows*
(`arXiv:2606.19681v1`),
covering:
1. Second-order Strang operator splitting both for bounded linear Banach-space generators (with
   non-commuting 2-point covariance-grid witness) and (via `TransportStrangSplitting`) for the
   **unbounded advection differential operator** `∂_t Q + u · ∇ Q = 0` coupled with the local
   Lyapunov source ODE (`Papers.arxiv_2606_19681.exactTransportOp`,
   `Papers.arxiv_2606_19681.continuousStrangStep`,
   `Papers.arxiv_2606_19681.continuousStrangRollout`,
   `Papers.arxiv_2606_19681.norm_continuousStrangStep_local_error_le`,
   `Papers.arxiv_2606_19681.norm_continuousStrangRollout_sub_le`).
2. Full `d`-dimensional Cartesian-grid Algorithm 1 (`momentVFTLEStepUnsymm`, `momentVFTLEStep`,
   `algorithm1CovField`, `algorithm1PullbackCov`, `algorithm1MomentVFTLE`) and minimum-eigenvalue
   PSD monitoring.
3. The `O(K M d(d+1)/2)` vs `O(K M²)` computational complexity reduction.

## Main declarations

- **Second-order Strang splitting**:
  `Papers.arxiv_2606_19681.strangSplittingGlobalError_le`,
  `Papers.arxiv_2606_19681.gridAdvectionCLM`,
  `Papers.arxiv_2606_19681.gridLyapunovSourceCLM`,
  `Papers.arxiv_2606_19681.strangSplittingGlobalError_finTwoGrid_witness`,
  plus the continuous-space transport-splitting declarations re-exported from
  `Papers.arxiv_2606_19681.TransportStrangSplitting`.
- **Algorithm 1 (`d`-dimensional Cartesian grid) & minimum-eigenvalue PSD monitoring**:
  `Papers.arxiv_2606_19681.momentVFTLEStepUnsymm`,
  `Papers.arxiv_2606_19681.momentVFTLEStep`,
  `Papers.arxiv_2606_19681.isSymm_momentVFTLEStepUnsymm`,
  `Papers.arxiv_2606_19681.isSymm_momentVFTLEStep`,
  `Papers.arxiv_2606_19681.momentVFTLEStep_eq_unsymm_of_isSymm`,
  `Papers.arxiv_2606_19681.algorithm1CovField`,
  `Papers.arxiv_2606_19681.algorithm1PullbackCov`,
  `Papers.arxiv_2606_19681.algorithm1MomentVFTLE`,
  `Papers.arxiv_2606_19681.posSemidef_symPart_iff_min_eigenvalues₀_nonneg`,
  `Papers.arxiv_2606_19681.forall_posSemidef_symPart_iff_inf'_min_eigenvalues₀_nonneg`,
  `Papers.arxiv_2606_19681.forall_posSemidef_symPart_cartesian_iff_inf'_min_eigenvalues₀_nonneg`.
- **Computational complexity comparison**:
  `Papers.arxiv_2606_19681.symMatrixDim`,
  `Papers.arxiv_2606_19681.finrank_selfAdjoint_matrix`,
  `Papers.arxiv_2606_19681.finrank_svec_euclideanSpace`,
  `Papers.arxiv_2606_19681.symMatrixDim_two`,
  `Papers.arxiv_2606_19681.symMatrixDim_three`,
  `Papers.arxiv_2606_19681.pdfVFTLEWork`,
  `Papers.arxiv_2606_19681.momentVFTLEWork`,
  `Papers.arxiv_2606_19681.momentVFTLEWork_le_pdfVFTLEWork`,
  `Papers.arxiv_2606_19681.momentVFTLEWork_lt_pdfVFTLEWork`,
  `Papers.arxiv_2606_19681.momentVFTLEWork_div_pdfVFTLEWork`,
  `Papers.arxiv_2606_19681.tendsto_momentVFTLEWork_div_pdfVFTLEWork`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Sections 4.4–4.5 (Algorithm 1, lines 635–685).
-/

public section

open Filter Function Matrix Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Second-Order Strang Operator Splitting -/

section StrangSplitting

/-- **Second-order (`O(dt²)`) global convergence of Strang splitting** for bounded linear source
and advection generators `L_src L_adv : X →L[ℝ] X` on a Banach space `X` (`0 ≤ dt`,
`(n : ℝ) * dt ≤ T`), instantiated from `TauCeti.Semigroups.StronglyContinuousSemigroup.strangStep`
and `norm_strangStep_ofBounded_pow_sub_le`. -/
theorem strangSplittingGlobalError_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (L_src L_adv : X →L[ℝ] X) {dt T : ℝ} (hdt : 0 ≤ dt) {n : ℕ}
    (hnT : (n : ℝ) * dt ≤ T) (Q₀ : X) :
    ‖(((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_src).strangStep
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_adv) dt) ^ n) Q₀ -
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (L_src + L_adv)).realOperator
        ((n : ℝ) * dt) Q₀‖ ≤
      (‖TauCeti.Semigroups.clmCommutator L_src
          (TauCeti.Semigroups.clmCommutator L_src L_adv)‖ / 24 +
        ‖TauCeti.Semigroups.clmCommutator L_adv
          (TauCeti.Semigroups.clmCommutator L_src L_adv)‖ / 12) *
        ((n : ℝ) * dt) * dt ^ 2 *
        Real.exp (2 * max (max ‖L_src‖ ‖L_adv‖) ‖L_src + L_adv‖ * T) * ‖Q₀‖ := by
  have h := TauCeti.Semigroups.StronglyContinuousSemigroup.norm_strangStep_ofBounded_pow_sub_le
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound L_src)
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound L_adv)
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound (L_src + L_adv))
    hdt hnT Q₀
  simpa only [max_eq_left (norm_nonneg (L_src + L_adv))] using h

section FinTwoGridWitness

open scoped Matrix.Norms.Elementwise

/-- Concrete 2-point periodic grid upwind advection operator on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`:
`(gridAdvectionCLM Q) i = Q (i + 1) - Q i`. -/
@[expose] noncomputable def gridAdvectionCLM :=
  LinearMap.mkContinuous
    ({ toFun := fun (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) i ↦ Q (i + 1) - Q i
       map_add' := fun Q₁ Q₂ ↦ by ext i r c; simp; ring
       map_smul' := fun a Q ↦ by ext i r c; simp; ring } :
      (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ))
    2 fun Q ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg Q))]
      intro i
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_le_pi_norm Q (i + 1), norm_le_pi_norm Q i]

/-- Concrete 2-point spatially varying Lyapunov source operator on
`Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` with velocity gradient `A 0 = 0`, `A 1 = 1`:
`(gridLyapunovSourceCLM Q) 0 = 0` and `(gridLyapunovSourceCLM Q) 1 = 2 • Q 1`. -/
@[expose] noncomputable def gridLyapunovSourceCLM :=
  LinearMap.mkContinuous
    ({ toFun := fun (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) i ↦
         if i = 0 then 0 else lyapunovSourceRHS 1 0 (Q i)
       map_add' := fun Q₁ Q₂ ↦ by
         ext i r c
         fin_cases i <;> simp [lyapunovSourceRHS_def]
         ring
       map_smul' := fun a Q ↦ by
         ext i r c
         fin_cases i <;> simp [lyapunovSourceRHS_def]
         ring } :
      (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ))
    2 fun Q ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg Q))]
      intro i
      fin_cases i
      · simp [norm_nonneg]
      · have h1 (M : Matrix (Fin 2) (Fin 2) ℝ) :
            lyapunovSourceRHS 1 0 M = (2 : ℝ) • M := by
          rw [lyapunovSourceRHS_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, add_zero,
            two_smul]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide), h1, norm_smul,
          Real.norm_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm Q _) zero_le_two

/-- Evaluation formula for `Papers.arxiv_2606_19681.gridAdvectionCLM`. -/
@[simp, grind =]
theorem gridAdvectionCLM_apply (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    gridAdvectionCLM Q i = Q (i + 1) - Q i := rfl

/-- Evaluation of `Papers.arxiv_2606_19681.gridLyapunovSourceCLM` at grid node `0`. -/
@[simp, grind =]
theorem gridLyapunovSourceCLM_zero (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    gridLyapunovSourceCLM Q 0 = 0 := rfl

/-- Evaluation of `Papers.arxiv_2606_19681.gridLyapunovSourceCLM` at grid node `1`. -/
@[simp, grind =]
theorem gridLyapunovSourceCLM_one (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    gridLyapunovSourceCLM Q 1 = (2 : ℝ) • Q 1 := by
  change lyapunovSourceRHS (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (Q 1) = (2 : ℝ) • Q 1
  rw [lyapunovSourceRHS_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, add_zero,
    two_smul]

/-- **Concrete `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` Strang splitting witness**: on the 2-point
covariance tensor grid with `gridLyapunovSourceCLM` and `gridAdvectionCLM`, both nested
commutators `[L_src, [L_src, L_adv]]` and `[L_adv, [L_src, L_adv]]` are strictly nonzero, and the
Strang splitting error bound `strangSplittingGlobalError_le` applies at the positive-definite
initial tensor field `Q₀ = fun _ ↦ 1`. -/
theorem strangSplittingGlobalError_finTwoGrid_witness {dt T : ℝ} (hdt : 0 ≤ dt) {n : ℕ}
    (hnT : (n : ℝ) * dt ≤ T) :
    TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM
        (TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM gridAdvectionCLM) ≠ 0 ∧
      TauCeti.Semigroups.clmCommutator gridAdvectionCLM
        (TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM gridAdvectionCLM) ≠ 0 ∧
      ‖(((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
            gridLyapunovSourceCLM).strangStep
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded gridAdvectionCLM) dt) ^ n)
          (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
          (gridLyapunovSourceCLM + gridAdvectionCLM)).realOperator ((n : ℝ) * dt)
          (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ ≤
        (‖TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM
            (TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM gridAdvectionCLM)‖ / 24 +
          ‖TauCeti.Semigroups.clmCommutator gridAdvectionCLM
            (TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM gridAdvectionCLM)‖ / 12) *
          ((n : ℝ) * dt) * dt ^ 2 *
          Real.exp (2 * max (max ‖gridLyapunovSourceCLM‖ ‖gridAdvectionCLM‖)
            ‖gridLyapunovSourceCLM + gridAdvectionCLM‖ * T) *
          ‖(fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ := by
  let Q₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hQ₀_00 : Q₀ 0 0 0 = 1 := by simp [Q₀]
  have hQ₀_10 : Q₀ 1 0 0 = 1 := by simp [Q₀]
  have hc0 : TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM gridAdvectionCLM Q₀ 0 =
      -((2 : ℝ) • Q₀ 1) := by
    rw [TauCeti.Semigroups.clmCommutator_apply, Pi.sub_apply, gridLyapunovSourceCLM_zero,
      gridAdvectionCLM_apply]
    simp
  have hc1 : TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM gridAdvectionCLM Q₀ 1 =
      (2 : ℝ) • Q₀ 0 := by
    rw [TauCeti.Semigroups.clmCommutator_apply, Pi.sub_apply, gridLyapunovSourceCLM_one,
      gridAdvectionCLM_apply, gridAdvectionCLM_apply]
    simp only [Fin.reduceAdd, gridLyapunovSourceCLM_zero, gridLyapunovSourceCLM_one]
    ext r c
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, zero_sub]
    ring
  refine ⟨?_, ?_,
    strangSplittingGlobalError_le gridLyapunovSourceCLM gridAdvectionCLM hdt hnT Q₀⟩
  · intro h0
    have heval := congrFun (congrFun (congrFun (DFunLike.congr_fun h0 Q₀) 0) 0) 0
    rw [zero_apply, Pi.zero_apply, Matrix.zero_apply,
      TauCeti.Semigroups.clmCommutator_apply, Pi.sub_apply, Matrix.sub_apply,
      gridLyapunovSourceCLM_zero, Matrix.zero_apply, zero_sub] at heval
    have hc_src : TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM gridAdvectionCLM
        (gridLyapunovSourceCLM Q₀) 0 0 0 = -((4 : ℝ) * Q₀ 1 0 0) := by
      rw [TauCeti.Semigroups.clmCommutator_apply, Pi.sub_apply, gridLyapunovSourceCLM_zero,
        gridAdvectionCLM_apply, zero_add, gridLyapunovSourceCLM_one, gridLyapunovSourceCLM_zero]
      simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, sub_zero,
        Matrix.smul_apply, smul_eq_mul, Q₀]
      norm_num
    rw [hc_src, hQ₀_10] at heval
    norm_num at heval
  · intro h0
    have heval := congrFun (congrFun (congrFun (DFunLike.congr_fun h0 Q₀) 0) 0) 0
    rw [zero_apply, Pi.zero_apply, Matrix.zero_apply,
      TauCeti.Semigroups.clmCommutator_apply, Pi.sub_apply, Matrix.sub_apply,
      gridAdvectionCLM_apply, Matrix.sub_apply, zero_add, hc1, hc0] at heval
    have hca : TauCeti.Semigroups.clmCommutator gridLyapunovSourceCLM gridAdvectionCLM
        (gridAdvectionCLM Q₀) 0 0 0 = -((2 : ℝ) * (Q₀ 0 0 0 - Q₀ 1 0 0)) := by
      rw [TauCeti.Semigroups.clmCommutator_apply, Pi.sub_apply, gridLyapunovSourceCLM_zero,
        gridAdvectionCLM_apply, zero_add, gridLyapunovSourceCLM_one, gridLyapunovSourceCLM_zero,
        gridAdvectionCLM_apply]
      simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hca] at heval
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, hQ₀_00, hQ₀_10] at heval
    norm_num at heval

end FinTwoGridWitness

end StrangSplitting

/-! ### 2. Algorithm 1 and Minimum-Eigenvalue PSD Monitoring -/

section AlgorithmOne

variable {d : ℕ}

/-- Pre-symmetrized one-step Algorithm 1 Strang splitting operator on a `d`-dimensional Cartesian
grid `(Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ`: half-step local Heun source update over
`[t₀, t₀ + dt / 2]`, `d`-dimensional semi-Lagrangian transport `semiLagTransportStep` from `t₀` to
`t₁` (`dt = t₁ - t₀`), and half-step local Heun source update over `[t₀ + dt / 2, t₁]`. -/
@[expose] noncomputable def momentVFTLEStepUnsymm
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let dt := t₁ - t₀
  let Q₁ := fun k ↦ heunSourceStep (A k) (D k) t₀ (dt / 2) (Q k)
  let Q₂ := semiLagTransportStep I u a b t₀ t₁ dx Q₁ i
  heunSourceStep (A i) (D i) (t₀ + dt / 2) (dt / 2) Q₂

/-- Algorithm 1 one-step Strang splitting update on a `d`-dimensional Cartesian spatial grid
(`momentVFTLEStepUnsymm` followed by matrix symmetrization `Papers.arxiv_2606_19681.symPart`). -/
@[expose] noncomputable def momentVFTLEStep
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  symPart (momentVFTLEStepUnsymm I u A D a b t₀ t₁ dx Q i)

/-- Unfolded definition of `Papers.arxiv_2606_19681.momentVFTLEStep`. -/
theorem momentVFTLEStep_def
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) :
    momentVFTLEStep I u A D a b t₀ t₁ dx Q i =
      symPart (momentVFTLEStepUnsymm I u A D a b t₀ t₁ dx Q i) := rfl

/-- Evaluation formula for `Papers.arxiv_2606_19681.momentVFTLEStep`. -/
@[simp, grind =]
theorem momentVFTLEStep_apply
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) :
    momentVFTLEStep I u A D a b t₀ t₁ dx Q i =
      symPart (heunSourceStep (A i) (D i) (t₀ + (t₁ - t₀) / 2) ((t₁ - t₀) / 2)
        (semiLagTransportStep I u a b t₀ t₁ dx
          (fun k ↦ heunSourceStep (A k) (D k) t₀ ((t₁ - t₀) / 2) (Q k)) i)) := rfl

/-- Symmetry preservation of `Papers.arxiv_2606_19681.momentVFTLEStepUnsymm` when inputs and
diffusion tensors are symmetric. -/
theorem isSymm_momentVFTLEStepUnsymm
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    {Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).IsSymm)
    (hD : ∀ (k : Fin d → ℤ) (τ : ℝ), (D k τ).IsSymm) (i : Fin d → ℤ) :
    (momentVFTLEStepUnsymm I u A D a b t₀ t₁ dx Q i).IsSymm := by
  have hQ₁ : ∀ k : Fin d → ℤ,
      (heunSourceStep (A k) (D k) t₀ ((t₁ - t₀) / 2) (Q k)).IsSymm := fun k ↦
    isSymm_heunSourceStep (A k) (D k) t₀ ((t₁ - t₀) / 2) (hQ k) (hD k t₀)
      (hD k (t₀ + (t₁ - t₀) / 2))
  have hQ₂ : (semiLagTransportStep I u a b t₀ t₁ dx
      (fun k ↦ heunSourceStep (A k) (D k) t₀ ((t₁ - t₀) / 2) (Q k)) i).IsSymm :=
    isSymm_semiLagTransportStep I u a b t₀ t₁ dx hQ₁ i
  exact isSymm_heunSourceStep (A i) (D i) (t₀ + (t₁ - t₀) / 2) ((t₁ - t₀) / 2) hQ₂
    (hD i (t₀ + (t₁ - t₀) / 2)) (hD i (t₀ + (t₁ - t₀) / 2 + (t₁ - t₀) / 2))

/-- Unconditional symmetry preservation of `Papers.arxiv_2606_19681.momentVFTLEStep`. -/
theorem isSymm_momentVFTLEStep
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) :
    (momentVFTLEStep I u A D a b t₀ t₁ dx Q i).IsSymm :=
  isSymm_symPart _

/-- When input tensors and diffusion tensors are symmetric, `momentVFTLEStep` equals
`momentVFTLEStepUnsymm` (symmetrization is a no-op). -/
theorem momentVFTLEStep_eq_unsymm_of_isSymm
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    {Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).IsSymm)
    (hD : ∀ (k : Fin d → ℤ) (τ : ℝ), (D k τ).IsSymm) (i : Fin d → ℤ) :
    momentVFTLEStep I u A D a b t₀ t₁ dx Q i =
      momentVFTLEStepUnsymm I u A D a b t₀ t₁ dx Q i :=
  symPart_eq_self_of_isSymm (isSymm_momentVFTLEStepUnsymm I u A D a b t₀ t₁ dx hQ hD i)

/-- Full multi-step Algorithm 1 time-marching loop (Lines 1–7 of Algorithm 1): initializes
`Q⁰ = 0` on the `d`-dimensional Cartesian grid `(Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ` and
applies `N_t` Strang splitting steps `momentVFTLEStep` with step size `dt = T / N_t`. -/
noncomputable def algorithm1CovField
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) :
    ℕ → (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ
  | 0 => fun _ ↦ 0
  | n + 1 =>
      let dt := T / (N_t : ℝ)
      momentVFTLEStep I u A D 0 T ((n : ℝ) * dt) (((n : ℝ) + 1) * dt) dx
        (algorithm1CovField I u A D T N_t dx n)

/-- Unfolded definition of `Papers.arxiv_2606_19681.algorithm1CovField`. -/
theorem algorithm1CovField_def
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) (n : ℕ) :
    algorithm1CovField I u A D T N_t dx n =
      match n with
      | 0 => fun _ ↦ 0
      | k + 1 =>
          let dt := T / (N_t : ℝ)
          momentVFTLEStep I u A D 0 T ((k : ℝ) * dt) (((k : ℝ) + 1) * dt) dx
            (algorithm1CovField I u A D T N_t dx k) := by
  cases n <;> rfl

/-- Base case `n = 0` of `Papers.arxiv_2606_19681.algorithm1CovField`. -/
@[simp, grind =]
theorem algorithm1CovField_zero
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) :
    algorithm1CovField I u A D T N_t dx 0 = fun _ ↦ 0 := by rfl

/-- Recursive step `n + 1` of `Papers.arxiv_2606_19681.algorithm1CovField`. -/
@[simp, grind =]
theorem algorithm1CovField_succ
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) (n : ℕ) :
    algorithm1CovField I u A D T N_t dx (n + 1) =
      let dt := T / (N_t : ℝ)
      momentVFTLEStep I u A D 0 T ((n : ℝ) * dt) (((n : ℝ) + 1) * dt) dx
        (algorithm1CovField I u A D T N_t dx n) := by rfl

/-- Every iterate of `algorithm1CovField` is unconditionally symmetric at every grid node. -/
theorem isSymm_algorithm1CovField
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) (n : ℕ) (i : Fin d → ℤ) :
    (algorithm1CovField I u A D T N_t dx n i).IsSymm := by
  cases n with
  | zero => exact Matrix.isSymm_zero
  | succ k => exact isSymm_momentVFTLEStep _ _ _ _ _ _ _ _ _ _ i

/-- Algorithm 1 flow-map pullback step (Lines 8–9 of Algorithm 1): interpolates the final Eulerian
covariance grid field `algorithm1CovField ... N_t` at the forward arrival point
`detFlow u 0 T 0 (cartesianGridNode dx i) T`. -/
noncomputable def algorithm1PullbackCov
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) (i : Fin d → ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  entrywiseCartesianGridInterp I (algorithm1CovField I u A D T N_t dx N_t)
    (detFlow u 0 T 0 (cartesianGridNode dx i) T)

/-- Unfolded definition of `Papers.arxiv_2606_19681.algorithm1PullbackCov`. -/
theorem algorithm1PullbackCov_def
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) (i : Fin d → ℤ) :
    algorithm1PullbackCov I u A D T N_t dx i =
      entrywiseCartesianGridInterp I (algorithm1CovField I u A D T N_t dx N_t)
        (detFlow u 0 T 0 (cartesianGridNode dx i) T) := by rfl

/-- Symmetry preservation of the Algorithm 1 pullback covariance `algorithm1PullbackCov`. -/
theorem isSymm_algorithm1PullbackCov
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) (i : Fin d → ℤ) :
    (algorithm1PullbackCov I u A D T N_t dx i).IsSymm :=
  isSymm_entrywiseCartesianGridInterp I (isSymm_algorithm1CovField I u A D T N_t dx N_t) _

/-- Algorithm 1 discrete moment-vFTLE output (Line 10 of Algorithm 1):
`μ_0^T(x_i) = |T|⁻¹ log √(λ_max(ε² C_T(x_i)))`. -/
noncomputable def algorithm1MomentVFTLE [NeZero d]
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ε T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) (i : Fin d → ℤ) : ℝ :=
  momentVFTLE ε (algorithm1PullbackCov I u A D T N_t dx i) T

/-- Unfolded definition of `Papers.arxiv_2606_19681.algorithm1MomentVFTLE`. -/
theorem algorithm1MomentVFTLE_def [NeZero d]
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A D : (Fin d → ℤ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ε T : ℝ) (N_t : ℕ) (dx : Fin d → ℝ) (i : Fin d → ℤ) :
    algorithm1MomentVFTLE I u A D ε T N_t dx i =
      momentVFTLE ε (algorithm1PullbackCov I u A D T N_t dx i) T := by rfl

/-- **Minimum-eigenvalue PSD characterization**: for `[NeZero d]`, `symPart Q` is positive
semidefinite if and only if its smallest sorted eigenvalue `eigenvalues₀ (card (Fin d) - 1)` is
nonnegative. -/
theorem posSemidef_symPart_iff_min_eigenvalues₀_nonneg [NeZero d]
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    (symPart Q).PosSemidef ↔
      0 ≤ (isHermitian_symPart Q).eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hS := isHermitian_symPart Q
  let kLast : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨fun hpsd ↦ hpsd.eigenvalues₀_nonneg kLast, fun hmin ↦ ?_⟩
  rw [hS.posSemidef_iff_eigenvalues_nonneg]
  intro i
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have heig : hS.eigenvalues i = hS.eigenvalues₀ (e.symm i) := by
    simpa only [e, Equiv.apply_symm_apply] using hS.eigenvalues_apply_equivOfCardEq (e.symm i)
  have hle : e.symm i ≤ kLast := Fin.le_def.mpr (Nat.le_pred_of_lt (e.symm i).isLt)
  rw [heig]
  exact hmin.trans (hS.eigenvalues₀_antitone hle)

/-- Grid-wide minimum-eigenvalue PSD monitor from Algorithm 1: on a nonempty finite grid `Fin M`
(`M > 0`, `d > 0`), all symmetrized covariance tensors are positive semidefinite if and only if
the grid minimum of their smallest sorted eigenvalues is nonnegative. -/
theorem forall_posSemidef_symPart_iff_inf'_min_eigenvalues₀_nonneg {M : ℕ} [NeZero M] [NeZero d]
    (Q : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    (∀ i : Fin M, (symPart (Q i)).PosSemidef) ↔
      0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦
        (isHermitian_symPart (Q i)).eigenvalues₀
          ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  simp_rw [posSemidef_symPart_iff_min_eigenvalues₀_nonneg, Finset.le_inf'_iff, Finset.mem_univ,
    forall_true_left]

/-- Cartesian-grid minimum-eigenvalue PSD monitor from Algorithm 1: over any nonempty finite set
`Ω_grid : Finset (Fin d → ℤ)` on the `d`-dimensional Cartesian grid (`d > 0`), all symmetrized
covariance tensors `symPart (Q i)` are positive semidefinite if and only if the grid minimum of
their smallest sorted eigenvalues is nonnegative. -/
theorem forall_posSemidef_symPart_cartesian_iff_inf'_min_eigenvalues₀_nonneg [NeZero d]
    {Ω_grid : Finset (Fin d → ℤ)} (hΩ : Ω_grid.Nonempty)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) :
    (∀ i ∈ Ω_grid, (symPart (Q i)).PosSemidef) ↔
      0 ≤ Ω_grid.inf' hΩ (fun i : Fin d → ℤ ↦
        (isHermitian_symPart (Q i)).eigenvalues₀
          ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  simp_rw [posSemidef_symPart_iff_min_eigenvalues₀_nonneg, Finset.le_inf'_iff]

end AlgorithmOne

section ComputationalComplexity

/-- Number of independent scalar components `d * (d + 1) / 2` of a symmetric `d × d` tensor. -/
@[expose] def symMatrixDim (d : ℕ) : ℕ := d * (d + 1) / 2

/-- Unfolded definition of `Papers.arxiv_2606_19681.symMatrixDim`. -/
theorem symMatrixDim_def (d : ℕ) : symMatrixDim d = d * (d + 1) / 2 := rfl

/-- Dimension of the real symmetric matrix subspace
`selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)` equals
`Papers.arxiv_2606_19681.symMatrixDim d`. -/
theorem finrank_selfAdjoint_matrix (d : ℕ) :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) = symMatrixDim d :=
  TauCeti.finrank_symmetricMatrix d

/-- Dimension of the isometric symmetric-vectorization space
`EuclideanSpace ℝ (TauCeti.upperTriangle d)` equals `Papers.arxiv_2606_19681.symMatrixDim d`. -/
theorem finrank_svec_euclideanSpace (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (TauCeti.upperTriangle d)) = symMatrixDim d := by
  rw [← (Matrix.svecEquiv (n := d)).toLinearEquiv.finrank_eq, finrank_selfAdjoint_matrix]

/-- In two spatial dimensions, a symmetric covariance tensor has `3` independent components. -/
@[simp]
theorem symMatrixDim_two : symMatrixDim 2 = 3 := rfl

/-- In three spatial dimensions, a symmetric covariance tensor has `6` independent components. -/
@[simp]
theorem symMatrixDim_three : symMatrixDim 3 = 6 := rfl

/-- Operation-count model `K * M ^ 2` for full PDF-based vFTLE over `K` time steps and `M`
spatial grid points. -/
@[expose] def pdfVFTLEWork (K M : ℕ) : ℕ := K * M ^ 2

/-- Unfolded definition of `Papers.arxiv_2606_19681.pdfVFTLEWork`. -/
theorem pdfVFTLEWork_def : pdfVFTLEWork = fun K M ↦ K * M ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_2606_19681.pdfVFTLEWork`. -/
@[simp, grind =]
theorem pdfVFTLEWork_apply (K M : ℕ) : pdfVFTLEWork K M = K * M ^ 2 := rfl

/-- Operation-count model `K * M * symMatrixDim d` for the moment-based Eulerian vFTLE method
over `K` time steps, `M` grid points, and spatial dimension `d`. -/
@[expose] def momentVFTLEWork (K M d : ℕ) : ℕ := K * M * symMatrixDim d

/-- Unfolded definition of `Papers.arxiv_2606_19681.momentVFTLEWork`. -/
theorem momentVFTLEWork_def : momentVFTLEWork = fun K M d ↦ K * M * symMatrixDim d := rfl

/-- Evaluation formula for `Papers.arxiv_2606_19681.momentVFTLEWork`. -/
@[simp, grind =]
theorem momentVFTLEWork_apply (K M d : ℕ) :
    momentVFTLEWork K M d = K * M * symMatrixDim d := rfl

/-- Non-strict work dominance: whenever `symMatrixDim d ≤ M`,
`momentVFTLEWork K M d ≤ pdfVFTLEWork K M`. -/
theorem momentVFTLEWork_le_pdfVFTLEWork (K M d : ℕ) (hM : symMatrixDim d ≤ M) :
    momentVFTLEWork K M d ≤ pdfVFTLEWork K M := by
  rw [momentVFTLEWork_apply, pdfVFTLEWork_apply, sq, ← mul_assoc]
  exact Nat.mul_le_mul_left (K * M) hM

/-- Strict work dominance: for `0 < K` and `symMatrixDim d < M`, the moment-based method has
strictly smaller work count than the full PDF-based method. -/
theorem momentVFTLEWork_lt_pdfVFTLEWork {K M d : ℕ} (hK : 0 < K) (hM : symMatrixDim d < M) :
    momentVFTLEWork K M d < pdfVFTLEWork K M := by
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM
  rw [momentVFTLEWork_apply, pdfVFTLEWork_apply, sq, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hM (Nat.mul_pos hK hM_pos)

/-- Exact normalized work ratio identity for `0 < K` and `0 < M`:
`(momentVFTLEWork K M d : ℝ) / (pdfVFTLEWork K M : ℝ) = (symMatrixDim d : ℝ) / (M : ℝ)`. -/
theorem momentVFTLEWork_div_pdfVFTLEWork {K M : ℕ} (hK : 0 < K) (hM : 0 < M) (d : ℕ) :
    (momentVFTLEWork K M d : ℝ) / (pdfVFTLEWork K M : ℝ) = (symMatrixDim d : ℝ) / (M : ℝ) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [momentVFTLEWork_apply, pdfVFTLEWork_apply, Nat.cast_mul, Nat.cast_pow]
  field_simp

/-- Asymptotic complexity speedup: for any fixed positive time-step count `K > 0` and spatial
dimension `d`, the ratio `momentVFTLEWork K M d / pdfVFTLEWork K M` converges to `0` as the
spatial grid size `M → ∞`. -/
theorem tendsto_momentVFTLEWork_div_pdfVFTLEWork {K : ℕ} (hK : 0 < K) (d : ℕ) :
    Tendsto (fun M : ℕ ↦ (momentVFTLEWork K M d : ℝ) / (pdfVFTLEWork K M : ℝ))
      atTop (nhds 0) := by
  have ht : Tendsto (fun M : ℕ ↦ (symMatrixDim d : ℝ) / (M : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact (momentVFTLEWork_div_pdfVFTLEWork hK hM d).symm

end ComputationalComplexity

end Papers.arxiv_2606_19681
