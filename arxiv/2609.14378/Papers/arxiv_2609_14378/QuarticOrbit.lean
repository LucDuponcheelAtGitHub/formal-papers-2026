module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "From Transition-State
   Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics",
   arXiv:2609.14378 (v2), https://arxiv.org/abs/2609.14378. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_14378.Defs
public import Papers.arxiv_2609_14378.QuarticModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linearized Orbit, Generator Matrix, Duhamel Estimate, and Energy-Cutoff Independence

Formalizes the orbit-level estimates and generator linear algebra from Section 4.1
(`\label{sec:benchmarks}`, Eqs. 394-396, 405-409) of Stephen Wiggins, *From Transition-State
Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics*
(`arXiv:2609.14378v2`), together with energy-cutoff independence of the hyperbolic flow, its
Fréchet derivative, and Lagrangian betweenness, under standard Lean axioms.

## Source correspondence

- `LB_HCN_arxiv_v2.tex` (v1), Sec. 4.1:
  - Eqs. (394)-(396): `quarticLinX`, `norm_quarticHypFlow_le`,
    `abs_quarticHypFlow_zero_sub_quarticLinX_le`, `quarticHypFlow_orbit_estimate`.
  - Eqs. (405)-(409): `quarticLinGen`, `quarticPerturbA`, `quarticEigenBasisMatrix`.
  - Energy-cutoff independence on `{z₀ | H_hyp(z₀) < E + 1/2}`: `quarticHypFlow_eq_of_lt`,
    `fderiv_quarticHypFlow_eq_of_lt`, `autoLagrangianBetweenness_quarticHyp_eq_of_lt`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_14378

/-! ### Linearized Orbit, Generator Matrix, Eigenbasis, and Exponential -/

/-- Leading-order linearized hyperbolic coordinate `x_L(t) = x₀ cosh t + p₀ sinh t` (Eq. 394). -/
noncomputable def quarticLinX (x₀ p₀ t : ℝ) : ℝ := x₀ * Real.cosh t + p₀ * Real.sinh t

theorem quarticLinX_def (x₀ p₀ t : ℝ) :
    quarticLinX x₀ p₀ t = x₀ * Real.cosh t + p₀ * Real.sinh t := by rw [quarticLinX]

@[simp] theorem quarticLinX_zero (x₀ p₀ : ℝ) : quarticLinX x₀ p₀ 0 = x₀ := by
  simp [quarticLinX_def]

@[simp] theorem quarticLinX_neg (x₀ p₀ t : ℝ) :
    quarticLinX x₀ p₀ (-t) = quarticLinX x₀ (-p₀) t := by
  simp [quarticLinX_def, Real.cosh_neg, Real.sinh_neg, neg_mul]

/-- Leading-order linearized hyperbolic momentum `p_L(t) = x₀ sinh t + p₀ cosh t`. -/
noncomputable def quarticLinP (x₀ p₀ t : ℝ) : ℝ := x₀ * Real.sinh t + p₀ * Real.cosh t

theorem quarticLinP_def (x₀ p₀ t : ℝ) :
    quarticLinP x₀ p₀ t = x₀ * Real.sinh t + p₀ * Real.cosh t := by rw [quarticLinP]

@[simp] theorem quarticLinP_zero (x₀ p₀ : ℝ) : quarticLinP x₀ p₀ 0 = p₀ := by
  simp [quarticLinP_def]

theorem abs_quarticLinX_le {τ : ℝ} (hτ : 0 ≤ τ) (z₀ : HypPhase) {u : ℝ}
    (hu : u ∈ Set.Icc 0 τ) : |quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u| ≤ 2 * Real.exp τ * ‖z₀‖ := by
  have h1 := Real.exp_le_exp.mpr hu.2
  have h2 := Real.exp_le_exp.mpr (by linarith [hu.1, hτ] : -u ≤ τ)
  have hcosh : Real.cosh u ≤ Real.exp τ := by rw [Real.cosh_eq]; linarith
  have hsinh : |Real.sinh u| ≤ Real.exp τ := by
    rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2), abs_le]
    constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]
  calc |quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u|
      ≤ |z₀.ofLp 0| * Real.cosh u + |z₀.ofLp 1| * |Real.sinh u| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos u)])
    _ ≤ ‖z₀‖ * Real.exp τ + ‖z₀‖ * Real.exp τ := add_le_add
        (mul_le_mul (PiLp.norm_apply_le z₀ 0) hcosh (Real.cosh_pos u).le (norm_nonneg _))
        (mul_le_mul (PiLp.norm_apply_le z₀ 1) hsinh (abs_nonneg _) (norm_nonneg _))
    _ = 2 * Real.exp τ * ‖z₀‖ := by ring

/-- Linearized hyperbolic generator `A₀ = [[0, 1], [1, 0]]` (Eq. 405). -/
def quarticLinGen : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem quarticLinGen_def : quarticLinGen = !![0, 1; 1, 0] := by rw [quarticLinGen]

/-- Linearized perturbation matrix `ΔA(u) = [[0, 0], [-3 x_L(u)², 0]]` (Eq. 409). -/
noncomputable def quarticPerturbA (x₀ p₀ u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; -3 * quarticLinX x₀ p₀ u ^ 2, 0]

theorem quarticPerturbA_def (x₀ p₀ u : ℝ) :
    quarticPerturbA x₀ p₀ u = !![0, 0; -3 * quarticLinX x₀ p₀ u ^ 2, 0] := by
  rw [quarticPerturbA]

/-- Orthogonal eigenbasis `P = (1 / √2) [[1, 1], [1, -1]]` diagonalizing `quarticLinGen`. -/
noncomputable def quarticEigenBasisMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1; 1, -1]

theorem quarticEigenBasisMatrix_def :
    quarticEigenBasisMatrix = (1 / Real.sqrt 2) • !![1, 1; 1, -1] := by
  rw [quarticEigenBasisMatrix]

private lemma inv_sqrt_two_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

@[simp] theorem quarticEigenBasisMatrix_transpose :
    quarticEigenBasisMatrixᵀ = quarticEigenBasisMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quarticEigenBasisMatrix_def]

@[simp] theorem quarticEigenBasisMatrix_mul_self :
    quarticEigenBasisMatrix * quarticEigenBasisMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quarticEigenBasisMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [inv_sqrt_two_mul]

theorem quarticEigenBasisMatrix_mem_orthogonalGroup :
    quarticEigenBasisMatrix ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, quarticEigenBasisMatrix_transpose,
    quarticEigenBasisMatrix_mul_self]

theorem quarticEigenBasisMatrix_conj_linGen :
    quarticEigenBasisMatrix * quarticLinGen * quarticEigenBasisMatrix =
      Matrix.diagonal ![1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quarticEigenBasisMatrix_def, quarticLinGen_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [inv_sqrt_two_mul]

theorem conj_exp_quarticLinGen (t : ℝ) :
    quarticEigenBasisMatrix * NormedSpace.exp (t • quarticLinGen) * quarticEigenBasisMatrix =
      Matrix.diagonal ![Real.exp t, Real.exp (-t)] := by
  have hU : IsUnit quarticEigenBasisMatrix :=
    ⟨⟨quarticEigenBasisMatrix, quarticEigenBasisMatrix,
      quarticEigenBasisMatrix_mul_self, quarticEigenBasisMatrix_mul_self⟩, rfl⟩
  have hinv : quarticEigenBasisMatrix⁻¹ = quarticEigenBasisMatrix :=
    Matrix.inv_eq_right_inv quarticEigenBasisMatrix_mul_self
  have hconj : quarticEigenBasisMatrix * (t • quarticLinGen) * quarticEigenBasisMatrix⁻¹ =
      Matrix.diagonal ![t, -t] := by
    rw [hinv, mul_smul_comm, smul_mul_assoc, quarticEigenBasisMatrix_conj_linGen]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [show quarticEigenBasisMatrix * NormedSpace.exp (t • quarticLinGen) *
        quarticEigenBasisMatrix = quarticEigenBasisMatrix *
          NormedSpace.exp (t • quarticLinGen) * quarticEigenBasisMatrix⁻¹ by rw [hinv],
    ← Matrix.exp_conj _ _ hU, hconj, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]

theorem exp_quarticLinGen (t : ℝ) :
    NormedSpace.exp (t • quarticLinGen) =
      !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t] := by
  have h := congrArg (fun M ↦ quarticEigenBasisMatrix * M * quarticEigenBasisMatrix)
    (conj_exp_quarticLinGen t)
  have hlhs : quarticEigenBasisMatrix * (quarticEigenBasisMatrix *
      NormedSpace.exp (t • quarticLinGen) * quarticEigenBasisMatrix) *
      quarticEigenBasisMatrix = NormedSpace.exp (t • quarticLinGen) := by
    simp only [mul_assoc, quarticEigenBasisMatrix_mul_self, mul_one]
    rw [← mul_assoc, quarticEigenBasisMatrix_mul_self, one_mul]
  rw [hlhs] at h; rw [h]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quarticEigenBasisMatrix_def, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Real.cosh_eq, Real.sinh_eq] <;>
    · ring_nf; rw [show (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 by
        rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]]; ring

private noncomputable def quarticEigenBasisLIE : HypPhase ≃ₗᵢ[ℝ] HypPhase :=
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) quarticEigenBasisMatrix
  have hTT (v : HypPhase) : T (T v) = v := by
    change (T * T) v = v
    rw [← map_mul, quarticEigenBasisMatrix_mul_self, map_one]; rfl
  { toLinearEquiv :=
      { toLinearMap := T.toLinearMap, invFun := T, left_inv := hTT, right_inv := hTT }
    norm_map' := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sq_hypPhase_eq, norm_sq_hypPhase_eq]
      change (T v).ofLp 0 ^ 2 + (T v).ofLp 1 ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2
      rw [Matrix.ofLp_toEuclideanCLM, quarticEigenBasisMatrix_def]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linear_combination ((v.ofLp 0 + v.ofLp 1) ^ 2 + (v.ofLp 0 - v.ofLp 1) ^ 2) * h2 }

theorem norm_conj_quarticEigenBasis (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖quarticEigenBasisMatrix * M * quarticEigenBasisMatrix‖ = ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM,
    ← sigmaMax_def, ← sigmaMax_def, map_mul, map_mul]
  have hU : (quarticEigenBasisLIE : HypPhase →L[ℝ] HypPhase) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) quarticEigenBasisMatrix :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hUs : (quarticEigenBasisLIE.symm : HypPhase →L[ℝ] HypPhase) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) quarticEigenBasisMatrix :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have h := sigmaMax_conj_isometry quarticEigenBasisLIE quarticEigenBasisLIE
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M)
  rwa [show ∀ A B C : HypPhase →L[ℝ] HypPhase, A.comp (B.comp C) = A * B * C from
    fun _ _ _ ↦ rfl, hU, hUs] at h

theorem norm_exp_quarticLinGen_le (t : ℝ) :
    ‖NormedSpace.exp (t • quarticLinGen)‖ ≤ Real.exp |t| := by
  rw [← norm_conj_quarticEigenBasis, conj_exp_quarticLinGen, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos |t|).le).mpr fun i ↦ ?_
  fin_cases i <;> simp [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]

theorem norm_quarticLinGen : ‖quarticLinGen‖ = 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg v))).mp ?_
    rw [one_mul, norm_sq_hypPhase_eq, norm_sq_hypPhase_eq, Matrix.ofLp_toEuclideanCLM,
      quarticLinGen_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]
  · let e₀ : HypPhase := EuclideanSpace.single 0 1
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) quarticLinGen e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_sq_hypPhase_eq, Matrix.ofLp_toEuclideanCLM, quarticLinGen_def]
      simp [e₀, Matrix.mulVec, dotProduct]
    rw [← h1]
    simpa [e₀, PiLp.norm_single, Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) quarticLinGen).le_opNorm e₀

theorem entry_abs_le_norm (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : |M i j| ≤ ‖M‖ := by
  let e : HypPhase := EuclideanSpace.single j 1
  have hij : (Matrix.toEuclideanCLM (𝕜 := ℝ) M e).ofLp i = M i j := by
    rw [Matrix.ofLp_toEuclideanCLM]; simp [e, Matrix.mulVec, dotProduct]
  calc |M i j| = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M e).ofLp i‖ := by rw [hij, Real.norm_eq_abs]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M e‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖e‖ := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm e
    _ = ‖M‖ := by simp [e, PiLp.norm_single, Matrix.l2_opNorm_toEuclideanCLM]

theorem norm_lowerLeft_matrix (c : ℝ) :
    ‖(!![0, 0; c, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ = |c| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v ↦ ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg c) (norm_nonneg v))).mp ?_
    rw [mul_pow, sq_abs, norm_sq_hypPhase_eq, norm_sq_hypPhase_eq, Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    nlinarith [sq_nonneg c, sq_nonneg (v.ofLp 1)]
  · simpa [Matrix.l2_opNorm_toEuclideanCLM] using
      entry_abs_le_norm (!![0, 0; c, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 0

theorem norm_lowerLeft_le_mul {a C : ℝ} (ha : |a| ≤ C) :
    ‖(!![0, 0; -3 * a ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 3 * C ^ 2 := by
  rw [norm_lowerLeft_matrix, abs_mul, abs_neg, abs_of_pos (by norm_num),
    abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2) (by norm_num)

theorem continuous_lowerLeft {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun u ↦ (!![0, 0; f u, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [show (fun u ↦ (!![0, 0; f u, 0] : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun u ↦ f u • Matrix.single (1 : Fin 2) 0 (1 : ℝ) from by
    ext u i j; fin_cases i <;> fin_cases j <;> simp]
  exact hf.smul continuous_const

theorem hasDerivAt_exp_quarticLinGen (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp (s • quarticLinGen))
      (quarticLinGen * NormedSpace.exp (t • quarticLinGen)) t :=
  hasDerivAt_exp_smul_const' quarticLinGen t

theorem hasDerivAt_exp_neg_quarticLinGen (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • quarticLinGen))
      (-(NormedSpace.exp ((-t) • quarticLinGen) * quarticLinGen)) t := by
  have h : HasDerivAt (fun s ↦ NormedSpace.exp (s • quarticLinGen))
      (NormedSpace.exp ((-t) • quarticLinGen) * quarticLinGen) (-t) :=
    hasDerivAt_exp_smul_const quarticLinGen (-t)
  exact (h.scomp t (hasDerivAt_neg t)).congr_deriv (by simp)

theorem exp_quarticLinGen_add (t s : ℝ) :
    NormedSpace.exp ((t + s) • quarticLinGen) =
      NormedSpace.exp (t • quarticLinGen) * NormedSpace.exp (s • quarticLinGen) := by
  simp_rw [exp_quarticLinGen]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring

theorem continuous_exp_quarticLinGen :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • quarticLinGen)) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_exp_quarticLinGen t).continuousAt

theorem norm_exp_quarticLinGen_sub_le {t u τ : ℝ} (ht : t ∈ Set.Icc 0 τ)
    (hu : u ∈ Set.uIoc 0 t) :
    ‖NormedSpace.exp ((t - u) • quarticLinGen)‖ ≤ Real.exp τ := by
  rw [Set.uIoc_of_le ht.1] at hu
  exact (norm_exp_quarticLinGen_le (t - u)).trans (Real.exp_le_exp.mpr
    (abs_le.mpr ⟨by linarith [ht.1, hu.2, ht.2], by linarith [hu.1, ht.2]⟩))

/-! ### Orbit `O(r)` and `O(r³)` Duhamel Estimates (Eqs. 394-396) -/

theorem quarticHypHam_le_one_of_norm_le_one {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1) :
    quarticHypHam z₀ ≤ 1 := by
  have h : z₀.ofLp 0 ^ 2 + z₀.ofLp 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_hypPhase_eq]; nlinarith [norm_nonneg z₀]
  rw [quarticHypHam_def]; nlinarith [sq_nonneg (z₀.ofLp 0), sq_nonneg (z₀.ofLp 1)]

theorem norm_quarticHypFlow_le_two {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1) (t : ℝ) :
    ‖quarticHypFlow 1 t z₀‖ ≤ 2 := by
  have hcons := quarticHypFlow_conserves (quarticHypHam_le_one_of_norm_le_one hz) t
  have hsq := norm_sq_le_of_quarticHypHam_le (E := 1) (z := quarticHypFlow 1 t z₀)
    (hcons.le.trans (quarticHypHam_le_one_of_norm_le_one hz))
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)

private lemma norm_hypHamiltonianVF_le {z : HypPhase} (hz : ‖z‖ ≤ 2) :
    ‖hypHamiltonianVF z‖ ≤ 3 * ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg z))).mp ?_
  rw [mul_pow, norm_sq_hypPhase_eq, norm_sq_hypPhase_eq, hypHamiltonianVF_def,
    hypPairCLE_ofLp_zero, hypPairCLE_ofLp_one]
  have hx2 : z.ofLp 0 ^ 2 ≤ 4 := by
    have hsq : z.ofLp 0 ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [norm_sq_hypPhase_eq]; linarith [sq_nonneg (z.ofLp 1)]
    nlinarith [norm_nonneg z]
  have hfac : (1 - z.ofLp 0 ^ 2) ^ 2 ≤ 9 := by nlinarith [sq_nonneg (z.ofLp 0)]
  have hid : (z.ofLp 0 - z.ofLp 0 ^ 3) ^ 2 = z.ofLp 0 ^ 2 * (1 - z.ofLp 0 ^ 2) ^ 2 := by ring
  rw [hid]; nlinarith [sq_nonneg (z.ofLp 0), sq_nonneg (z.ofLp 1)]

/-- Uniform `O(r)` bound on `quarticHypFlow 1 t z₀` for `‖z₀‖ ≤ 1` and `t ∈ [-τ, τ]`. -/
theorem norm_quarticHypFlow_le {τ : ℝ} {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-τ) τ) :
    ‖quarticHypFlow 1 t z₀‖ ≤ Real.exp (3 * τ) * ‖z₀‖ := by
  have hpos : ∀ w : HypPhase, ‖w‖ ≤ 1 → ∀ s ∈ Set.Icc 0 τ,
      ‖quarticHypFlow 1 s w‖ ≤ Real.exp (3 * τ) * ‖w‖ := fun w hw s hs ↦ by
    have h0 : ‖quarticHypFlow 1 0 w‖ ≤ ‖w‖ := by simp [Flow.map_zero_apply]
    have hbd : ∀ u ∈ Set.Ico 0 τ,
        ‖hypHamiltonianVF (quarticHypFlow 1 u w)‖ ≤ 3 * ‖quarticHypFlow 1 u w‖ + 0 :=
      fun u _ ↦ by
        rw [add_zero]; exact norm_hypHamiltonianVF_le (norm_quarticHypFlow_le_two hw u)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (((quarticHypFlow 1).continuous continuous_id continuous_const).continuousOn)
      (fun u _ ↦ (hasDerivAt_quarticHypFlow (quarticHypHam_le_one_of_norm_le_one hw) u
        ).hasDerivWithinAt) h0 hbd s hs
    rw [gronwallBound_ε0] at hg
    exact (hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by simpa using hs.2) (by norm_num)))
        (norm_nonneg w))).trans_eq (mul_comm _ _)
  rcases le_total 0 t with ht0 | ht0
  · exact hpos z₀ hz t ⟨ht0, ht.2⟩
  · have hrev : ‖quarticTimeRev z₀‖ ≤ 1 := by simpa [quarticTimeRev.norm_map] using hz
    rw [show t = -(-t) from (neg_neg t).symm,
      quarticHypFlow_neg_eq_timeRev (quarticHypHam_le_one_of_norm_le_one hz) (-t),
      quarticTimeRev.norm_map]
    simpa [quarticTimeRev.norm_map] using
      hpos (quarticTimeRev z₀) hrev (-t) ⟨neg_nonneg.mpr ht0, neg_le.mpr ht.1⟩

/-- Uniform `O(r³)` Duhamel remainder estimate `|x(t) - x_L(t)| ≤ C * ‖z₀‖³` (Eq. 396). -/
theorem abs_quarticHypFlow_zero_sub_quarticLinX_le {τ : ℝ} (hτ : 0 ≤ τ) {z₀ : HypPhase}
    (hz : ‖z₀‖ ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (-τ) τ) :
    |(quarticHypFlow 1 t z₀).ofLp 0 - quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) t| ≤
      Real.exp (10 * τ) * ‖z₀‖ ^ 3 := by
  have hpos : ∀ w : HypPhase, ‖w‖ ≤ 1 → ∀ s ∈ Set.Icc 0 τ,
      ‖quarticHypFlow 1 s w - hypPairCLE (quarticLinX (w.ofLp 0) (w.ofLp 1) s,
        quarticLinP (w.ofLp 0) (w.ofLp 1) s)‖ ≤ Real.exp (10 * τ) * ‖w‖ ^ 3 := by
    intro w hw s hs
    let zL : ℝ → HypPhase := fun r ↦
      hypPairCLE (quarticLinX (w.ofLp 0) (w.ofLp 1) r, quarticLinP (w.ofLp 0) (w.ofLp 1) r)
    let e : ℝ → HypPhase := fun r ↦ quarticHypFlow 1 r w - zL r
    let e' : ℝ → HypPhase := fun r ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) quarticLinGen (e r) +
        hypPairCLE (0, -(quarticHypFlow 1 r w).ofLp 0 ^ 3)
    have hzL_deriv (r : ℝ) : HasDerivAt zL
        (Matrix.toEuclideanCLM (𝕜 := ℝ) quarticLinGen (zL r)) r := by
      have hx : HasDerivAt (fun u ↦ quarticLinX (w.ofLp 0) (w.ofLp 1) u)
          (quarticLinP (w.ofLp 0) (w.ofLp 1) r) r := by
        simpa [quarticLinX_def, quarticLinP_def, add_comm] using
          ((Real.hasDerivAt_cosh r).const_mul (w.ofLp 0)).fun_add
            ((Real.hasDerivAt_sinh r).const_mul (w.ofLp 1))
      have hp : HasDerivAt (fun u ↦ quarticLinP (w.ofLp 0) (w.ofLp 1) u)
          (quarticLinX (w.ofLp 0) (w.ofLp 1) r) r := by
        simpa [quarticLinX_def, quarticLinP_def] using
          ((Real.hasDerivAt_sinh r).const_mul (w.ofLp 0)).fun_add
            ((Real.hasDerivAt_cosh r).const_mul (w.ofLp 1))
      refine (hypPairCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
        (hx.prodMk hp)).congr_deriv ?_
      ext i; fin_cases i <;>
        simp [zL, quarticLinGen_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he_deriv (r : ℝ) : HasDerivAt e (e' r) r := by
      refine ((hasDerivAt_quarticHypFlow (quarticHypHam_le_one_of_norm_le_one hw) r).sub
        (hzL_deriv r)).congr_deriv ?_
      ext i; fin_cases i <;>
        simp [e', e, zL, hypHamiltonianVF_def, quarticLinGen_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, sub_eq_add_neg]; ring
    have he0 : ‖e 0‖ ≤ 0 := by
      have : e 0 = 0 := by ext i; fin_cases i <;> simp [e, zL, Flow.map_zero_apply]
      simp [this]
    have hbound : ∀ u ∈ Set.Ico 0 τ,
        ‖e' u‖ ≤ 1 * ‖e u‖ + Real.exp (9 * τ) * ‖w‖ ^ 3 := fun u hu ↦ by
      have hlin : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) quarticLinGen (e u)‖ ≤ 1 * ‖e u‖ := by
        rw [← norm_quarticLinGen, ← Matrix.l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) quarticLinGen).le_opNorm (e u)
      have hnorm : ‖hypPairCLE (0, -(quarticHypFlow 1 u w).ofLp 0 ^ 3)‖ =
          |(quarticHypFlow 1 u w).ofLp 0| ^ 3 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [norm_sq_hypPhase_eq, hypPairCLE_ofLp_zero, hypPairCLE_ofLp_one]; simp [← sq_abs]
      have hxle : |(quarticHypFlow 1 u w).ofLp 0| ≤ Real.exp (3 * τ) * ‖w‖ :=
        (PiLp.norm_apply_le (quarticHypFlow 1 u w) 0).trans
          (norm_quarticHypFlow_le hw ⟨by linarith [hu.1, hτ], hu.2.le⟩)
      have hcub : ‖hypPairCLE (0, -(quarticHypFlow 1 u w).ofLp 0 ^ 3)‖ ≤
          Real.exp (9 * τ) * ‖w‖ ^ 3 := by
        rw [hnorm]
        exact (pow_le_pow_left₀ (abs_nonneg _) hxle 3).trans_eq
          (by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)
      exact (norm_add_le _ _).trans (add_le_add hlin hcub)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      ((continuous_iff_continuousAt.2 fun r ↦ (he_deriv r).continuousAt).continuousOn)
      (fun u _ ↦ (he_deriv u).hasDerivWithinAt) he0 hbound s hs
    simp only [sub_zero, gronwallBound_of_K_ne_0 one_ne_zero, zero_mul, zero_add, div_one,
      one_mul] at hg
    have hexp : Real.exp s - 1 ≤ Real.exp τ := by linarith [Real.exp_le_exp.mpr hs.2]
    exact hg.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
      (by rw [mul_right_comm, ← Real.exp_add]; ring_nf))
  rcases le_total 0 t with ht0 | ht0
  · simpa using (PiLp.norm_apply_le _ 0).trans (hpos z₀ hz t ⟨ht0, ht.2⟩)
  · have hrev : ‖quarticTimeRev z₀‖ ≤ 1 := by simpa [quarticTimeRev.norm_map] using hz
    have hbound := (PiLp.norm_apply_le (quarticHypFlow 1 (-t) (quarticTimeRev z₀) -
      hypPairCLE (quarticLinX ((quarticTimeRev z₀).ofLp 0) ((quarticTimeRev z₀).ofLp 1) (-t),
        quarticLinP ((quarticTimeRev z₀).ofLp 0) ((quarticTimeRev z₀).ofLp 1) (-t))) 0).trans
      (hpos (quarticTimeRev z₀) hrev (-t) ⟨neg_nonneg.mpr ht0, neg_le.mpr ht.1⟩)
    simp only [PiLp.sub_apply, hypPairCLE_ofLp_zero, quarticTimeRev_ofLp_zero,
      quarticTimeRev_ofLp_one, quarticLinX_neg, neg_neg, quarticTimeRev.norm_map] at hbound
    have hflow := congrArg (fun q : HypPhase ↦ q.ofLp 0)
      (quarticHypFlow_neg_eq_timeRev (quarticHypHam_le_one_of_norm_le_one hz) (-t))
    rw [neg_neg, quarticTimeRev_ofLp_zero] at hflow
    simpa [hflow] using hbound

/-- Combined uniform orbit estimate on `[-τ, τ]` (Eq. 396). -/
theorem quarticHypFlow_orbit_estimate {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ z₀ : HypPhase, ‖z₀‖ ≤ r₀ → ∀ t ∈ Set.Icc (-τ) τ,
      ‖quarticHypFlow 1 t z₀‖ ≤ C * ‖z₀‖ ∧
        |(quarticHypFlow 1 t z₀).ofLp 0 - quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) t| ≤
          C * ‖z₀‖ ^ 3 :=
  ⟨Real.exp (10 * τ), Real.exp_pos _, 1, zero_lt_one, fun z₀ hz t ht ↦
    ⟨(norm_quarticHypFlow_le hz ht).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg z₀)),
      abs_quarticHypFlow_zero_sub_quarticLinX_le hτ.le hz ht⟩⟩

/-! ### Derivative of `hypHamiltonianVF` and Energy-Cutoff Independence -/

theorem fderiv_hypHamiltonianVF_eq (z : HypPhase) :
    fderiv ℝ hypHamiltonianVF z = Matrix.toEuclideanCLM (𝕜 := ℝ)
      (quarticLinGen + !![0, 0; -3 * z.ofLp 0 ^ 2, 0]) := by
  have h0 := (hypCoord 0).hasFDerivAt (x := z); have h1 := (hypCoord 1).hasFDerivAt (x := z)
  have hpow : HasFDerivAt (fun w ↦ hypCoord 0 w ^ 3) ((3 * z.ofLp 0 ^ 2) • hypCoord 0) z :=
    (h0.pow 3).congr_fderiv (by ext v; simp)
  have hpair : HasFDerivAt hypHamiltonianVF (hypPairCLE.toContinuousLinearMap.comp
      ((hypCoord 1).prod (hypCoord 0 - (3 * z.ofLp 0 ^ 2) • hypCoord 0))) z :=
    (hypPairCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (h1.prodMk (h0.sub hpow))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [hypHamiltonianVF_def])
  rw [hpair.fderiv]; ext v i; fin_cases i
  · simp [quarticLinGen_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [quarticLinGen_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem differentiable_hypHamiltonianVF : Differentiable ℝ hypHamiltonianVF := fun w ↦
  ((hypPairCLE.differentiable.differentiableAt.comp w
    ((hypCoord 1).differentiableAt.prodMk
      ((hypCoord 0).differentiableAt.sub ((hypCoord 0).differentiableAt.pow 3)))
    ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [hypHamiltonianVF_def]))

theorem norm_fderiv_hypHamiltonianVF_le_of_mem_ball {R : ℝ} {w : HypPhase}
    (hw : w ∈ Metric.ball (0 : HypPhase) R) :
    ‖fderiv ℝ hypHamiltonianVF w‖ ≤ 1 + 3 * R ^ 2 := by
  have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
  rw [fderiv_hypHamiltonianVF_eq, Matrix.l2_opNorm_toEuclideanCLM]
  exact (norm_add_le _ _).trans (add_le_add norm_quarticLinGen.le
    (norm_lowerLeft_le_mul ((PiLp.norm_apply_le w 0).trans hw'.le)))

/-- Energy-cutoff independence of `quarticHypFlow E t z₀` on
`{z₀ | H_hyp(z₀) < E₁ + 1/2} ∩ {z₀ | H_hyp(z₀) < E₂ + 1/2}`. -/
theorem quarticHypFlow_eq_of_lt {E₁ E₂ : ℝ} {z₀ : HypPhase}
    (h₁ : quarticHypHam z₀ < E₁ + 1 / 2) (h₂ : quarticHypHam z₀ < E₂ + 1 / 2) (t : ℝ) :
    quarticHypFlow E₁ t z₀ = quarticHypFlow E₂ t z₀ := by
  have hpos : ∀ {w₀ : HypPhase}, quarticHypHam w₀ < E₁ + 1 / 2 →
      quarticHypHam w₀ < E₂ + 1 / 2 → ∀ s : ℝ, 0 ≤ s →
        quarticHypFlow E₁ s w₀ = quarticHypFlow E₂ s w₀ := by
    intro w₀ hw₁ hw₂ s hs
    let R : ℝ := cutoffRadius (min E₁ E₂)
    let L : ℝ := 1 + 3 * R ^ 2
    have hLip : ∀ u₁ ∈ Metric.ball (0 : HypPhase) R, ∀ u₂ ∈ Metric.ball (0 : HypPhase) R,
        ‖hypHamiltonianVF u₁ - hypHamiltonianVF u₂‖ ≤ L * ‖u₁ - u₂‖ := fun u₁ hu₁ u₂ hu₂ ↦
      (convex_ball (0 : HypPhase) R).norm_image_sub_le_of_norm_fderiv_le
        (C := L) (fun u _ ↦ differentiable_hypHamiltonianVF u)
        (fun _ hu ↦ norm_fderiv_hypHamiltonianVF_le_of_mem_ball hu) hu₂ hu₁
    let g : ℝ → HypPhase := fun r ↦ quarticHypFlow E₁ r w₀ - quarticHypFlow E₂ r w₀
    let g' : ℝ → HypPhase := fun r ↦
      hypHamiltonianVF (quarticHypFlow E₁ r w₀) - hypHamiltonianVF (quarticHypFlow E₂ r w₀)
    have hg_cont : ContinuousOn g (Set.Icc 0 s) :=
      (((quarticHypFlow E₁).continuous continuous_id continuous_const).sub
        ((quarticHypFlow E₂).continuous continuous_id continuous_const)).continuousOn
    have hg_deriv : ∀ r ∈ Set.Ico 0 s, HasDerivWithinAt g (g' r) (Set.Ici r) r := fun r _ ↦
      ((hasDerivAt_quarticHypFlow_of_lt hw₁ r).sub
        (hasDerivAt_quarticHypFlow_of_lt hw₂ r)).hasDerivWithinAt
    have hg0 : g 0 = 0 := by simp [g, Flow.map_zero_apply]
    have hmem1 (r : ℝ) : quarticHypFlow E₁ r w₀ ∈ Metric.ball (0 : HypPhase) R := by
      rw [Metric.mem_ball, dist_zero_right]
      refine norm_lt_cutoffRadius_of_quarticHypHam_lt ?_
      rw [quarticHypFlow_conserves_of_lt hw₁ r, min_add]; exact lt_min hw₁ hw₂
    have hmem2 (r : ℝ) : quarticHypFlow E₂ r w₀ ∈ Metric.ball (0 : HypPhase) R := by
      rw [Metric.mem_ball, dist_zero_right]
      refine norm_lt_cutoffRadius_of_quarticHypHam_lt ?_
      rw [quarticHypFlow_conserves_of_lt hw₂ r, min_add]; exact lt_min hw₁ hw₂
    have hbd : ∀ r ∈ Set.Ico 0 s, ‖g' r‖ ≤ L * ‖g r‖ := fun r _ ↦
      hLip _ (hmem1 r) _ (hmem2 r)
    exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hg_cont hg_deriv hg0 hbd s ⟨hs, le_rfl⟩)
  rcases le_total 0 t with ht | ht
  · exact hpos h₁ h₂ t ht
  · have ht_rev := congrArg quarticTimeRev
      (hpos (w₀ := quarticTimeRev z₀) (by simpa using h₁) (by simpa using h₂) (-t)
        (neg_nonneg.mpr ht))
    rw [show t = -(-t) from (neg_neg t).symm, quarticHypFlow_neg_eq_timeRev_of_lt h₁ (-t),
      quarticHypFlow_neg_eq_timeRev_of_lt h₂ (-t)]
    exact ht_rev

/-- Energy-cutoff independence of `fderiv ℝ (quarticHypFlow E t) z₀` on
`{z₀ | H_hyp(z₀) < E₁ + 1/2} ∩ {z₀ | H_hyp(z₀) < E₂ + 1/2}`. -/
theorem fderiv_quarticHypFlow_eq_of_lt {E₁ E₂ : ℝ} {z₀ : HypPhase}
    (h₁ : quarticHypHam z₀ < E₁ + 1 / 2) (h₂ : quarticHypHam z₀ < E₂ + 1 / 2) (t : ℝ) :
    fderiv ℝ (quarticHypFlow E₁ t) z₀ = fderiv ℝ (quarticHypFlow E₂ t) z₀ := by
  have hU : {z : HypPhase | quarticHypHam z < E₁ + 1 / 2 ∧
      quarticHypHam z < E₂ + 1 / 2} ∈ 𝓝 z₀ :=
    ((isOpen_lt (contDiff_quarticHypHam 0).continuous continuous_const).inter
      (isOpen_lt (contDiff_quarticHypHam 0).continuous continuous_const)).mem_nhds ⟨h₁, h₂⟩
  exact Filter.EventuallyEq.fderiv_eq <| Filter.eventually_of_mem hU fun z hz ↦
    quarticHypFlow_eq_of_lt hz.1 hz.2 t

/-- Energy-cutoff independence of forward stretching on
`{H_hyp < E₁ + 1/2} ∩ {H_hyp < E₂ + 1/2}`. -/
theorem autoStretchFwd_quarticHyp_eq_of_lt {E₁ E₂ : ℝ} {z₀ : HypPhase}
    (h₁ : quarticHypHam z₀ < E₁ + 1 / 2) (h₂ : quarticHypHam z₀ < E₂ + 1 / 2) (T : ℝ) :
    autoStretchFwd (quarticHypFlow E₁) z₀ T = autoStretchFwd (quarticHypFlow E₂) z₀ T := by
  simp only [autoStretchFwd_def, autoTangentMap_def, fderiv_quarticHypFlow_eq_of_lt h₁ h₂ T]

/-- Energy-cutoff independence of backward stretching on
`{H_hyp < E₁ + 1/2} ∩ {H_hyp < E₂ + 1/2}`. -/
theorem autoStretchBwd_quarticHyp_eq_of_lt {E₁ E₂ : ℝ} {z₀ : HypPhase}
    (h₁ : quarticHypHam z₀ < E₁ + 1 / 2) (h₂ : quarticHypHam z₀ < E₂ + 1 / 2) (T : ℝ) :
    autoStretchBwd (quarticHypFlow E₁) z₀ T = autoStretchBwd (quarticHypFlow E₂) z₀ T := by
  simp only [autoStretchBwd_def, autoTangentMap_def,
    fderiv_quarticHypFlow_eq_of_lt h₁ h₂ (-T)]

/-- Energy-cutoff independence of Lagrangian betweenness on
`{z₀ | H_hyp(z₀) < E₁ + 1/2} ∩ {z₀ | H_hyp(z₀) < E₂ + 1/2}`. -/
theorem autoLagrangianBetweenness_quarticHyp_eq_of_lt {E₁ E₂ : ℝ} {z₀ : HypPhase}
    (h₁ : quarticHypHam z₀ < E₁ + 1 / 2) (h₂ : quarticHypHam z₀ < E₂ + 1 / 2) (τ : ℝ) :
    autoLagrangianBetweenness (quarticHypFlow E₁) z₀ τ =
      autoLagrangianBetweenness (quarticHypFlow E₂) z₀ τ := by
  simp only [autoLagrangianBetweenness_def, autoSplitProduct_def,
    autoStretchBwd_quarticHyp_eq_of_lt h₁ h₂, autoStretchFwd_quarticHyp_eq_of_lt h₁ h₂]

/-! ### Flow Continuity and Local Tangent Operator Norm Bound -/

theorem continuous_quarticHypFlow_zero (z₀ : HypPhase) :
    Continuous fun u ↦ (quarticHypFlow 1 u z₀).ofLp 0 := by
  simpa [Function.comp_def] using (hypCoord 0).continuous.comp
    ((quarticHypFlow 1).continuous continuous_id (continuous_const (y := z₀)))

theorem norm_quarticHypFlow_sub_le {z₀ : HypPhase} {δ : ℝ}
    (hδ : ∀ z ∈ Metric.ball z₀ δ, quarticHypHam z < 1 + 1 / 2) :
    let L : ℝ := 1 + 3 * cutoffRadius 1 ^ 2
    ∀ z₁ ∈ Metric.ball z₀ δ, ∀ z₂ ∈ Metric.ball z₀ δ, ∀ s : ℝ,
      ‖quarticHypFlow 1 s z₁ - quarticHypFlow 1 s z₂‖ ≤ Real.exp (L * |s|) * ‖z₁ - z₂‖ := by
  intro L z₁ hz₁ z₂ hz₂ s
  have hLip : ∀ w₁ ∈ Metric.ball (0 : HypPhase) (cutoffRadius 1),
      ∀ w₂ ∈ Metric.ball (0 : HypPhase) (cutoffRadius 1),
        ‖hypHamiltonianVF w₁ - hypHamiltonianVF w₂‖ ≤ L * ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦
    (convex_ball (0 : HypPhase) (cutoffRadius 1)).norm_image_sub_le_of_norm_fderiv_le
      (C := L) (fun w _ ↦ differentiable_hypHamiltonianVF w)
      (fun _ hw ↦ by dsimp only [L]; exact norm_fderiv_hypHamiltonianVF_le_of_mem_ball hw) hw₂ hw₁
  have hpos : ∀ w₁ w₂ : HypPhase, quarticHypHam w₁ < 1 + 1 / 2 →
      quarticHypHam w₂ < 1 + 1 / 2 → ∀ r : ℝ, 0 ≤ r →
      ‖quarticHypFlow 1 r w₁ - quarticHypFlow 1 r w₂‖ ≤ Real.exp (L * r) * ‖w₁ - w₂‖ := by
    intro w₁ w₂ hw₁ hw₂ r hr
    let g : ℝ → HypPhase := fun q ↦ quarticHypFlow 1 q w₁ - quarticHypFlow 1 q w₂
    have hg_der (q : ℝ) : HasDerivAt g (hypHamiltonianVF (quarticHypFlow 1 q w₁) -
        hypHamiltonianVF (quarticHypFlow 1 q w₂)) q :=
      (hasDerivAt_quarticHypFlow_of_lt hw₁ q).sub (hasDerivAt_quarticHypFlow_of_lt hw₂ q)
    have h0 : ‖g 0‖ ≤ ‖w₁ - w₂‖ := by simp [g, Flow.map_zero_apply]
    have hbd : ∀ q ∈ Set.Ico 0 r, ‖hypHamiltonianVF (quarticHypFlow 1 q w₁) -
        hypHamiltonianVF (quarticHypFlow 1 q w₂)‖ ≤ L * ‖g q‖ + 0 := fun q _ ↦ by
      rw [add_zero]
      exact hLip _ (quarticHypFlow_mem_ball_of_lt hw₁ q) _ (quarticHypFlow_mem_ball_of_lt hw₂ q)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      ((continuous_iff_continuousAt.2 fun q ↦ (hg_der q).continuousAt).continuousOn)
      (fun q _ ↦ (hg_der q).hasDerivWithinAt) h0 hbd r ⟨hr, le_rfl⟩
    simpa [g, sub_zero, gronwallBound_ε0, mul_comm] using hgr
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact hpos z₁ z₂ (hδ z₁ hz₁) (hδ z₂ hz₂) s hs
  · rw [abs_of_nonpos hs]
    conv_lhs =>
      rw [show s = -(-s) from (neg_neg s).symm,
        quarticHypFlow_neg_eq_timeRev_of_lt (hδ z₁ hz₁) (-s),
        quarticHypFlow_neg_eq_timeRev_of_lt (hδ z₂ hz₂) (-s), ← map_sub, quarticTimeRev.norm_map]
    have htr := hpos (quarticTimeRev z₁) (quarticTimeRev z₂)
      (by simpa using hδ z₁ hz₁) (by simpa using hδ z₂ hz₂) (-s) (neg_nonneg.mpr hs)
    rwa [← map_sub, quarticTimeRev.norm_map] at htr

theorem norm_fderiv_quarticHypFlow_le_on_ball {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1) :
    ∃ δ > 0, ∃ L : ℝ, 0 ≤ L ∧ (∀ z ∈ Metric.ball z₀ δ, quarticHypHam z < 1 + 1 / 2) ∧
      ∀ (u : ℝ) (z : HypPhase), z ∈ Metric.ball z₀ δ →
        ‖fderiv ℝ (quarticHypFlow 1 u) z‖ ≤ Real.exp (L * |u|) := by
  have hlt : quarticHypHam z₀ < 1 + 1 / 2 :=
    (quarticHypHam_le_one_of_norm_le_one hz).trans_lt (by norm_num)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (contDiff_quarticHypHam 0).continuous continuous_const) z₀ hlt
  let L : ℝ := 1 + 3 * cutoffRadius 1 ^ 2
  refine ⟨δ, hδpos, L, by have := cutoffRadius_pos 1; positivity, fun z hzmem ↦ hδ hzmem,
    fun u z hzball ↦ ?_⟩
  have hlip : LipschitzOnWith (Real.toNNReal (Real.exp (L * |u|)))
      (quarticHypFlow 1 u) (Metric.ball z₀ δ) :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le] using
        norm_quarticHypFlow_sub_le hδ z₁ hz₁ z₂ hz₂ u
  exact (norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hzball) hlip).trans_eq
    (Real.coe_toNNReal _ (Real.exp_pos _).le)

theorem sigmaMax_conj_quarticEigenBasis (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (quarticEigenBasisMatrix * M * quarticEigenBasisMatrix)) =
      sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  rw [sigmaMax_def, sigmaMax_def, Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.l2_opNorm_toEuclideanCLM, norm_conj_quarticEigenBasis]

theorem sigmaMax_sq_fin_two_bounds (G : Matrix (Fin 2) (Fin 2) ℝ) :
    let g₁₁ := G 0 0 ^ 2 + G 1 0 ^ 2
    let g₁₂ := G 0 0 * G 0 1 + G 1 0 * G 1 1
    let g₂₂ := G 0 1 ^ 2 + G 1 1 ^ 2
    g₁₁ ≤ sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) G) ^ 2 ∧
      (g₂₂ < g₁₁ →
        sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) G) ^ 2 ≤ g₁₁ + g₁₂ ^ 2 / (g₁₁ - g₂₂)) := by
  intro g₁₁ g₁₂ g₂₂; let T := Matrix.toEuclideanCLM (𝕜 := ℝ) G
  have hTnorm (v : HypPhase) : ‖T v‖ ^ 2 =
      g₁₁ * v.ofLp 0 ^ 2 + 2 * g₁₂ * v.ofLp 0 * v.ofLp 1 + g₂₂ * v.ofLp 1 ^ 2 := by
    rw [norm_sq_hypPhase_eq, Matrix.ofLp_toEuclideanCLM]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g₁₁, g₁₂, g₂₂]; ring
  refine ⟨?_, fun hlt ↦ ?_⟩
  · let e₀ : HypPhase := EuclideanSpace.single 0 1
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single]] using
        norm_apply_le_sigmaMax_mul T e₀) 2
    rwa [show ‖T e₀‖ ^ 2 = g₁₁ by rw [hTnorm e₀]; simp [e₀]] at hsq
  · let D := g₁₁ - g₂₂; have hD : 0 < D := sub_pos.mpr hlt
    let M := g₁₁ + g₁₂ ^ 2 / D
    have hM : 0 ≤ M := add_nonneg (by dsimp [g₁₁]; positivity) (div_nonneg (sq_nonneg _) hD.le)
    have hle : sigmaMax T ≤ Real.sqrt M := (sigmaMax_le_iff (Real.sqrt_nonneg M)).mpr fun v ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg v))).mp ?_
      rw [mul_pow, Real.sq_sqrt hM, hTnorm v, norm_sq_hypPhase_eq, ← sub_nonneg]
      refine (mul_nonneg_iff_of_pos_left hD).mp ?_
      rw [show D * (M * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) -
          (g₁₁ * v.ofLp 0 ^ 2 + 2 * g₁₂ * v.ofLp 0 * v.ofLp 1 + g₂₂ * v.ofLp 1 ^ 2)) =
          (D * v.ofLp 1 - g₁₂ * v.ofLp 0) ^ 2 + g₁₂ ^ 2 * v.ofLp 1 ^ 2 from by
        dsimp [D, M]; field_simp [hD.ne']; ring]; positivity
    exact (pow_le_pow_left₀ (sigmaMax_nonneg T) hle 2).trans_eq (Real.sq_sqrt hM)

theorem conj_lowerLeft (c : ℝ) :
    quarticEigenBasisMatrix * !![0, 0; c, 0] * quarticEigenBasisMatrix =
      !![c / 2, c / 2; -c / 2, -c / 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quarticEigenBasisMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    · ring_nf; rw [show (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 by
        rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]]; ring

/-! ### Duhamel Matrix Helpers and Hyperbolic Integrals -/

theorem continuous_quarticPerturbA (x₀ p₀ : ℝ) : Continuous (quarticPerturbA x₀ p₀) := by
  have hlin : Continuous fun u ↦ quarticLinX x₀ p₀ u := by simp only [quarticLinX_def]; fun_prop
  rw [show quarticPerturbA x₀ p₀ = fun u ↦ !![0, 0; -3 * quarticLinX x₀ p₀ u ^ 2, 0] from
    funext fun u ↦ quarticPerturbA_def x₀ p₀ u]
  exact continuous_lowerLeft (continuous_const.mul (hlin.pow 2))

/-- First-order Duhamel expansion matrix of the linearized quartic saddle system. -/
noncomputable def duhamelMatrix (x₀ p₀ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (t • quarticLinGen) + ∫ u in (0 : ℝ)..t,
    NormedSpace.exp ((t - u) • quarticLinGen) * quarticPerturbA x₀ p₀ u *
      NormedSpace.exp (u • quarticLinGen)

theorem duhamelMatrix_def (x₀ p₀ t : ℝ) :
    duhamelMatrix x₀ p₀ t = NormedSpace.exp (t • quarticLinGen) + ∫ u in (0 : ℝ)..t,
      NormedSpace.exp ((t - u) • quarticLinGen) * quarticPerturbA x₀ p₀ u *
        NormedSpace.exp (u • quarticLinGen) := by rw [duhamelMatrix]

/-- Eigenbasis-conjugated first-order Duhamel matrix `P * duhamelMatrix * P`. -/
noncomputable def conjDuhamel (x₀ p₀ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  quarticEigenBasisMatrix * duhamelMatrix x₀ p₀ t * quarticEigenBasisMatrix

theorem conjDuhamel_def (x₀ p₀ t : ℝ) :
    conjDuhamel x₀ p₀ t =
      quarticEigenBasisMatrix * duhamelMatrix x₀ p₀ t * quarticEigenBasisMatrix := by
  rw [conjDuhamel]

private lemma conj_duhamel_integrand (x₀ p₀ t u : ℝ) :
    quarticEigenBasisMatrix * (NormedSpace.exp ((t - u) • quarticLinGen) *
        quarticPerturbA x₀ p₀ u * NormedSpace.exp (u • quarticLinGen)) *
      quarticEigenBasisMatrix =
      !![(-3 / 2) * quarticLinX x₀ p₀ u ^ 2 * Real.exp t,
         (-3 / 2) * quarticLinX x₀ p₀ u ^ 2 * Real.exp (t - 2 * u);
         (3 / 2) * quarticLinX x₀ p₀ u ^ 2 * Real.exp (-t + 2 * u),
         (3 / 2) * quarticLinX x₀ p₀ u ^ 2 * Real.exp (-t)] := by
  have hP2 (X : Matrix (Fin 2) (Fin 2) ℝ) :
      quarticEigenBasisMatrix * (quarticEigenBasisMatrix * X) = X := by
    rw [← mul_assoc, quarticEigenBasisMatrix_mul_self, one_mul]
  rw [show ∀ A B C : Matrix (Fin 2) (Fin 2) ℝ,
        quarticEigenBasisMatrix * (A * B * C) * quarticEigenBasisMatrix =
          (quarticEigenBasisMatrix * A * quarticEigenBasisMatrix) *
            (quarticEigenBasisMatrix * B * quarticEigenBasisMatrix) *
            (quarticEigenBasisMatrix * C * quarticEigenBasisMatrix) from fun A B C ↦ by
      simp only [mul_assoc, hP2],
    conj_exp_quarticLinGen, conj_exp_quarticLinGen, quarticPerturbA_def, conj_lowerLeft]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add]
  · rw [mul_right_comm (Real.exp (t - u)), ← Real.exp_add, show t - u + u = t by ring]; ring
  · rw [mul_right_comm (Real.exp (t - u)), ← Real.exp_add,
      show t - u + -u = t - 2 * u by ring]; ring
  · rw [mul_right_comm (Real.exp (-(t - u))), ← Real.exp_add,
      show -(t - u) + u = -t + 2 * u by ring]; ring
  · rw [mul_right_comm (Real.exp (-(t - u))), ← Real.exp_add,
      show -(t - u) + -u = -t by ring]; ring

theorem conjDuhamel_entries (x₀ p₀ t : ℝ) :
    conjDuhamel x₀ p₀ t 0 0 =
        Real.exp t * (1 - (3 / 2) * ∫ u in (0 : ℝ)..t, quarticLinX x₀ p₀ u ^ 2) ∧
      conjDuhamel x₀ p₀ t 0 1 =
        ∫ u in (0 : ℝ)..t, (-3 / 2) * quarticLinX x₀ p₀ u ^ 2 * Real.exp (t - 2 * u) ∧
      conjDuhamel x₀ p₀ t 1 0 =
        ∫ u in (0 : ℝ)..t, (3 / 2) * quarticLinX x₀ p₀ u ^ 2 * Real.exp (-t + 2 * u) ∧
      conjDuhamel x₀ p₀ t 1 1 =
        Real.exp (-t) * (1 + (3 / 2) * ∫ u in (0 : ℝ)..t, quarticLinX x₀ p₀ u ^ 2) := by
  let conjP : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ quarticEigenBasisMatrix * A * quarticEigenBasisMatrix
        map_add' := fun _ _ ↦ by noncomm_ring
        map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
      1 fun A ↦ by change ‖quarticEigenBasisMatrix * A * quarticEigenBasisMatrix‖ ≤ 1 * ‖A‖
                   rw [one_mul, norm_conj_quarticEigenBasis]
  let evalMat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
      fun A ↦ by change |A i j| ≤ 1 * ‖A‖; rw [one_mul]; exact entry_abs_le_norm A i j
  have hint : IntervalIntegrable (fun u ↦ NormedSpace.exp ((t - u) • quarticLinGen) *
      quarticPerturbA x₀ p₀ u * NormedSpace.exp (u • quarticLinGen)) volume 0 t :=
    (((continuous_exp_quarticLinGen.comp (continuous_const.sub continuous_id)).mul
      (continuous_quarticPerturbA x₀ p₀)).mul continuous_exp_quarticLinGen).intervalIntegrable 0 t
  have hG (i j : Fin 2) : conjDuhamel x₀ p₀ t i j =
      (quarticEigenBasisMatrix * NormedSpace.exp (t • quarticLinGen) *
        quarticEigenBasisMatrix) i j +
      ∫ u in (0 : ℝ)..t, (quarticEigenBasisMatrix * (NormedSpace.exp ((t - u) • quarticLinGen) *
        quarticPerturbA x₀ p₀ u * NormedSpace.exp (u • quarticLinGen)) *
        quarticEigenBasisMatrix) i j := by
    have hcomm := ((evalMat i j).comp conjP).intervalIntegral_comp_comm hint
    rw [show conjDuhamel x₀ p₀ t i j = ((evalMat i j).comp conjP) (duhamelMatrix x₀ p₀ t) by
        rw [conjDuhamel_def]; rfl, duhamelMatrix_def, map_add, ← hcomm]; congr 1
  simp_rw [conj_duhamel_integrand, conj_exp_quarticLinGen] at hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hG 0 0]
    simp only [Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
    ring
  · rw [hG 0 1]; simp
  · rw [hG 1 0]; simp
  · rw [hG 1 1]
    simp only [Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
    ring

theorem abs_duhamel_offDiag_le {τ : ℝ} (hτ : 0 ≤ τ) {z₀ : HypPhase} {t c : ℝ}
    (hc : |c| = 3 / 2) (ht : t ∈ Set.Icc 0 τ) {φ : ℝ → ℝ} (hφ : ∀ u ∈ Set.Icc 0 t, φ u ≤ τ) :
    |∫ u in (0 : ℝ)..t, c * quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2 * Real.exp (φ u)| ≤
      6 * Real.exp (3 * τ) * t * ‖z₀‖ ^ 2 := by
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := 6 * Real.exp (3 * τ) * ‖z₀‖ ^ 2)
    (f := fun u ↦ c * quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2 * Real.exp (φ u)) fun u hu ↦ by
    rw [Set.uIoc_of_le ht.1] at hu
    have hx := abs_quarticLinX_le hτ z₀ ⟨hu.1.le, hu.2.trans ht.2⟩
    have hx2 : quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2 ≤ 4 * Real.exp (2 * τ) * ‖z₀‖ ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans_eq
        (by rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf)
    calc ‖c * quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2 * Real.exp (φ u)‖
        = (3 / 2) * quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2 * Real.exp (φ u) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, hc, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (Real.exp_pos _)]
      _ ≤ (3 / 2) * (4 * Real.exp (2 * τ) * ‖z₀‖ ^ 2) * Real.exp τ := by
          gcongr; exact hφ u ⟨hu.1.le, hu.2⟩
      _ = 6 * Real.exp (3 * τ) * ‖z₀‖ ^ 2 := by
          rw [show (3 / 2 : ℝ) * (4 * Real.exp (2 * τ) * ‖z₀‖ ^ 2) * Real.exp τ =
            6 * (Real.exp (2 * τ) * Real.exp τ) * ‖z₀‖ ^ 2 by ring, ← Real.exp_add,
            show 2 * τ + τ = 3 * τ by ring]
  rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hn; exact hn.trans_eq (by ring)

theorem integral_cosh_sq (s : ℝ) :
    ∫ u in (0 : ℝ)..s, Real.cosh u ^ 2 = Real.sinh (2 * s) / 4 + s / 2 := by
  have hder (u : ℝ) :
      HasDerivAt (fun t ↦ Real.sinh (2 * t) / 4 + t / 2) (Real.cosh u ^ 2) u :=
    (((Real.hasDerivAt_sinh (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).div_const 4
      |>.add ((hasDerivAt_id u).div_const 2)).congr_deriv <| by
        linarith [Real.cosh_two_mul u, Real.cosh_sq_sub_sinh_sq u]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hder u)
    (Continuous.intervalIntegrable (by fun_prop) 0 s)

theorem integral_sinh_sq (s : ℝ) :
    ∫ u in (0 : ℝ)..s, Real.sinh u ^ 2 = Real.sinh (2 * s) / 4 - s / 2 := by
  rw [show (fun u ↦ Real.sinh u ^ 2) = fun u ↦ Real.cosh u ^ 2 - 1 from funext fun u ↦ by
      linarith [Real.cosh_sq_sub_sinh_sq u],
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 s)
      intervalIntegrable_const,
    integral_cosh_sq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring

theorem continuous_integral_quarticLinX_sq (x₀ q₀ : ℝ) :
    Continuous fun t ↦ ∫ u in (0 : ℝ)..t, quarticLinX x₀ q₀ u ^ 2 :=
  intervalIntegral.continuous_primitive (fun a b ↦ Continuous.intervalIntegrable
    (by simp only [quarticLinX_def]; fun_prop) a b) 0

end Papers.arxiv_2609_14378
