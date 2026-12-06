/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.Defs
public import PaperLib.Analysis.ODE.LocalStability
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Linearization, Characteristic Equation, and Spectral Robustness

Formalization of the linearization, characteristic equation
(`\eqref{eq:characteristic-equation-general}`), spectral bound, exponential mode instability, and
spectral small-delay robustness for Carlo Cattani's delayed generalized Lotka–Volterra paper
(`arXiv:2606.20685`, Section 5.1–5.3).

## Main declarations

* `Papers.arxiv_2606_20685.delayedLVLinearPathOp`,
  `Papers.arxiv_2606_20685.delayedLVLinearOp`,
  `Papers.arxiv_2606_20685.delayedLVNonlinearRem`,
  `Papers.arxiv_2606_20685.delayedLVField_eq_linear_add_rem`,
  `Papers.arxiv_2606_20685.norm_delayedLVNonlinearRem_le`,
  `Papers.arxiv_2606_20685.hasFDerivAt_delayedLVField_const`,
  `Papers.arxiv_2606_20685.delayedLVLinearOp_zero_delay`.
* `Papers.arxiv_2606_20685.charMatrix`, `Papers.arxiv_2606_20685.charDet`,
  `Papers.arxiv_2606_20685.expMode_solves_iff_charMatrix_mulVec_eq_zero`,
  `Papers.arxiv_2606_20685.exists_expMode_iff_charDet_eq_zero`,
  `Papers.arxiv_2606_20685.spectralBound`,
  `Papers.arxiv_2606_20685.spectralBound_lt_zero_of_forall_re_neg`,
  `Papers.arxiv_2606_20685.linearized_unstable_of_exists_re_pos`.
* `Papers.arxiv_2606_20685.exists_eps_forall_charDet_re_neg_of_isHurwitzStable`.

## Source correspondence

* Source: `4_delayed.tex` (`arXiv:2606.20685`), Section 5
  (`\label{prop:linearization}` L1384–1418, `\eqref{eq:characteristic-equation-general}`–
  `\eqref{eq:M-lambda}` L1448–1482, and spectral part of `\label{thm:small-delay-stability}`
  L1531–1568).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20685

open Filter Metric Set Topology
open scoped Matrix

/-! ### 1. Linearization around a Positive Equilibrium -/

section Linearization

/-- Raw path evaluation of the linearized delayed Lotka–Volterra operator
$(\mathcal{L}\phi)_i = x_i^\ast \sum_j a_{ij}\phi_j(-\delta_{ij})$ on
$\mathbb{R} \to (\iota \to \mathbb{R})$. -/
@[expose]
def delayedLVLinearPathOp {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (ϕ : ℝ → ι → ℝ) : ι → ℝ :=
  fun i ↦ xStar i * ∑ j : ι, A i j * ϕ (-δ i j) j

/-- Definitional unfolding of `delayedLVLinearPathOp`. -/
theorem delayedLVLinearPathOp_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (ϕ : ℝ → ι → ℝ) :
    delayedLVLinearPathOp A δ xStar ϕ = fun i ↦ xStar i * ∑ j : ι, A i j * ϕ (-δ i j) j := rfl

/-- Coordinatewise evaluation of `delayedLVLinearPathOp`. -/
@[simp, grind =]
theorem delayedLVLinearPathOp_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (ϕ : ℝ → ι → ℝ) (i : ι) :
    delayedLVLinearPathOp A δ xStar ϕ i = xStar i * ∑ j : ι, A i j * ϕ (-δ i j) j := rfl

/-- Bounded linear operator $\mathcal{L} : C([-\delta_{\max}, 0], \iota \to \mathbb{R}) \to
(\iota \to \mathbb{R})$ of the linearized delayed Lotka–Volterra system around $x^\ast$. -/
@[expose]
noncomputable def delayedLVLinearOp {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) :
    HistorySpace δ →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ϕ i ↦ xStar i * ∑ j : ι, A i j * ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩ j
      map_add' := fun ϕ ψ ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ϕ ↦ by
        ext i
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
    (∑ i : ι, ∑ j : ι, |xStar i| * |A i j|)
    fun ϕ ↦ by
      have hC : 0 ≤ ∑ i : ι, ∑ j : ι, |xStar i| * |A i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg ϕ))).mpr fun i ↦ ?_
      change |xStar i * ∑ j : ι, A i j * ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩ j| ≤ _
      have hrow : |xStar i * ∑ j : ι, A i j * ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩ j| ≤
          (∑ j : ι, |xStar i| * |A i j|) * ‖ϕ‖ := by
        rw [abs_mul, Finset.sum_mul]
        calc |xStar i| * |∑ j : ι, A i j * ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩ j|
            ≤ |xStar i| * ∑ j : ι, |A i j * ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩ j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ = ∑ j : ι, |xStar i| * |A i j| * |ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩ j| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, mul_assoc]
          _ ≤ ∑ j : ι, |xStar i| * |A i j| * ‖ϕ‖ := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (norm_le_pi_norm (ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩) j).trans
                (ϕ.norm_coe_le_norm _)
      have hsum : ∑ j : ι, |xStar i| * |A i j| ≤ ∑ i' : ι, ∑ j : ι, |xStar i'| * |A i' j| :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j : ι, |xStar i'| * |A i' j|)
          (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
      exact hrow.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg ϕ))

/-- Definitional unfolding of `delayedLVLinearOp`. -/
theorem delayedLVLinearOp_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (ϕ : HistorySpace δ) :
    delayedLVLinearOp A δ hδ xStar ϕ =
      fun i ↦ xStar i * ∑ j : ι, A i j * ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩ j := rfl

/-- Coordinatewise evaluation of `delayedLVLinearOp`. -/
@[simp, grind =]
theorem delayedLVLinearOp_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (ϕ : HistorySpace δ) (i : ι) :
    delayedLVLinearOp A δ hδ xStar ϕ i =
      xStar i * ∑ j : ι, A i j * ϕ ⟨-δ i j, neg_delay_mem_Icc hδ i j⟩ j := rfl

/-- `delayedLVLinearOp` agrees with `delayedLVLinearPathOp` on `extendHistory hδ ϕ`. -/
theorem delayedLVLinearOp_eq_pathOp_extendHistory {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (ϕ : HistorySpace δ) :
    delayedLVLinearOp A δ hδ xStar ϕ =
      delayedLVLinearPathOp A δ xStar (extendHistory hδ ϕ) := by
  ext i
  simp [delayedLVLinearOp_apply, delayedLVLinearPathOp_apply,
    extendHistory_of_mem hδ ϕ (neg_delay_mem_Icc hδ i _)]

/-- Quadratic nonlinear remainder $N_i(\phi) = \phi_i(0)\sum_j a_{ij}\phi_j(-\delta_{ij})$ of
the delayed generalized Lotka–Volterra perturbation equation. -/
@[expose]
def delayedLVNonlinearRem {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (ϕ : ℝ → ι → ℝ) : ι → ℝ :=
  fun i ↦ ϕ 0 i * ∑ j : ι, A i j * ϕ (-δ i j) j

/-- Definitional unfolding of `delayedLVNonlinearRem`. -/
theorem delayedLVNonlinearRem_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (ϕ : ℝ → ι → ℝ) :
    delayedLVNonlinearRem A δ ϕ = fun i ↦ ϕ 0 i * ∑ j : ι, A i j * ϕ (-δ i j) j := rfl

/-- Coordinatewise evaluation of `delayedLVNonlinearRem`. -/
@[simp, grind =]
theorem delayedLVNonlinearRem_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (ϕ : ℝ → ι → ℝ) (i : ι) :
    delayedLVNonlinearRem A δ ϕ i = ϕ 0 i * ∑ j : ι, A i j * ϕ (-δ i j) j := rfl

/-- Exact expansion $F(x^\ast + \phi) = \mathcal{L}\phi + N(\phi)$ around an equilibrium
satisfying $r + A x^\ast = 0$. -/
theorem delayedLVField_eq_linear_add_rem {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (hr : r + A *ᵥ xStar = 0) (ϕ : ℝ → ι → ℝ) :
    delayedLVField r A δ (fun s ↦ xStar + ϕ s) =
      delayedLVLinearPathOp A δ xStar ϕ + delayedLVNonlinearRem A δ ϕ := by
  ext i
  have hri : r i + ∑ j : ι, A i j * xStar j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hr i
  simp only [delayedLVField_apply, Pi.add_apply, delayedLVLinearPathOp_apply,
    delayedLVNonlinearRem_apply]
  calc (xStar i + ϕ 0 i) * (r i + ∑ j : ι, A i j * (xStar j + ϕ (-δ i j) j))
      = (xStar i + ϕ 0 i) * ((r i + ∑ j : ι, A i j * xStar j) +
          ∑ j : ι, A i j * ϕ (-δ i j) j) := by
          simp only [mul_add, Finset.sum_add_distrib]
          ring
    _ = (xStar i + ϕ 0 i) * (∑ j : ι, A i j * ϕ (-δ i j) j) := by rw [hri, zero_add]
    _ = xStar i * ∑ j : ι, A i j * ϕ (-δ i j) j + ϕ 0 i * ∑ j : ι, A i j * ϕ (-δ i j) j := by
          ring

/-- Quadratic upper bound
$\|N(\phi)\| \le \left(\sum_{i,j} |a_{ij}|\right) \|\phi\|_{\delta_{\max}}^2$
on the nonlinear remainder for continuous histories on $[-\delta_{\max}, 0]$. -/
theorem norm_delayedLVNonlinearRem_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {ϕ : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) :
    ‖delayedLVNonlinearRem A δ ϕ‖ ≤
      (∑ i : ι, ∑ j : ι, |A i j|) * ODE.historySupNorm (maxDelay δ) ϕ ^ 2 := by
  set M : ℝ := ODE.historySupNorm (maxDelay δ) ϕ
  have hM : 0 ≤ M := ODE.historySupNorm_nonneg _ _
  have hC : 0 ≤ ∑ i : ι, ∑ j : ι, |A i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (sq_nonneg M))).mpr fun i ↦ ?_
  change |ϕ 0 i * ∑ j : ι, A i j * ϕ (-δ i j) j| ≤ _
  have h0 : |ϕ 0 i| ≤ M :=
    (norm_le_pi_norm (ϕ 0) i).trans
      (ODE.norm_apply_le_historySupNorm hϕ ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩)
  have hdel : ∀ j : ι, |ϕ (-δ i j) j| ≤ M := fun j ↦
    (norm_le_pi_norm (ϕ (-δ i j)) j).trans
      (ODE.norm_apply_le_historySupNorm hϕ (neg_delay_mem_Icc hδ i j))
  have hrow : |ϕ 0 i * ∑ j : ι, A i j * ϕ (-δ i j) j| ≤ (∑ j : ι, |A i j|) * M ^ 2 := by
    rw [abs_mul, Finset.sum_mul]
    calc |ϕ 0 i| * |∑ j : ι, A i j * ϕ (-δ i j) j|
        ≤ M * ∑ j : ι, |A i j * ϕ (-δ i j) j| :=
          mul_le_mul h0 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hM
      _ = ∑ j : ι, |A i j| * (M * |ϕ (-δ i j) j|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul]
          ring
      _ ≤ ∑ j : ι, |A i j| * M ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc M * |ϕ (-δ i j) j| ≤ M * M := mul_le_mul_of_nonneg_left (hdel j) hM
            _ = M ^ 2 := (sq M).symm
  have hsum : ∑ j : ι, |A i j| ≤ ∑ i' : ι, ∑ j : ι, |A i' j| :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j : ι, |A i' j|)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsum (sq_nonneg M))

/-- Fréchet differentiability of $\varphi \mapsto F(\mathrm{extend}(\varphi))$ at the
constant equilibrium history $\varphi^\ast \equiv x^\ast$, with derivative `delayedLVLinearOp`. -/
theorem hasFDerivAt_delayedLVField_const {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (hr : r + A *ᵥ xStar = 0) :
    HasFDerivAt (fun ϕ : HistorySpace δ ↦ delayedLVField r A δ (extendHistory hδ ϕ))
      (delayedLVLinearOp A δ hδ xStar) (ContinuousMap.const _ xStar) := by
  let ϕStar : HistorySpace δ := ContinuousMap.const _ xStar
  let C : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : HistorySpace δ)
    (div_pos hε (by positivity : (0 : ℝ) < C + 1))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hext_add : extendHistory hδ (ϕStar + h) = fun s ↦ xStar + extendHistory hδ h s := by
    ext s i
    simp [ϕStar]
  have hext_zero : extendHistory hδ ϕStar = fun s ↦ xStar + (0 : ℝ → ι → ℝ) s := by
    ext s i
    simp [ϕStar]
  have hdiff : delayedLVField r A δ (extendHistory hδ (ϕStar + h)) -
      delayedLVField r A δ (extendHistory hδ ϕStar) - delayedLVLinearOp A δ hδ xStar h =
      delayedLVNonlinearRem A δ (extendHistory hδ h) := by
    rw [hext_add, hext_zero, delayedLVField_eq_linear_add_rem r A δ xStar hr,
      delayedLVField_eq_linear_add_rem r A δ xStar hr,
      delayedLVLinearOp_eq_pathOp_extendHistory]
    ext i
    simp
  rw [hdiff]
  have hsup : ODE.historySupNorm (maxDelay δ) (extendHistory hδ h) = ‖h‖ :=
    ODE.historySupNorm_projIcc_eq_norm (maxDelay_nonneg hδ) h
  calc ‖delayedLVNonlinearRem A δ (extendHistory hδ h)‖
      ≤ C * ODE.historySupNorm (maxDelay δ) (extendHistory hδ h) ^ 2 :=
        norm_delayedLVNonlinearRem_le A hδ (continuous_extendHistory hδ h).continuousOn
    _ = C * ‖h‖ * ‖h‖ := by rw [hsup]; ring
    _ ≤ (C + 1) * (ε / (C + 1)) * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hh.le (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = ε * ‖h‖ := by field_simp [(by positivity : C + 1 ≠ 0)]

/-- When all interaction delays vanish ($\delta = 0$), `delayedLVLinearOp` reduces to
multiplication by $B = \mathrm{diag}(x^\ast) A$ at $\phi(0)$. -/
theorem delayedLVLinearOp_zero_delay {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hδ : IsInteractionDelay (0 : ι → ι → ℝ)) (xStar : ι → ℝ)
    (ϕ : HistorySpace (0 : ι → ι → ℝ)) :
    delayedLVLinearOp A 0 hδ xStar ϕ =
      (Matrix.diagonal xStar * A) *ᵥ
        (ϕ ⟨0, ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩⟩) := by
  ext i
  simp only [delayedLVLinearOp_apply, Pi.zero_apply, neg_zero, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Linearization

/-! ### 2. Characteristic Equation and Spectral Bound -/

section CharacteristicEquation

/-- Characteristic delay matrix $M_{ij}(\lambda) = x_i^\ast a_{ij} e^{-\lambda \delta_{ij}}$. -/
@[expose]
noncomputable def charMatrix {ι : Type*} (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (lam : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (xStar i : ℂ) * (A i j : ℂ) * Complex.exp (-lam * (δ i j : ℂ))

/-- Definitional unfolding of `charMatrix`. -/
theorem charMatrix_def {ι : Type*} (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (lam : ℂ) :
    charMatrix A δ xStar lam =
      Matrix.of fun i j ↦ (xStar i : ℂ) * (A i j : ℂ) * Complex.exp (-lam * (δ i j : ℂ)) := rfl

/-- Entrywise evaluation of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_apply {ι : Type*} (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (lam : ℂ) (i j : ι) :
    charMatrix A δ xStar lam i j =
      (xStar i : ℂ) * (A i j : ℂ) * Complex.exp (-lam * (δ i j : ℂ)) := rfl

/-- Characteristic determinant $\Delta(\lambda) = \det(\lambda I - M(\lambda))$. -/
@[expose]
noncomputable def charDet {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (lam : ℂ) : ℂ :=
  (lam • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar lam).det

/-- Definitional unfolding of `charDet`. -/
theorem charDet_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (lam : ℂ) :
    charDet A δ xStar lam = (lam • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar lam).det := rfl

private lemma continuous_charDet_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (xStar : ι → ℝ) :
    Continuous fun p : (ι → ι → ℝ) × ℂ ↦ charDet A p.1 xStar p.2 := by
  unfold charDet charMatrix
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  fun_prop

private lemma continuous_charDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) :
    Continuous (charDet A δ xStar) :=
  (continuous_charDet_prod A xStar).comp (continuous_const.prodMk continuous_id)

/-- An exponential ansatz $u(\tau) = e^{\lambda \tau} v$ solves the linearized delayed system
if and only if $(\lambda I - M(\lambda)) v = 0$. -/
theorem expMode_solves_iff_charMatrix_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) (lam : ℂ) (v : ι → ℂ) :
    (∀ (τ : ℝ) (i : ι),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * v i)
        ((xStar i : ℂ) * ∑ j : ι, (A i j : ℂ) *
          (Complex.exp (lam * ((τ - δ i j : ℝ) : ℂ)) * v j)) τ) ↔
      (lam • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar lam) *ᵥ v = 0 := by
  have hderiv : ∀ (τ : ℝ) (i : ι),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * v i)
        (Complex.exp (lam * (τ : ℂ)) * (lam * v i)) τ := by
    intro τ i
    have ht : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam τ := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul lam
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)))
        (Complex.exp (lam * (τ : ℂ)) * lam) τ :=
      (Complex.hasDerivAt_exp (lam * (τ : ℂ))).comp τ ht
    simpa [mul_assoc] using hexp.mul_const (v i)
  have hrhs : ∀ (τ : ℝ) (i : ι),
      (xStar i : ℂ) * ∑ j : ι, (A i j : ℂ) *
        (Complex.exp (lam * ((τ - δ i j : ℝ) : ℂ)) * v j) =
      Complex.exp (lam * (τ : ℂ)) * (charMatrix A δ xStar lam *ᵥ v) i := by
    intro τ i
    simp only [Matrix.mulVec, dotProduct, charMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_shift : Complex.exp (lam * ((τ - δ i j : ℝ) : ℂ)) =
        Complex.exp (lam * (τ : ℂ)) * Complex.exp (-lam * (δ i j : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_shift]
    ring
  constructor
  · intro hsol
    ext i
    have heq := (hderiv 0 i).unique (hsol 0 i)
    rw [hrhs 0 i] at heq
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, sub_eq_zero] at heq ⊢
    exact heq
  · intro hker τ i
    have hi : lam * v i = (charMatrix A δ xStar lam *ᵥ v) i := by
      have := congrFun hker i
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] using this
    rw [hrhs τ i, ← hi]
    exact hderiv τ i

/-- Existence of a nontrivial exponential mode $v \ne 0$ with $(\lambda I - M(\lambda))v = 0$
is equivalent to the characteristic equation $\Delta(\lambda) = 0$. -/
theorem exists_expMode_iff_charDet_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) (lam : ℂ) :
    (∃ v : ι → ℂ, v ≠ 0 ∧ (lam • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar lam) *ᵥ v = 0) ↔
      charDet A δ xStar lam = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- Spectral bound $s(\mathcal{L}) = \sup \{\mathrm{Re}\lambda : \Delta(\lambda) = 0\}$. -/
@[expose]
noncomputable def spectralBound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ lam.re = s}

/-- Definitional unfolding of `spectralBound`. -/
theorem spectralBound_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) :
    spectralBound A δ xStar =
      sSup {s : ℝ | ∃ lam : ℂ, charDet A δ xStar lam = 0 ∧ lam.re = s} := rfl

private lemma norm_le_sum_exp_of_charDet_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {xStar : ι → ℝ} {c lam : ℂ} (hre : c.re ≤ lam.re)
    (hroot : charDet A δ xStar lam = 0) :
    ‖lam‖ ≤ ∑ i : ι, ∑ j : ι, |xStar i| * |A i j| * Real.exp (-c.re * δ i j) := by
  obtain ⟨v, hv, hker⟩ := (exists_expMode_iff_charDet_eq_zero A δ xStar lam).mpr hroot
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) Finset.univ_nonempty
  have hv₀ : 0 < ‖v i₀‖ := by
    by_contra hle
    push Not at hle
    apply hv
    ext i
    have hi : ‖v i‖ ≤ 0 := (hmax i (Finset.mem_univ i)).trans hle
    exact norm_le_zero_iff.mp hi
  have hrow_eq : lam * v i₀ = ∑ j : ι, charMatrix A δ xStar lam i₀ j * v j := by
    have := congrFun hker i₀
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, sub_eq_zero] at this
    exact this
  have hnorm_row : ‖lam‖ * ‖v i₀‖ ≤
      (∑ j : ι, |xStar i₀| * |A i₀ j| * Real.exp (-c.re * δ i₀ j)) * ‖v i₀‖ := by
    rw [← norm_mul, hrow_eq, Finset.sum_mul]
    calc ‖∑ j : ι, charMatrix A δ xStar lam i₀ j * v j‖
        ≤ ∑ j : ι, ‖charMatrix A δ xStar lam i₀ j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, |xStar i₀| * |A i₀ j| * Real.exp (-c.re * δ i₀ j) * ‖v i₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, charMatrix_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
          have hre_mul : (-lam * (δ i₀ j : ℂ)).re ≤ -c.re * δ i₀ j := by
            simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, sub_zero]
            exact mul_le_mul_of_nonneg_right (neg_le_neg hre) (hδ i₀ j)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_mul) (by positivity))
            (hmax j (Finset.mem_univ j)) (norm_nonneg _) (by positivity)
  have hle_row : ‖lam‖ ≤ ∑ j : ι, |xStar i₀| * |A i₀ j| * Real.exp (-c.re * δ i₀ j) :=
    le_of_mul_le_mul_right hnorm_row hv₀
  exact hle_row.trans (Finset.single_le_sum
    (f := fun i ↦ ∑ j : ι, |xStar i| * |A i j| * Real.exp (-c.re * δ i j))
    (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₀))

/-- **Uniform negative spectral gap**: if all characteristic roots lie in the open left
half-plane $\mathrm{Re}\lambda < 0$, then there exists $\alpha > 0$ such that
$\mathrm{Re}\lambda \le -\alpha$ for every characteristic root $\lambda$. -/
theorem spectralBound_lt_zero_of_forall_re_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (xStar : ι → ℝ) (hneg : ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0) :
    ∃ α > (0 : ℝ), ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re ≤ -α := by
  let R₀ : ℝ := ∑ i : ι, ∑ j : ι, |xStar i| * |A i j| * Real.exp (-((-1 : ℂ).re) * δ i j)
  let Z : Set ℂ := {lam : ℂ | charDet A δ xStar lam = 0 ∧ -1 ≤ lam.re}
  have hZ_closed : IsClosed Z :=
    (isClosed_eq (continuous_charDet A δ xStar) continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hZ_sub : Z ⊆ Metric.closedBall (0 : ℂ) R₀ := fun lam hlam ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_sum_exp_of_charDet_eq_zero hδ hlam.2 hlam.1
  have hZ_compact : IsCompact Z :=
    (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset hZ_closed hZ_sub
  rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
  · refine ⟨1, zero_lt_one, fun lam hroot ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hmem : lam ∈ Z := ⟨hroot, by linarith⟩
    rw [hZ_empty] at hmem
    exact hmem
  · obtain ⟨lam₀, hlam₀Z, hlam₀_max⟩ :=
      hZ_compact.exists_isMaxOn hZ_ne Complex.continuous_re.continuousOn
    have hlam₀_neg : lam₀.re < 0 := hneg lam₀ hlam₀Z.1
    refine ⟨min 1 (-lam₀.re), lt_min zero_lt_one (neg_pos.mpr hlam₀_neg), fun lam hroot ↦ ?_⟩
    rcases lt_or_ge lam.re (-1) with hlt | hge
    · linarith [min_le_left (1 : ℝ) (-lam₀.re)]
    · have hle : lam.re ≤ lam₀.re := hlam₀_max ⟨hroot, hge⟩
      linarith [min_le_right (1 : ℝ) (-lam₀.re)]

/-- **Linearized instability from an unstable characteristic root**: if $\Delta(\lambda) = 0$
with $\mathrm{Re}\lambda > 0$, there exists a nontrivial real solution $u(\tau)$ of the
linearized system $\dot{u}(\tau) = \mathcal{L} u_\tau$ growing unboundedly along a divergent
sequence of times. -/
theorem linearized_unstable_of_exists_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) {lam : ℂ}
    (hroot : charDet A δ xStar lam = 0) (hre : 0 < lam.re) :
    ∃ (u : ℝ → ι → ℝ) (seq : ℕ → ℝ),
      (∀ τ : ℝ, HasDerivAt u (delayedLVLinearPathOp A δ xStar (ODE.historySegment u τ)) τ) ∧
      u 0 ≠ 0 ∧ Tendsto seq atTop atTop ∧ Tendsto (fun k ↦ ‖u (seq k)‖) atTop atTop := by
  obtain ⟨v, hv, hker⟩ := (exists_expMode_iff_charDet_eq_zero A δ xStar lam).mpr hroot
  have hex_i₀ : ∃ i₀ : ι, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let c : ℂ := starRingEnd ℂ (v i₀)
  let w : ι → ℂ := c • v
  have hw_ker : (lam • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar lam) *ᵥ w = 0 := by
    rw [Matrix.mulVec_smul, hker, smul_zero]
  have hw_sol := (expMode_solves_iff_charMatrix_mulVec_eq_zero A δ xStar lam w).mpr hw_ker
  let u : ℝ → ι → ℝ := fun τ i ↦ (Complex.exp (lam * (τ : ℂ)) * w i).re
  have hu_deriv : ∀ τ : ℝ,
      HasDerivAt u (delayedLVLinearPathOp A δ xStar (ODE.historySegment u τ)) τ := by
    intro τ
    rw [hasDerivAt_pi]
    intro i
    have hc_deriv : HasDerivAt (fun t : ℝ ↦ (Complex.exp (lam * (t : ℂ)) * w i).re)
        (((xStar i : ℂ) * ∑ j : ι, (A i j : ℂ) *
          (Complex.exp (lam * ((τ - δ i j : ℝ) : ℂ)) * w j)).re) τ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hw_sol τ i)
    refine hc_deriv.congr_deriv ?_
    simp [u, delayedLVLinearPathOp_apply, ODE.historySegment_apply, sub_eq_add_neg,
      Complex.re_sum]
  have hwi₀_re : (w i₀).re = ‖v i₀‖ ^ 2 := by
    have hmul : starRingEnd ℂ (v i₀) * v i₀ = ((‖v i₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    change (c * v i₀).re = ‖v i₀‖ ^ 2
    dsimp [c]
    rw [hmul, Complex.ofReal_re]
  have hu0 : u 0 ≠ 0 := by
    intro h0
    have h0i : u 0 i₀ = 0 := congrFun h0 i₀
    simp only [u, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hwi₀_re] at h0i
    exact hi₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp h0i))
  let T : ℝ := if lam.im = 0 then 1 else 2 * Real.pi / |lam.im|
  have hT_pos : 0 < T := by
    dsimp [T]
    split_ifs with him
    · exact zero_lt_one
    · exact div_pos (by positivity) (abs_pos.mpr him)
  let seq : ℕ → ℝ := fun k ↦ (k : ℝ) * T
  have hseq_top : Tendsto seq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT_pos
  have hexp_seq : ∀ k : ℕ, Complex.exp (lam * (seq k : ℂ)) = (Real.exp (lam.re * seq k) : ℂ) := by
    intro k
    have hdecomp : lam * (seq k : ℂ) =
        (lam.re * seq k : ℝ) + ((lam.im * seq k : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdecomp, Complex.exp_add, Complex.ofReal_exp]
    suffices hunit : Complex.exp (((lam.im * seq k : ℝ) : ℂ) * Complex.I) = 1 by
      rw [hunit, mul_one]
    dsimp [seq, T]
    split_ifs with him
    · simp [him]
    · rcases lt_or_gt_of_ne him with hneg | hpos
      · rw [abs_of_neg hneg]
        have harg : ((lam.im * ((k : ℝ) * (2 * Real.pi / -lam.im)) : ℝ) : ℂ) * Complex.I =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hr : lam.im * ((k : ℝ) * (2 * Real.pi / -lam.im)) = -(k : ℝ) * (2 * Real.pi) := by
            field_simp [him]
          rw [hr]
          push_cast
          ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I (-k)
      · rw [abs_of_pos hpos]
        have harg : ((lam.im * ((k : ℝ) * (2 * Real.pi / lam.im)) : ℝ) : ℂ) * Complex.I =
            ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hr : lam.im * ((k : ℝ) * (2 * Real.pi / lam.im)) = (k : ℝ) * (2 * Real.pi) := by
            field_simp [him]
          rw [hr]
          push_cast
          ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I k
  have hunorm_ge : ∀ k : ℕ, ‖v i₀‖ ^ 2 * Real.exp (lam.re * seq k) ≤ ‖u (seq k)‖ := by
    intro k
    have hval : u (seq k) i₀ = Real.exp (lam.re * seq k) * ‖v i₀‖ ^ 2 := by
      dsimp [u]
      rw [hexp_seq k, Complex.re_ofReal_mul, hwi₀_re]
    calc ‖v i₀‖ ^ 2 * Real.exp (lam.re * seq k)
        = |u (seq k) i₀| := by
          rw [hval, abs_of_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hi₀)))]
          ring
      _ ≤ ‖u (seq k)‖ := norm_le_pi_norm (u (seq k)) i₀
  have hgrow : Tendsto (fun k : ℕ ↦ ‖u (seq k)‖) atTop atTop := by
    have hlow : Tendsto (fun k : ℕ ↦ ‖v i₀‖ ^ 2 * Real.exp (lam.re * seq k)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (hseq_top.const_mul_atTop hre)).const_mul_atTop
        (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
    exact tendsto_atTop_mono hunorm_ge hlow
  exact ⟨u, seq, hu_deriv, hu0, hseq_top, hgrow⟩

end CharacteristicEquation

/-! ### 3. Small-Delay Stability -/

section SmallDelayStability

/-- **Spectral small-delay stability**: if
$B = \mathrm{diag}(x^\ast) A$ is Hurwitz stable, there exists $\varepsilon > 0$ such that
for all interaction delays $0 \le \delta_{ij} < \varepsilon$, every root $\lambda$ of the
characteristic equation $\Delta(\lambda) = 0$ satisfies $\mathrm{Re}\lambda < 0$. -/
theorem exists_eps_forall_charDet_re_neg_of_isHurwitzStable {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (xStar : ι → ℝ)
    (hB : (Matrix.diagonal xStar * A).IsHurwitzStable) :
    ∃ ε > (0 : ℝ), ∀ (δ : ι → ι → ℝ), IsInteractionDelay δ → (∀ i j, δ i j < ε) →
      ∀ lam : ℂ, charDet A δ xStar lam = 0 → lam.re < 0 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨1, zero_lt_one, fun δ _ _ lam hroot ↦ ?_⟩
    have h1 : charDet A δ xStar lam = 1 := by
      rw [charDet_def, Matrix.det_isEmpty]
    rw [h1] at hroot
    exact absurd hroot one_ne_zero
  · have h0_delay : IsInteractionDelay (0 : ι → ι → ℝ) := fun _ _ ↦ le_rfl
    have h0_neg : ∀ lam : ℂ, charDet A 0 xStar lam = 0 → lam.re < 0 := by
      intro lam hroot
      have hmat : charMatrix A 0 xStar lam =
          (Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ) := by
        ext i j
        simp [charMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul]
      have haeval : Polynomial.aeval lam (Matrix.diagonal xStar * A).charpoly = 0 := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
          Matrix.scalar_apply]
        have hdiag : Matrix.diagonal (fun _ : ι ↦ lam) = lam • (1 : Matrix ι ι ℂ) := by
          ext i j
          simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdiag, ← hmat, ← charDet_def]
        exact hroot
      exact (Matrix.isHurwitzStable_iff.mp hB) lam haeval
    obtain ⟨α, hα, hα_bound⟩ := spectralBound_lt_zero_of_forall_re_neg A h0_delay xStar h0_neg
    let c₀ : ℂ := (-(α / 2) : ℝ)
    let R₀ : ℝ := ∑ i : ι, ∑ j : ι, |xStar i| * |A i j| * Real.exp (-c₀.re * 1)
    let K : Set ℂ := Metric.closedBall (0 : ℂ) R₀ ∩ {lam : ℂ | -(α / 2) ≤ lam.re}
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) R₀).inter_right
        (isClosed_le continuous_const Complex.continuous_re)
    let W : Set ((ι → ι → ℝ) × ℂ) := {p | charDet A p.1 xStar p.2 ≠ 0}
    have hW_open : IsOpen W := isOpen_ne_fun (continuous_charDet_prod A xStar) continuous_const
    have hsub : ({(0 : ι → ι → ℝ)} : Set (ι → ι → ℝ)) ×ˢ K ⊆ W := by
      rintro ⟨δ₀, lam⟩ ⟨hδ₀, hlamK⟩ hzero
      rw [Set.mem_singleton_iff] at hδ₀
      subst hδ₀
      have hle := hα_bound lam hzero
      have hge_re : -(α / 2) ≤ lam.re := hlamK.2
      linarith
    obtain ⟨U, V, hU_open, _, h0U, hKV, hUV_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hK_compact hW_open hsub
    obtain ⟨ε₁, hε₁, hballU⟩ := Metric.isOpen_iff.mp hU_open 0 (h0U rfl)
    refine ⟨min 1 ε₁, lt_min zero_lt_one hε₁, fun δ hδ hδ_lt lam hroot ↦ ?_⟩
    by_contra hge
    push Not at hge
    have hδ_le1 : ∀ i j, δ i j ≤ 1 := fun i j ↦ (hδ_lt i j).le.trans (min_le_left 1 ε₁)
    have hδ_in_U : δ ∈ U := by
      apply hballU
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε₁]
      intro i
      rw [pi_norm_lt_iff hε₁]
      intro j
      rw [Real.norm_eq_abs, abs_of_nonneg (hδ i j)]
      exact (hδ_lt i j).trans_le (min_le_right 1 ε₁)
    have hlam_norm : ‖lam‖ ≤ R₀ := by
      have hre_ge : c₀.re ≤ lam.re := by
        have : c₀.re = -(α / 2) := Complex.ofReal_re _
        linarith
      calc ‖lam‖ ≤ ∑ i : ι, ∑ j : ι, |xStar i| * |A i j| * Real.exp (-c₀.re * δ i j) :=
            norm_le_sum_exp_of_charDet_eq_zero hδ hre_ge hroot
        _ ≤ R₀ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hc₀_pos : 0 ≤ -c₀.re := by
              have : c₀.re = -(α / 2) := Complex.ofReal_re _
              linarith
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hδ_le1 i j) hc₀_pos)) (by positivity)
    have hlam_in_K : lam ∈ K := ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hlam_norm,
      by simp only [Set.mem_ofPred_eq]; linarith⟩
    exact hUV_sub (Set.mk_mem_prod hδ_in_U (hKV hlam_in_K)) hroot

end SmallDelayStability

end Papers.arxiv_2606_20685
