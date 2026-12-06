module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2609_16100.AnalyticCutoff
public import Papers.arxiv_2609_16100.Barrier
public import Papers.arxiv_2609_16100.SmoothApproximation

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Real-Analytic Global Regularization of the Modified Barrier Weight on $\mathbb{R}^n$

Global real-analytic (`ContDiff ℝ ⊤`) regularization of the tilted barrier matrix weight on
$\mathbb{R}^n$ via `taylorBarrierPotential`, `analyticConvexRamp`, and `analyticCutoff`,
together with norm confinement, positive definiteness, Gaussian-tail integrability, Taylor
gradient identities, and Bakry--Émery curvature block decompositions.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_16100

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev eVec {n : ℕ} (i : Fin n) : Euc n := EuclideanSpace.single i 1
private abbrev qFn (N : ℕ) (b α r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) : Euc n → ℝ :=
  fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)
private abbrev hessAt {n : ℕ} (f : Euc n → ℝ) (g : Euc n) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-! ### Section 1: Regularized Potential, Cutoff Resolvent, and Matrix Weight -/

/-- Regularized potential $\frac{1}{2}\|g\|^2 + V_N(sX(g)) + K\,\phi_{a,\beta}(V_N(sX(g)))$. -/
def regPotential (a β K : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖g‖ ^ 2 + taylorBarrierPotential N b α (s • rescaledMatrix r A g) +
    K * analyticConvexRamp a β (taylorBarrierPotential N b α (s • rescaledMatrix r A g))

/-- Definitional equation for `Papers.«arxiv-2609.16100».regPotential`. -/
theorem regPotential_def (a β K : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    regPotential a β K N b α r A s g = (1 / 2 : ℝ) * ‖g‖ ^ 2 +
      taylorBarrierPotential N b α (s • rescaledMatrix r A g) +
      K * analyticConvexRamp a β (taylorBarrierPotential N b α (s • rescaledMatrix r A g)) := by
  rw [regPotential]

/-- Smoothly cut-off rescaled matrix $\chi_{b_1, \gamma}(V_N(s X(g)))\,s X(g)$. -/
def cutoffRescaledMatrix (b₁ γ : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin d) (Fin d) ℝ :=
  analyticCutoff b₁ γ (taylorBarrierPotential N b α (s • rescaledMatrix r A g)) •
    (s • rescaledMatrix r A g)

/-- Definitional equation for `Papers.«arxiv-2609.16100».cutoffRescaledMatrix`. -/
theorem cutoffRescaledMatrix_def (b₁ γ : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    cutoffRescaledMatrix b₁ γ N b α r A s g = analyticCutoff b₁ γ
      (taylorBarrierPotential N b α (s • rescaledMatrix r A g)) • (s • rescaledMatrix r A g) := by
  rw [cutoffRescaledMatrix]

/-- Global regularized resolvent $(I - \tilde{Y}(g))^{-1}$. -/
def regResolvent (b₁ γ : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin d) (Fin d) ℝ := (1 - cutoffRescaledMatrix b₁ γ N b α r A s g)⁻¹

/-- Definitional equation for `Papers.«arxiv-2609.16100».regResolvent`. -/
theorem regResolvent_def (b₁ γ : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    regResolvent b₁ γ N b α r A s g = (1 - cutoffRescaledMatrix b₁ γ N b α r A s g)⁻¹ := by
  rw [regResolvent]

/-- Global real-analytic regularized matrix weight $e^{-\psi(g)} \tilde{R}(g)$. -/
def regMatrixWeight (a β b₁ γ K : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-regPotential a β K N b α r A s g) • regResolvent b₁ γ N b α r A s g

/-- Definitional equation for `Papers.«arxiv-2609.16100».regMatrixWeight`. -/
theorem regMatrixWeight_def (a β b₁ γ K : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    regMatrixWeight a β b₁ γ K N b α r A s g =
      Real.exp (-regPotential a β K N b α r A s g) • regResolvent b₁ γ N b α r A s g := by
  rw [regMatrixWeight]

/-! ### Section 2: Norm Bounds, Confinement, Positive Definiteness, Smoothness, Integrability -/

private abbrev rescaledCLM (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) : Euc n →L[ℝ] Mat d :=
  ∑ k : Fin n, (EuclideanSpace.proj k).smulRight ((s / r) • A k)

private lemma rescaledCLM_eq (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) (y : Euc n) :
    s • rescaledMatrix r A y = rescaledCLM r A s y := by
  rw [rescaledMatrix_def, smul_smul, mul_one_div, Finset.smul_sum, rescaledCLM]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _

private lemma rescaledCLM_single (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) (k : Fin n) :
    rescaledCLM r A s (eVec k) = (s / r) • A k := by
  simp [rescaledCLM, ContinuousLinearMap.smulRight_apply]

private lemma herm_smul {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := hM.smul (star_trivial c)

private lemma norm_inv_one_sub_smul_eq {d : ℕ} {Y : Mat d} (hY : Y.IsHermitian) {c : ℝ}
    (hc : ∀ i : Fin d, 1 - c * hY.eigenvalues i ≠ 0) :
    ‖(1 - c • Y)⁻¹‖ = ‖fun i ↦ (1 - c * hY.eigenvalues i)⁻¹‖ := by
  have hdiag : (1 - c • Y)⁻¹ = Unitary.conjStarAlgAut ℝ (Mat d) hY.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ (1 - c * hY.eigenvalues i)⁻¹) := Matrix.inv_eq_right_inv (by
    have h1c : 1 - c • Y = Unitary.conjStarAlgAut ℝ (Mat d) hY.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ 1 - c * hY.eigenvalues i) := by
      simpa using hY.one_sub_smul_eq_conjStarAlgAut_diagonal c
    rw [h1c, ← map_mul]
    have hmul : (Matrix.diagonal fun i ↦ 1 - c * hY.eigenvalues i) *
        (Matrix.diagonal fun i ↦ (1 - c * hY.eigenvalues i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2
      ext i
      exact mul_inv_cancel₀ (hc i)
    rw [hmul, map_one])
  have hU : (hY.eigenvectorUnitary : Mat d) ∈ unitary (Mat d) := hY.eigenvectorUnitary.2
  rw [hdiag, Unitary.conjStarAlgAut_apply, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
    CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal]

/-- Quadratic lower bound `b * ‖Y‖ ^ 2 ≤ taylorBarrierPotential N b α Y` for Hermitian `Y`. -/
theorem b_mul_opNorm_sq_le_taylorBarrierPotential {N : ℕ} {b α : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian) :
    b * ‖Y‖ ^ 2 ≤ taylorBarrierPotential N b α Y := by
  have htr : (Y * Y).trace = ∑ i : Fin d, hY.eigenvalues i ^ 2 := by
    rw [← sq]; simpa using hY.trace_pow_eq_sum_eigenvalues_pow 2
  have hnorm_le : ‖Y‖ ^ 2 ≤ (Y * Y).trace := by
    have htr_nn : 0 ≤ (Y * Y).trace := by
      rw [htr]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hY_le : ‖Y‖ ≤ √(Y * Y).trace := by
      rw [hY.l2_opNorm_eq_norm_eigenvalues]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [htr]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (hY.eigenvalues j)) (Finset.mem_univ i)
    exact (pow_le_pow_left₀ (norm_nonneg _) hY_le 2).trans_eq (Real.sq_sqrt htr_nn)
  have hrem_nn : 0 ≤ α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (Y ^ (2 * k)).trace := by
    simpa [taylorBarrierPotential_def] using taylorBarrierPotential_nonneg (N := N) le_rfl hα hY
  rw [taylorBarrierPotential_def]
  exact (mul_le_mul_of_nonneg_left hnorm_le hb).trans (le_add_of_nonneg_right hrem_nn)

/-- Uniform operator-norm bound `‖cutoffRescaledMatrix b₁ γ N b α r A s g‖ ≤ qstar`. -/
theorem norm_cutoffRescaledMatrix_le {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (_hq0 : 0 < qstar)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    (g : EuclideanSpace ℝ (Fin n)) :
    ‖cutoffRescaledMatrix b₁ γ N b α r A s g‖ ≤ qstar := by
  let Y := s • rescaledMatrix r A g
  have hY : Y.IsHermitian := herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  let u := taylorBarrierPotential N b α Y
  rw [cutoffRescaledMatrix_def, norm_smul, Real.norm_of_nonneg (analyticCutoff_nonneg b₁ γ u)]
  rcases le_or_gt u b₂ with hle | hgt
  · exact (mul_le_mul (analyticCutoff_le_one b₁ γ u) (hcontain hY hle) (norm_nonneg Y)
      zero_le_one).trans_eq (one_mul qstar)
  · have hu : b₁ + 1 ≤ u := by linarith
    have hY_sq : ‖Y‖ ^ 2 ≤ u / b := (le_div_iff₀ hb).mpr
      ((mul_comm (‖Y‖ ^ 2) b).trans_le (b_mul_opNorm_sq_le_taylorBarrierPotential hb.le hα hY))
    have hY_le : ‖Y‖ ≤ √(u / b) := Real.le_sqrt_of_sq_le hY_sq
    exact (mul_le_mul (analyticCutoff_le_exp b₁ γ u) hY_le (norm_nonneg Y)
      (Real.exp_pos _).le).trans ((exp_neg_mul_sqrt_div_le hb₁ hb hγ hu).trans hγ_conf)

/-- Global positive definiteness of `regResolvent b₁ γ N b α r A s g`. -/
theorem posDef_regResolvent {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ)
    {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    (g : EuclideanSpace ℝ (Fin n)) :
    (regResolvent b₁ γ N b α r A s g).PosDef := by
  have hYc_h : (cutoffRescaledMatrix b₁ γ N b α r A s g).IsHermitian := by
    rw [cutoffRescaledMatrix_def]
    exact herm_smul (herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s) _
  have hYc_lt : ‖cutoffRescaledMatrix b₁ γ N b α r A s g‖ < 1 :=
    (norm_cutoffRescaledMatrix_le hb₁ hb₂ hγ hb hα hA_herm hq0 hcontain hγ_conf g).trans_lt hq1
  rw [regResolvent_def]
  exact (posDef_one_sub_of_norm_lt_one hYc_h hYc_lt).1.inv

/-- Uniform operator-norm bound `‖regResolvent b₁ γ N b α r A s g‖ ≤ (1 - qstar)⁻¹`. -/
theorem norm_regResolvent_le {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ)
    {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    (g : EuclideanSpace ℝ (Fin n)) :
    ‖regResolvent b₁ γ N b α r A s g‖ ≤ (1 - qstar)⁻¹ := by
  let Yc := cutoffRescaledMatrix b₁ γ N b α r A s g
  have hYc_h : Yc.IsHermitian := by
    dsimp only [Yc]
    rw [cutoffRescaledMatrix_def]
    exact herm_smul (herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s) _
  have hYc_n :=
    norm_cutoffRescaledMatrix_le (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq0 hcontain hγ_conf g
  have hc : ∀ i, 1 - 1 * hYc_h.eigenvalues i ≠ 0 := fun i ↦ by
    have := abs_lt.mp ((abs_eigenvalue_le_l2_opNorm hYc_h i).trans_lt (hYc_n.trans_lt hq1))
    linarith
  rw [regResolvent_def]
  change ‖(1 - Yc)⁻¹‖ ≤ (1 - qstar)⁻¹
  rw [← one_smul ℝ Yc, norm_inv_one_sub_smul_eq hYc_h hc,
    pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))]
  intro i
  have := abs_le.mp ((abs_eigenvalue_le_l2_opNorm hYc_h i).trans hYc_n)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ 1 - 1 * hYc_h.eigenvalues i))]
  exact inv_anti₀ (sub_pos.mpr hq1) (by linarith)

/-- Global positive definiteness of `regMatrixWeight a β b₁ γ K N b α r A s g`. -/
theorem posDef_regMatrixWeight {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    (g : EuclideanSpace ℝ (Fin n)) :
    (regMatrixWeight a β b₁ γ K N b α r A s g).PosDef :=
  (posDef_regResolvent hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g).smul (Real.exp_pos _)

/-- Gaussian-tail operator-norm bound on `regMatrixWeight`. -/
theorem norm_regMatrixWeight_le {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    (g : EuclideanSpace ℝ (Fin n)) :
    ‖regMatrixWeight a β b₁ γ K N b α r A s g‖ ≤ (1 - qstar)⁻¹ * Real.exp (-‖g‖ ^ 2 / 2) := by
  rw [regMatrixWeight_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq := taylorBarrierPotential_nonneg (N := N) hb.le hα
    (herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s)
  have hr := mul_nonneg hK (analyticConvexRamp_nonneg hβ a (qFn N b α r A s g))
  exact (mul_le_mul (Real.exp_le_exp.mpr (by rw [regPotential_def]; linarith))
    (norm_regResolvent_le hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g) (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- Operator-norm bound on `(1 - c • Y)⁻¹` for `c ∈ [0, 1]` and Hermitian `Y` with `‖Y‖ < 1`. -/
theorem norm_inv_one_sub_smul_le {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian)
    (hYq : ‖Y‖ < 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖(1 - c • Y)⁻¹‖ ≤ ‖(1 - Y)⁻¹‖ + ‖(1 - (-Y))⁻¹‖ := by
  have heig : ∀ i : Fin d, |hY.eigenvalues i| < 1 := fun i ↦
    (abs_eigenvalue_le_l2_opNorm hY i).trans_lt hYq
  have hc_ne : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 1 - t * hY.eigenvalues i ≠ 0 := fun t ht i ↦ by
    obtain ⟨hl, hu⟩ := abs_lt.mp (heig i)
    have hbd : |t * hY.eigenvalues i| < 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht)).trans_lt (heig i)
    linarith [(abs_lt.mp hbd).2]
  have h_eq := norm_inv_one_sub_smul_eq hY (hc_ne c ⟨by linarith, hc1⟩)
  have h1_eq : ‖(1 - Y)⁻¹‖ = ‖fun i ↦ (1 - 1 * hY.eigenvalues i)⁻¹‖ := by
    simpa [one_smul] using norm_inv_one_sub_smul_eq hY (hc_ne 1 ⟨by norm_num, le_rfl⟩)
  have hm1_eq : ‖(1 - (-Y))⁻¹‖ = ‖fun i ↦ (1 - (-1) * hY.eigenvalues i)⁻¹‖ := by
    simpa [neg_one_smul] using norm_inv_one_sub_smul_eq hY (hc_ne (-1) ⟨le_rfl, by norm_num⟩)
  rw [h_eq, pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro i
  have h1m_pos : 0 < 1 - 1 * hY.eigenvalues i := by linarith [(abs_lt.mp (heig i)).2]
  have h1p_pos : 0 < 1 - (-1) * hY.eigenvalues i := by linarith [(abs_lt.mp (heig i)).1]
  have hc_pos : 0 < 1 - c * hY.eigenvalues i := by
    nlinarith [(abs_lt.mp (heig i)).1, (abs_lt.mp (heig i)).2]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  rcases le_or_gt 0 (hY.eigenvalues i) with hpos | hneg
  · have hle : (1 - c * hY.eigenvalues i)⁻¹ ≤ (1 - 1 * hY.eigenvalues i)⁻¹ :=
      inv_anti₀ h1m_pos (by nlinarith)
    have hnorm : (1 - 1 * hY.eigenvalues i)⁻¹ ≤ ‖(1 - Y)⁻¹‖ := by
      rw [h1_eq]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (norm_le_pi_norm (fun j ↦ (1 - 1 * hY.eigenvalues j)⁻¹) i))
    linarith [norm_nonneg (1 - (-Y))⁻¹]
  · have hle : (1 - c * hY.eigenvalues i)⁻¹ ≤ (1 - (-1) * hY.eigenvalues i)⁻¹ :=
      inv_anti₀ h1p_pos (by nlinarith)
    have hnorm : (1 - (-1) * hY.eigenvalues i)⁻¹ ≤ ‖(1 - (-Y))⁻¹‖ := by
      rw [hm1_eq]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (norm_le_pi_norm (fun j ↦ (1 - (-1) * hY.eigenvalues j)⁻¹) i))
    linarith [norm_nonneg (1 - Y)⁻¹]

/-- Real-analyticity of `g ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A g)`. -/
theorem contDiff_taylor_comp (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    ContDiff ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin n) ↦
      taylorBarrierPotential N b α (s • rescaledMatrix r A g)) := by
  rw [show (fun g ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A g)) =
      fun g ↦ taylorBarrierPotential N b α (rescaledCLM r A s g) from
    funext fun g ↦ by simp only [rescaledCLM_eq]]
  exact contDiff_taylorBarrierPotential_comp N b α (rescaledCLM r A s)

/-- Real-analyticity (`ContDiff ℝ ⊤`) of `regPotential a β K N b α r A s`. -/
theorem contDiff_regPotential (a β K : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    ContDiff ℝ ⊤ (regPotential a β K N b α r A s) := by
  have hq := contDiff_taylor_comp N b α r A s
  rw [show regPotential a β K N b α r A s = fun g ↦ (1 / 2 : ℝ) * ‖g‖ ^ 2 + qFn N b α r A s g +
      K * analyticConvexRamp a β (qFn N b α r A s g) from
    funext (regPotential_def a β K N b α r A s)]
  exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).add hq).add
    (contDiff_const.mul ((contDiff_analyticConvexRamp a β).comp hq))

private lemma contDiff_cutoff {b₁ γ : ℝ} (N : ℕ) (b α r : ℝ) {n d : ℕ} (A : Fin n → Mat d)
    (s : ℝ) : ContDiff ℝ ⊤ (cutoffRescaledMatrix b₁ γ N b α r A s) := by
  rw [show cutoffRescaledMatrix b₁ γ N b α r A s =
      fun g ↦ analyticCutoff b₁ γ (qFn N b α r A s g) • rescaledCLM r A s g from
    funext fun g ↦ by simp only [cutoffRescaledMatrix_def, qFn, rescaledCLM_eq]]
  exact ((contDiff_analyticCutoff b₁ γ).comp (contDiff_taylor_comp N b α r A s)).smul
    (rescaledCLM r A s).contDiff

private lemma regResolvent_isUnit {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ)
    {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian → taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar) (g : Euc n) :
    IsUnit (1 - cutoffRescaledMatrix b₁ γ N b α r A s g) := by
  have hYc_h : (cutoffRescaledMatrix b₁ γ N b α r A s g).IsHermitian := by
    rw [cutoffRescaledMatrix_def]
    exact herm_smul (herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s) _
  have hYc_lt : ‖cutoffRescaledMatrix b₁ γ N b α r A s g‖ < 1 :=
    (norm_cutoffRescaledMatrix_le hb₁ hb₂ hγ hb hα hA_herm hq0 hcontain hγ_conf g).trans_lt hq1
  have hpd := (posDef_one_sub_of_norm_lt_one hYc_h hYc_lt).1
  have hdet := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  exact ⟨⟨_, _, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩, rfl⟩

/-- Real-analyticity (`ContDiff ℝ ⊤`) of `regResolvent b₁ γ N b α r A s`. -/
theorem contDiff_regResolvent {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ)
    {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar) :
    ContDiff ℝ ⊤ (regResolvent b₁ γ N b α r A s) := by
  rw [contDiff_iff_contDiffAt]; intro g
  have hunit :=
    regResolvent_isUnit (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  rw [show regResolvent b₁ γ N b α r A s = fun y ↦ Ring.inverse
      (1 - cutoffRescaledMatrix b₁ γ N b α r A s y) from
    funext fun y ↦ by rw [regResolvent_def, Matrix.nonsing_inv_eq_ringInverse]]
  exact (by simpa [hunit.unit_spec] using contDiffAt_ringInverse (n := ⊤) ℝ hunit.unit :
    ContDiffAt ℝ ⊤ Ring.inverse _).comp g
    ((contDiff_const.sub (contDiff_cutoff N b α r A s)).contDiffAt (x := g))

/-- Real-analyticity (`ContDiff ℝ ⊤`) of `regMatrixWeight a β b₁ γ K N b α r A s`. -/
theorem contDiff_regMatrixWeight {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar) :
    ContDiff ℝ ⊤ (regMatrixWeight a β b₁ γ K N b α r A s) := by
  rw [show regMatrixWeight a β b₁ γ K N b α r A s = fun g ↦
      Real.exp (-regPotential a β K N b α r A s g) • regResolvent b₁ γ N b α r A s g from
    funext (regMatrixWeight_def a β b₁ γ K N b α r A s)]
  exact (contDiff_regPotential a β K N b α r A s).neg.exp.smul
    (contDiff_regResolvent hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf)

private lemma abs_dotProduct_mulVec_le_opNorm_dot {d : ℕ} (M : Mat d) (v : Fin d → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * (v ⬝ᵥ v) := by
  let y : Euc d := WithLp.toLp 2 v
  have hns : ‖y‖ ^ 2 = v ⬝ᵥ v := by rw [EuclideanSpace.real_norm_sq_eq]; simp [y, dotProduct, sq]
  rw [← Matrix.inner_toEuclideanCLM M y y]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm y) (norm_nonneg _)).trans_eq
    (by rw [Matrix.l2_opNorm_toEuclideanCLM, ← hns]; ring))

/-- Global Lebesgue integrability of `regMatrixWeight`. -/
theorem integrable_regMatrixWeight {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar) :
    Integrable (regMatrixWeight a β b₁ γ K N b α r A s) volume :=
  ((integrable_poly_mul_exp_neg_half_norm_sq n).const_mul (1 - qstar)⁻¹).mono'
    (contDiff_regMatrixWeight hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain
      hγ_conf).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ (norm_regMatrixWeight_le hb₁ hb₂ hγ hβ hK hb hα hA_herm
      hq0 hq1 hcontain hγ_conf g).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity)))
      (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))))

private lemma integrable_quadForm_regMatrixWeight {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁)
    (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K) {N : ℕ} {b α r : ℝ} (hb : 0 < b)
    (hα : 0 ≤ α) {n d : ℕ} {A : Fin n → Mat d} (hA_herm : ∀ i, (A i).IsHermitian)
    {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian → taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    {v : Euc n → Fin d → ℝ} (hv_cont : Continuous v) {C_sq : ℝ}
    (hv_sq : ∀ g, ‖v g‖ ^ 2 ≤ C_sq * (1 + ‖g‖ ^ 4)) :
    Integrable (fun g ↦ v g ⬝ᵥ (regMatrixWeight a β b₁ γ K N b α r A s g *ᵥ v g)) volume := by
  refine ((integrable_poly_mul_exp_neg_half_norm_sq n).const_mul
      ((d : ℝ) * (1 - qstar)⁻¹ * C_sq)).mono'
    (hv_cont.dotProduct ((contDiff_regMatrixWeight (a := a) (β := β) hb₁ hb₂ hγ hb hα hA_herm hq0
      hq1 hcontain hγ_conf).continuous.matrix_mulVec hv_cont)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  have hdot : v g ⬝ᵥ v g ≤ (d : ℝ) * ‖v g‖ ^ 2 := by
    calc v g ⬝ᵥ v g = ∑ i : Fin d, ‖v g i‖ ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _i : Fin d, ‖v g‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (v g) i) 2
      _ = (d : ℝ) * ‖v g‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [Real.norm_eq_abs]; exact (abs_dotProduct_mulVec_le_opNorm_dot _ _).trans ((mul_le_mul
    (norm_regMatrixWeight_le hb₁ hb₂ hγ hβ hK hb hα hA_herm hq0 hq1 hcontain hγ_conf g)
    ((mul_le_mul_of_nonneg_left (hv_sq g) (Nat.cast_nonneg d)).trans' hdot)
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq1.le)) (Real.exp_pos _).le)).trans_eq (by ring))

/-- Global Lebesgue integrability of `g ↦ f g ⬝ᵥ (M g *ᵥ f g)` for quadratic-growth `C^1` fields. -/
theorem integrable_quad_regMatrixWeight {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hf_bd : ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C * (1 + ‖g‖ ^ 2)) :
    Integrable (fun g ↦ f g ⬝ᵥ (regMatrixWeight a β b₁ γ K N b α r A s g *ᵥ f g)) volume := by
  obtain ⟨C, hC⟩ := hf_bd
  refine integrable_quadForm_regMatrixWeight hb₁ hb₂ hγ hβ hK hb hα hA_herm hq0 hq1 hcontain
    hγ_conf hf_diff.continuous (C_sq := 2 * C ^ 2) fun g ↦ ?_
  calc ‖f g‖ ^ 2
      ≤ (C * (1 + ‖g‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC g) 2
    _ = C ^ 2 * (1 + ‖g‖ ^ 2) ^ 2 := mul_pow _ _ 2
    _ ≤ C ^ 2 * (2 * (1 + ‖g‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - ‖g‖ ^ 2)]) (sq_nonneg C)
    _ = (2 * C ^ 2) * (1 + ‖g‖ ^ 4) := by ring

/-- Global Lebesgue integrability of the matrix-weighted Dirichlet energy for `C^1` fields. -/
theorem integrable_dirichlet_regMatrixWeight {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁)
    (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K) {N : ℕ} {b α r : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} (hf_diff : ContDiff ℝ 1 f)
    (hgrad_bd : ∃ C : ℝ, ∀ g i, ‖fderiv ℝ f g (EuclideanSpace.single i 1)‖ ≤ C * (1 + ‖g‖)) :
    Integrable (fun g ↦ ∑ i : Fin n, fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
      (regMatrixWeight a β b₁ γ K N b α r A s g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))
      volume := by
  obtain ⟨C, hC⟩ := hgrad_bd
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_quadForm_regMatrixWeight hb₁ hb₂ hγ
    hβ hK hb hα hA_herm hq0 hq1 hcontain hγ_conf
    ((ContinuousLinearMap.apply ℝ (Fin d → ℝ) (EuclideanSpace.single i 1)).continuous.comp
      (hf_diff.continuous_fderiv one_ne_zero)) (C_sq := 4 * C ^ 2) fun g ↦ ?_
  calc ‖fderiv ℝ f g (EuclideanSpace.single i 1)‖ ^ 2
      ≤ (C * (1 + ‖g‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC g i) 2
    _ = C ^ 2 * (1 + ‖g‖) ^ 2 := mul_pow _ _ 2
    _ ≤ C ^ 2 * (4 * (1 + ‖g‖ ^ 4)) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (1 - ‖g‖), sq_nonneg (1 - ‖g‖ ^ 2)]) (sq_nonneg C)
    _ = (4 * C ^ 2) * (1 + ‖g‖ ^ 4) := by ring

/-! ### Section 3: Taylor Gradient, Second Partials, and Curvature Block Decomposition -/

/-- Taylor gradient matrix $P(Y) = 2 b Y + \alpha \sum_{k=2}^N 2 Y^{2k-1}$. -/
def taylorGradMatrix (N : ℕ) (b α : ℝ) {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 * b) • Y + α • ∑ k ∈ Finset.Icc 2 N, (2 : ℝ) • Y ^ (2 * k - 1)

/-- Definitional equation for `Papers.«arxiv-2609.16100».taylorGradMatrix`. -/
theorem taylorGradMatrix_def (N : ℕ) (b α : ℝ) {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) :
    taylorGradMatrix N b α Y =
      (2 * b) • Y + α • ∑ k ∈ Finset.Icc 2 N, (2 : ℝ) • Y ^ (2 * k - 1) := by
  rw [taylorGradMatrix]

/-- Symmetry (`IsHermitian`) of `taylorGradMatrix N b α Y` when `Y` is symmetric. -/
theorem isHermitian_taylorGradMatrix (N : ℕ) (b α : ℝ) {d : ℕ}
    {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian) :
    (taylorGradMatrix N b α Y).IsHermitian := by
  simp only [taylorGradMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_pow, star_trivial,
    hY.eq]

/-- Operator-norm bound on `taylorGradMatrix N b α Y` for `‖Y‖ ≤ M`. -/
theorem norm_taylorGradMatrix_le {N : ℕ} {b α : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α) {d : ℕ}
    {Y : Matrix (Fin d) (Fin d) ℝ} {M : ℝ} (hYM : ‖Y‖ ≤ M) :
    ‖taylorGradMatrix N b α Y‖ ≤ 2 * b * M + α * ∑ k ∈ Finset.Icc 2 N, 2 * M ^ (2 * k - 1) := by
  rw [taylorGradMatrix_def]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hYM (by positivity)
  · rw [norm_smul, Real.norm_of_nonneg hα]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)) hα
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hk1 : 1 ≤ 2 * k - 1 := by
      have hk2 := (Finset.mem_Icc.mp hk).1
      omega
    exact mul_le_mul_of_nonneg_left
      ((norm_pow_le' Y hk1).trans (pow_le_pow_left₀ (norm_nonneg Y) hYM _)) (by norm_num)

/-- Evaluation swap for second Fréchet derivatives `fderiv ℝ (fderiv ℝ f) g u v`. -/
theorem snd_fderiv_apply {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : ContDiff ℝ ⊤ f) (g u v : X) :
    fderiv ℝ (fderiv ℝ f) g u v = fderiv ℝ (fun y ↦ fderiv ℝ f y v) g u :=
  congr_arg (· u) ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp g
    ((hf.fderiv_right (m := 1) le_top).differentiable_one g).hasFDerivAt).fderiv.symm

private lemma hasFDerivAt_matMul {n d : ℕ} {f h : Euc n → Mat d} {f' h' : Euc n →L[ℝ] Mat d}
    {g : Euc n} (hf : HasFDerivAt f f' g) (hh : HasFDerivAt h h' g) :
    HasFDerivAt (fun y ↦ f y * h y) ((ContinuousLinearMap.mul ℝ (Mat d) (f g)).comp h' +
      ((ContinuousLinearMap.mul ℝ (Mat d)).flip (h g)).comp f') g :=
  (hf.mul' hh).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul])

private lemma secondPartial_linear {n : ℕ} (c₁ c₂ : ℝ) {f₁ f₂ : Euc n → ℝ}
    (hf₁ : ContDiff ℝ ⊤ f₁) (hf₂ : ContDiff ℝ ⊤ f₂) (g : Euc n) (i j : Fin n) :
    hessAt (fun y ↦ c₁ * f₁ y + c₂ * f₂ y) g i j = c₁ * hessAt f₁ g i j + c₂ * hessAt f₂ g i j :=
  congr_arg (fun φ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ ↦ φ (eVec i) (eVec j))
    (((((hf₁.fderiv_right (m := 1) le_top).differentiable_one g).hasFDerivAt.const_smul c₁).add
      (((hf₂.fderiv_right (m := 1) le_top).differentiable_one
        g).hasFDerivAt.const_smul c₂)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      ((((hf₁.of_le le_top).differentiable_one y).hasFDerivAt.const_mul c₁).add
        (((hf₂.of_le le_top).differentiable_one y).hasFDerivAt.const_mul c₂)).fderiv)).fderiv

private lemma regPotential_snd_partial (a β K : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Mat d) (s : ℝ) (g : Euc n) (i j : Fin n) :
    hessAt (regPotential a β K N b α r A s) g i j = (if i = j then (1 : ℝ) else 0) +
      hessAt (qFn N b α r A s) g i j +
        K * hessAt (fun y ↦ analyticConvexRamp a β (qFn N b α r A s y)) g i j := by
  let q := qFn N b α r A s
  have hq_cd := contDiff_taylor_comp N b α r A s
  have hn_cd : ContDiff ℝ ⊤ (fun y : Euc n ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hramp_cd : ContDiff ℝ ⊤ (fun y ↦ analyticConvexRamp a β (q y)) :=
    (contDiff_analyticConvexRamp a β).comp hq_cd
  have hlin_cd : ContDiff ℝ ⊤ (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + q y) := hn_cd.add hq_cd
  have h1 : regPotential a β K N b α r A s =
      fun y ↦ (1 : ℝ) * ((1 / 2 : ℝ) * ‖y‖ ^ 2 + q y) + K * analyticConvexRamp a β (q y) :=
    funext fun y ↦ by rw [regPotential_def, one_mul]
  have h2 : (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + q y) =
      fun y ↦ (1 : ℝ) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + (1 : ℝ) * q y :=
    funext fun y ↦ by simp
  rw [h1, secondPartial_linear 1 K hlin_cd hramp_cd, one_mul, h2,
    secondPartial_linear 1 1 hn_cd hq_cd, one_mul, one_mul]
  congr 2
  have hn1 : ∀ y : Euc n, fderiv ℝ (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y (eVec j) =
      inner ℝ y (eVec j) := fun y ↦ by
    rw [((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply]; ring
  rw [hessAt, snd_fderiv_apply hn_cd, ((by simpa [EuclideanSpace.inner_single_right] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := g) :
    HasFDerivAt (fun y : Euc n ↦ inner ℝ y (eVec j)) _ g).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hn1)).fderiv]; simp [PiLp.single_apply, @eq_comm _ j i]

private def traceCLM (d : ℕ) : Mat d →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap (Fin d) ℝ ℝ,
    cont := LinearMap.continuous_of_finiteDimensional _ }

@[simp]
private lemma traceCLM_apply {d : ℕ} (M : Mat d) : traceCLM d M = M.trace := rfl

/-- First partial Fréchet derivative of
`g ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A g)`. -/
theorem fderiv_taylorBarrierPotential_eq {N : ℕ} (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)) g
        (EuclideanSpace.single k 1) =
      (taylorGradMatrix N b α (s • rescaledMatrix r A g) * ((s / r) • A k)).trace := by
  let L := rescaledCLM r A s
  let mulSand (P Q : Mat d) : Mat d →L[ℝ] Mat d :=
    ((ContinuousLinearMap.mul ℝ (Mat d)).flip Q).comp (ContinuousLinearMap.mul ℝ (Mat d) P)
  have hpow : ∀ m : ℕ, HasFDerivAt (fun z ↦ L z ^ m)
      (∑ p ∈ Finset.range m, (mulSand (L g ^ p) (L g ^ (m - 1 - p))).comp L) g := fun m ↦ by
    induction m with
    | zero => simpa using hasFDerivAt_const (1 : Mat d) g
    | succ m ihm =>
      have hm := hasFDerivAt_matMul ihm L.hasFDerivAt; simp_rw [pow_succ] at hm ⊢
      refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
        FunLike.coe_sum, Finset.sum_apply, mulSand]
      rw [Finset.sum_mul, Finset.sum_range_succ, add_comm, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, Matrix.mul_one]; congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : p < m := Finset.mem_range.mp hp
      rw [Matrix.mul_assoc, ← pow_succ, show m - 1 - p + 1 = m - p by omega]
  have htr : ∀ m : ℕ, HasFDerivAt (fun z ↦ (L z ^ m).trace)
      (m • ((traceCLM d).comp ((ContinuousLinearMap.mul ℝ (Mat d) (L g ^ (m - 1))).comp L))) g :=
    fun m ↦ ((traceCLM d).hasFDerivAt.comp g (hpow m)).congr_fderiv (ContinuousLinearMap.ext
        fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.flip_apply, nsmul_eq_mul, mulSand, traceCLM_apply, map_sum]
      rw [Finset.sum_congr rfl fun p hp ↦ by
        have hpm : p ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hp)
        rw [Matrix.trace_mul_comm (L g ^ p * L v), ← Matrix.mul_assoc (L g ^ (m - 1 - p)),
          ← pow_add, Nat.sub_add_cancel hpm], Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hsum_fd := HasFDerivAt.sum (u := Finset.Icc 2 N)
    fun j _ ↦ (htr (2 * j)).const_mul (1 / (j : ℝ))
  have hfull : HasFDerivAt (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y))
      _ g := (((htr 2).const_mul b).add (hsum_fd.const_mul α)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      simp only [taylorBarrierPotential_def, rescaledCLM_eq, L, sq, Pi.add_apply,
        Finset.sum_apply])
  have hL_single : L (EuclideanSpace.single k 1) = (s / r) • A k := rescaledCLM_single r A s k
  have hL_g : L g = s • rescaledMatrix r A g := (rescaledCLM_eq r A s g).symm
  rw [hfull.fderiv]
  simp only [add_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, nsmul_eq_mul, hL_single, hL_g, traceCLM_apply]
  rw [taylorGradMatrix_def, Matrix.add_mul, Matrix.trace_add]; congr 1
  · rw [Matrix.smul_mul (2 * b), Matrix.trace_smul, smul_eq_mul]
    simp only [Nat.reduceSub, pow_one]; ring
  · rw [Matrix.smul_mul α, Matrix.trace_smul, smul_eq_mul]; congr 1
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; push_cast; field_simp

/-- Quadratic lower bound on the Hessian of
`g ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A g)`. -/
theorem secondPartial_taylorBarrierPotential_ge {N : ℕ} {b α : ℝ} (hα : 0 ≤ α) (r : ℝ)
    {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian) (s : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) :
    2 * b * (∑ i : Fin n, ∑ j : Fin n, u i * u j * (((s / r) • A i) * ((s / r) • A j)).trace) ≤
      ∑ i : Fin n, ∑ j : Fin n, u i * u j *
        fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y))) g
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let L := rescaledCLM r A s
  let H_rem : Euc n → ℝ := fun y ↦ α * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (L y ^ (2 * k)).trace
  have hrem_cd : ContDiff ℝ ⊤ H_rem := contDiff_const.mul
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_trace_pow_comp L (2 * k)))
  have hsplit : ∀ i j, hessAt (qFn N b α r A s) g i j =
      2 * b * (((s / r) • A i) * ((s / r) • A j)).trace + hessAt H_rem g i j := fun i j ↦ by
    rw [show qFn N b α r A s = fun y ↦ b * (L y ^ 2).trace + (1 : ℝ) * H_rem y from
      funext fun y ↦ by simp only [qFn, taylorBarrierPotential_def, rescaledCLM_eq, L, sq, H_rem,
        one_mul], secondPartial_linear b 1 (contDiff_trace_pow_comp L 2) hrem_cd, one_mul]
    dsimp only [hessAt]
    rw [secondPartial_trace_sq_eq L g i j, rescaledCLM_single, rescaledCLM_single]; ring
  have hrem_nn : 0 ≤ ∑ i, ∑ j, u i * u j * hessAt H_rem g i j := by
    simp_rw [show ∀ i j, hessAt H_rem g i j =
        hessAt (fun y ↦ taylorBarrierPotential N 0 α (L y)) g i j from fun i j ↦ by
      congr 2; ext y; simp [H_rem, taylorBarrierPotential_def]]
    exact secondPartial_taylorBarrierPotential_quad_nonneg le_rfl hα L (fun i ↦ by
      rw [rescaledCLM_single]; exact herm_smul (hA i) _) g u
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 * b), ← Finset.mul_sum]
  exact le_add_of_nonneg_right hrem_nn

/-- Bakry--Émery curvature-minus-metric block decomposition for `regMatrixWeight`. -/
theorem regMatrixWeight_curvature_sub_metric {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁)
    (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    (ε : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.matrixCurvature (regMatrixWeight a β b₁ γ K N b α r A s) g -
        (1 / 2 - ε) •
          ProbabilityTheory.matrixBlockMetric (regMatrixWeight a β b₁ γ K N b α r A s) g =
      Real.exp (-regPotential a β K N b α r A s g) •
        ProbabilityTheory.matrixOfBlocks fun i j ↦
          ProbabilityTheory.matrixCurvatureBlock (regResolvent b₁ γ N b α r A s) g i j +
            ((if i = j then (1 / 2 : ℝ) + ε else 0) +
              fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α
                (s • rescaledMatrix r A y))) g (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) +
              K * fderiv ℝ (fderiv ℝ (fun y ↦ analyticConvexRamp a β
                (taylorBarrierPotential N b α (s • rescaledMatrix r A y)))) g
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
              regResolvent b₁ γ N b α r A s g := by
  have hMd : regMatrixWeight a β b₁ γ K N b α r A s =
      fun y ↦ Real.exp (-regPotential a β K N b α r A s y) • regResolvent b₁ γ N b α r A s y :=
    funext (regMatrixWeight_def a β b₁ γ K N b α r A s)
  ext p q_idx
  have hcurv := matrixCurvatureBlock_exp_neg_smul (contDiff_regPotential a β K N b α r A s)
    (contDiff_regResolvent (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf)
    (posDef_regResolvent hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g) p.1 q_idx.1
  have hsnd := regPotential_snd_partial a β K N b α r A s g p.1 q_idx.1
  dsimp only [hessAt] at hsnd
  rw [hMd]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    matrixCurvature_apply, matrixBlockMetric_apply, matrixOfBlocks_apply, hcurv, hsnd, smul_eq_mul]
  by_cases h : p.1 = q_idx.1 <;> simp only [h, ↓reduceIte] <;> ring

/-- Exact formula for `matrixCurvatureBlock (regResolvent b₁ γ N b α r A s) g i j`. -/
theorem regResolvent_curvatureBlock_eq {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    let q := fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)
    let χ := analyticCutoff b₁ γ; let Y := s • rescaledMatrix r A g
    let D := fun k ↦ (s / r) • A k; let R := regResolvent b₁ γ N b α r A s g
    let B := fun k ↦ χ (q g) • D k +
      (deriv χ (q g) * fderiv ℝ q g (EuclideanSpace.single k 1)) • Y
    let H_Y := (deriv (deriv χ) (q g) * fderiv ℝ q g (EuclideanSpace.single i 1) *
        fderiv ℝ q g (EuclideanSpace.single j 1) +
      deriv χ (q g) * fderiv ℝ (fderiv ℝ q) g (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) • Y +
      (deriv χ (q g) * fderiv ℝ q g (EuclideanSpace.single j 1)) • D i +
      (deriv χ (q g) * fderiv ℝ q g (EuclideanSpace.single i 1)) • D j
    ProbabilityTheory.matrixCurvatureBlock (regResolvent b₁ γ N b α r A s) g i j =
      -(R * B j * R * B i * R + R * H_Y * R) := by
  intro q χ Y D R B H_Y; let L := rescaledCLM r A s
  let Yf := cutoffRescaledMatrix b₁ γ N b α r A s; let Rf := regResolvent b₁ γ N b α r A s
  have hq_cd := contDiff_taylor_comp N b α r A s; have hχ_cd := contDiff_analyticCutoff b₁ γ
  have hχ'_cd : ContDiff ℝ 1 (deriv χ) := (hχ_cd.of_le le_top).deriv'
  have hYf_cd := contDiff_cutoff (b₁ := b₁) (γ := γ) N b α r A s
  have hRf_cd :=
    contDiff_regResolvent (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf
  have hYf1 : ∀ y v, fderiv ℝ Yf y v = χ (q y) • L v + (deriv χ (q y) * fderiv ℝ q y v) • L y :=
    fun y v ↦ by
      have hχq := (hχ_cd.differentiable (by simp) (q y)).hasDerivAt.comp_hasFDerivAt y
        (hq_cd.differentiable (by simp) y).hasFDerivAt
      rw [(hχq.smul L.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [Yf, cutoffRescaledMatrix_def, q, L, rescaledCLM_eq]) |>.fderiv]
      dsimp only [q, χ]
      simp [ContinuousLinearMap.smulRight_apply]
  have hRf1 : ∀ y v, fderiv ℝ Rf y v = Rf y * fderiv ℝ Yf y v * Rf y := fun y v ↦ by
    have hunit :=
      regResolvent_isUnit (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf y
    have hring : HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ (Mat d) (↑(hunit.unit)⁻¹) (↑(hunit.unit)⁻¹))
        (1 - Yf y) := by simpa [hunit.unit_spec] using hasFDerivAt_ringInverse (𝕜 := ℝ) hunit.unit
    have hcomp : HasFDerivAt Rf _ y := (hring.comp y
      ((hYf_cd.differentiable (by simp) y).hasFDerivAt.const_sub 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Function.comp_apply, Rf, regResolvent_def, Matrix.nonsing_inv_eq_ringInverse])
    have huinv : (↑(hunit.unit)⁻¹ : Mat d) = Rf y := by
      dsimp only [Rf]
      rw [← Ring.inverse_unit, hunit.unit_spec, regResolvent_def,
        ← Matrix.nonsing_inv_eq_ringInverse]
    rw [hcomp.fderiv]
    simp [huinv, ContinuousLinearMap.mulLeftRight_apply]
    dsimp only [Yf]
  have h1_hd := ((hχ_cd.differentiable (by simp) (q g)).hasDerivAt.comp_hasFDerivAt g
    (hq_cd.differentiable (by simp) g).hasFDerivAt).smul_const (L (eVec j))
  have hχ'_hd := (hχ'_cd.differentiable one_ne_zero (q g)).hasDerivAt.comp_hasFDerivAt g
    (hq_cd.differentiable (by simp) g).hasFDerivAt
  have hqej_hd := (ContinuousLinearMap.apply ℝ ℝ (eVec j)).hasFDerivAt.comp g
    ((hq_cd.fderiv_right (m := 1) le_top).differentiable_one g).hasFDerivAt
  have hBj_hd : HasFDerivAt (fun y ↦ fderiv ℝ Yf y (eVec j)) _ g :=
    (h1_hd.add ((hχ'_hd.mul hqej_hd).smul L.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simpa [q, χ] using hYf1 y (eVec j))
  have hRf_hd := (hRf_cd.differentiable (by simp) g).hasFDerivAt
  have hmul1 := hasFDerivAt_matMul hRf_hd hBj_hd.differentiableAt.hasFDerivAt
  have hmul2 := hasFDerivAt_matMul hmul1 hRf_hd
  have hBi_eq : fderiv ℝ Yf g (eVec i) = B i := by rw [hYf1, rescaledCLM_single, ← rescaledCLM_eq]
  have hBj_eq : fderiv ℝ Yf g (eVec j) = B j := by rw [hYf1, rescaledCLM_single, ← rescaledCLM_eq]
  have hHY_eq : fderiv ℝ (fun y ↦ fderiv ℝ Yf y (eVec j)) g (eVec i) = H_Y := by
    rw [hBj_hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Function.comp_apply,
      Pi.mul_apply, smul_eq_mul]
    rw [rescaledCLM_single, rescaledCLM_single, ← rescaledCLM_eq]
    ext a_idx b_idx
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, H_Y, Y, D, q, χ, eVec]
    ring
  have hp2 : secondPartialDerivMatrix Rf i j g =
      R * B i * R * B j * R + R * H_Y * R + R * B j * R * B i * R := by
    rw [secondPartialDerivMatrix_def, snd_fderiv_apply hRf_cd g (eVec i) (eVec j),
      (hmul2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        hRf1 y (eVec j))).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, hRf1, hBi_eq,
      hBj_eq, hHY_eq, Matrix.add_mul, R, Rf]; simp only [Matrix.mul_assoc]; abel
  have hR_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr
    (posDef_regResolvent hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g).det_pos.ne')
  rw [matrixCurvatureBlock_def, partialDerivMatrix_def, partialDerivMatrix_def, hRf1, hRf1,
    hBi_eq, hBj_eq, hp2, show (R * B i * R) * R⁻¹ * (R * B j * R) = R * B i * R * B j * R by
      rw [Matrix.mul_assoc (R * B i) R R⁻¹, hR_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]]
  abel

end Papers.arxiv_2609_16100
