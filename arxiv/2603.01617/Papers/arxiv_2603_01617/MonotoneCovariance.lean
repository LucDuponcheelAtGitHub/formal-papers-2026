module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmarco Del Sarto, Franco Flandoli, Marta
   Lenzi, "A Multiplicative-Noise Mechanism for Variability Amplification under Radiative
   Forcing in an Arctic Energy-Balance Model", arXiv:2603.01617 (v1),
   https://arxiv.org/abs/2603.01617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01617.EllipticAndGrid
public import Papers.arxiv_2603_01617.MMatrixAndLyapunov
public import Papers.arxiv_2603_01617.ZeroDimEBM

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Stationary Covariance Monotonicity and Counterexample with Negative Correlations

This module formalizes the remainder of Section 2 (`main8.tex:1601-1968`) of Del Sarto,
Flandoli, and Lenzi (`arXiv:2603.01617v1`) under standard Lean axioms:

1. **Stationary covariance & Corollary 2.6 (`\label{cor: non negative  minus inverse K}`)**:
   definition of the stationary covariance matrix `Γ_∞ = mat((-K)⁻¹ F)`, open rectangular domain
   `rectDomain Lx Ly = (0, Lx) × (0, Ly)`, sampled grid coefficients `b^λ`, `d^λ`, `f^λ`
   (`\label{eq:coeffs-sampled}`), convergence `lim_{t → ∞} Γ_t = Γ_∞`, M-matrix nonnegativity
   `(-K)⁻¹ ≥ 0`, and entrywise nonnegativity of `Γ_∞` when `f ≥ 0`.
2. **Elliptic sensitivity & Proposition 2.7 (`\label{prop:monotone-covariance}`) / Corollary 2.8**:
   differentiation of the Dirichlet elliptic
   equilibrium PDE `\label{eq: elliptic equilibrium dirichlet}` with respect to `λ` yielding
   `∂_λ T^{*,λ} > 0` in `D`, symmetry and positive definiteness of `-K`, strict entrywise
   positivity `(-K)⁻¹ > 0` on 2D rectangular grids (both `1 × 1` and multi-node grids via
   irreducible M-matrix theory), strict entrywise increase `∂_λ (Γ_∞^λ)_{ij} > 0` for all
   `i, j`, strict monotonicity of `Var_sp(Γ_∞^λ) = Tr(Γ_∞^λ)`, and an explicit 2D joint
   non-vacuity witness on the unit disk.
3. **Counterexample with negative spatial correlations (Example 2.10, `main8.tex:1854-1968`)**:
   explicit `2 × 2` additive-noise system with off-diagonal covariance `C_{12} = -c < 0`, eigenbasis
   diagonalisation of `M`, Lyapunov equation `M Γ_∞^λ + Γ_∞^λ M + S^λ = 0`, closed-form trace
   `Tr(Γ_∞^λ) = (λ² - 2 c s λ + 1) / (2 (1 - s²))`, and strict decrease
   `∂_λ Tr(Γ_∞^λ) = (λ - c s) / (1 - s²) < 0` for `0 ≤ λ < c s`.

## Main declarations

* `Papers.arxiv_2603_01617.stationaryCovariance`,
  `Papers.arxiv_2603_01617.stationaryCovariance_vec`,
  `Papers.arxiv_2603_01617.stationaryCovariance_tendsto_and_nonneg`,
  `Papers.arxiv_2603_01617.stationaryCovariance_isEntrywiseNonneg`
* `Papers.arxiv_2603_01617.rectDomain`,
  `Papers.arxiv_2603_01617.isOpen_rectDomain`,
  `Papers.arxiv_2603_01617.isCompact_closure_rectDomain`,
  `Papers.arxiv_2603_01617.rectGridPoint_mem_rectDomain`
* `Papers.arxiv_2603_01617.sampledDriftDiag`,
  `Papers.arxiv_2603_01617.sampledNoiseSlope`,
  `Papers.arxiv_2603_01617.sampledNoiseConst`,
  `Papers.arxiv_2603_01617.semiDiscreteDriftMatrix`
* `Papers.arxiv_2603_01617.ellipticEquilibrium_hasDerivAt_pde`,
  `Papers.arxiv_2603_01617.isSymm_lyapunovOperator_of_discreteDirichletLaplacian`,
  `Papers.arxiv_2603_01617.posDef_neg_lyapunovOperator_of_dotProduct_neg`,
  `Papers.arxiv_2603_01617.inv_neg_lyapunovOperator_pos_of_discreteDirichletLaplacian`
* `Papers.arxiv_2603_01617.hasDerivAt_stationaryCovariance_of_equilibrium`,
  `Papers.arxiv_2603_01617.deriv_stationaryCovariance_pos_of_equilibrium`,
  `Papers.arxiv_2603_01617.deriv_stationaryCovariance_pos_rectDomain`,
  `Papers.arxiv_2603_01617.deriv_spatialVariance_stationaryCovariance_pos_of_equilibrium`,
  `Papers.arxiv_2603_01617.strictMonoOn_spatialVariance_stationaryCovariance`,
  `Papers.arxiv_2603_01617.exists_nontrivial_monotone_covariance`
* `Papers.arxiv_2603_01617.negCorrDriftMatrix`,
  `Papers.arxiv_2603_01617.negCorrCovMatrix`,
  `Papers.arxiv_2603_01617.negCorrNoiseFactor`,
  `Papers.arxiv_2603_01617.negCorrForcing`,
  `Papers.arxiv_2603_01617.negCorrEigenMatrix`,
  `Papers.arxiv_2603_01617.spatialVariance_stationaryCovariance_negCorr_eq`,
  `Papers.arxiv_2603_01617.deriv_spatialVariance_stationaryCovariance_negCorr_neg`,
  `Papers.arxiv_2603_01617.exists_negCorr_spatialVariance_decreasing`

## Source correspondence

Specification file: `main8.tex` (`arXiv:2603.01617v1`):
Corollary 2.6 (`\label{cor: non negative  minus inverse K}`), `\label{subsec: monotone covariance}`,
`\label{eq:coeffs-sampled}`, Proposition 2.7 (`\label{prop:monotone-covariance}`),
Corollary 2.8, and Example 2.10 at `main8.tex:1854-1968`.
-/

public section

noncomputable section

open scoped Matrix Kronecker NNReal ENNReal Topology InnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2603_01617

/-! ### 1. Stationary Covariance, Rectangular Domain, and Sampled Grid Coefficients -/

section StationaryCovarianceAndGrid

/-- Stationary covariance matrix `Γ_∞` defined by unvectorising `(-K)⁻¹ F`, where
`K = lyapunovOperator τ M D C` and `F = lyapunovForcing τ C f` (`main8.tex:1607,1678`). -/
@[expose] def stationaryCovariance {d : ℕ} (τ : ℝ) (M D C : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ((-lyapunovOperator τ M D C)⁻¹ *ᵥ lyapunovForcing τ C f) (j, i)

/-- Definitional unfolding of `stationaryCovariance`. -/
theorem stationaryCovariance_def {d : ℕ} (τ : ℝ) (M D C : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) :
    stationaryCovariance τ M D C f =
      Matrix.of fun i j ↦ ((-lyapunovOperator τ M D C)⁻¹ *ᵥ lyapunovForcing τ C f) (j, i) :=
  rfl

/-- Entrywise evaluation of `stationaryCovariance`. -/
@[simp]
theorem stationaryCovariance_apply {d : ℕ} (τ : ℝ) (M D C : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) (i j : Fin d) :
    stationaryCovariance τ M D C f i j =
      ((-lyapunovOperator τ M D C)⁻¹ *ᵥ lyapunovForcing τ C f) (j, i) :=
  rfl

/-- Column-stacking vectorisation of `stationaryCovariance` equals `(-K)⁻¹ F`. -/
@[simp]
theorem stationaryCovariance_vec {d : ℕ} (τ : ℝ) (M D C : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) :
    (stationaryCovariance τ M D C f).vec =
      (-lyapunovOperator τ M D C)⁻¹ *ᵥ lyapunovForcing τ C f := by
  ext ⟨j, i⟩; rfl

/-- When `-K` is positive definite, `q_∞ = vec(Γ_∞)` solves `K q_∞ + F = 0`. -/
theorem lyapunovOperator_mulVec_stationaryCovariance_vec_add {d : ℕ} {τ : ℝ}
    {M D C : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ}
    (hK : (-lyapunovOperator τ M D C).PosDef) :
    lyapunovOperator τ M D C *ᵥ (stationaryCovariance τ M D C f).vec +
      lyapunovForcing τ C f = 0 := by
  have hunit : IsUnit (-lyapunovOperator τ M D C).det :=
    isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  rw [stationaryCovariance_vec]
  calc lyapunovOperator τ M D C *ᵥ
        ((-lyapunovOperator τ M D C)⁻¹ *ᵥ lyapunovForcing τ C f) +
        lyapunovForcing τ C f
      = -(((-lyapunovOperator τ M D C) *
          (-lyapunovOperator τ M D C)⁻¹) *ᵥ lyapunovForcing τ C f) +
        lyapunovForcing τ C f := by
        rw [Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, neg_mul, neg_neg]
    _ = 0 := by
        rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, neg_add_cancel]

/-- **Corollary 2.6 (`\label{cor: non negative  minus inverse K}`, `main8.tex:1601-1611`)**:
when `-M` is a Z-matrix, `D` is diagonal, `0 ≤ τ`, `C = L * Lᵀ`, `-K` is positive definite, and `Y`
solves the semi-discrete anomaly SDE with `y₀ = 0`, the time-dependent covariance `Γ_t` converges
to `stationaryCovariance τ M D C f`, `-K` is a nonsingular M-matrix, and `(-K)⁻¹ ≥ 0`
component-wise. -/
theorem stationaryCovariance_tendsto_and_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ} (hτ : 0 ≤ τ)
    {M L : Matrix (Fin d) (Fin d) ℝ} (d_vec : Fin d → ℝ)
    (hMZ : (-M).IsZMatrix)
    (hK : (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ)).PosDef)
    {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M (Matrix.diagonal d_vec) L f 0 Y) :
    Tendsto (fun t : ℝ ↦ covarianceMatrix P Y t.toNNReal) atTop
        (nhds (stationaryCovariance τ M (Matrix.diagonal d_vec) (L * Lᵀ) f)) ∧
      (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ)).IsNonsingularMMatrix ∧
      (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ))⁻¹.IsEntrywiseNonneg := by
  obtain ⟨Γ_inf, hvec, ht⟩ := tendsto_covarianceMatrix hW hc hτ hsol hK
  have hΓ_eq : Γ_inf = stationaryCovariance τ M (Matrix.diagonal d_vec) (L * Lᵀ) f := by
    ext i j; exact congrFun hvec (j, i)
  exact ⟨hΓ_eq ▸ ht, isNonsingularMMatrix_neg_lyapunovOperator d_vec hMZ hK,
    inv_neg_lyapunovOperator_isEntrywiseNonneg d_vec hMZ hK⟩

/-- Entrywise nonnegativity of `stationaryCovariance τ M (Matrix.diagonal d_vec) C f` whenever
`0 ≤ τ`, `-M` is a Z-matrix, `C` is entrywise nonnegative, `-K` is positive definite, and `f` is
component-wise nonnegative (as holds for `f = β(T^*) > 0`). -/
theorem stationaryCovariance_isEntrywiseNonneg {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {M C : Matrix (Fin d) (Fin d) ℝ} (d_vec : Fin d → ℝ)
    (hMZ : (-M).IsZMatrix) (hC : C.IsEntrywiseNonneg)
    (hK : (-lyapunovOperator τ M (Matrix.diagonal d_vec) C).PosDef)
    {f : Fin d → ℝ} (hf : ∀ i : Fin d, 0 ≤ f i) :
    (stationaryCovariance τ M (Matrix.diagonal d_vec) C f).IsEntrywiseNonneg := by
  have hinv := inv_neg_lyapunovOperator_isEntrywiseNonneg (τ := τ) (C := C) d_vec hMZ hK
  rw [Matrix.isEntrywiseNonneg_iff]
  intro i j
  simp only [stationaryCovariance_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun kl _ ↦ mul_nonneg (hinv.apply (j, i) kl) ?_
  simp only [lyapunovForcing_apply]
  exact mul_nonneg hτ (mul_nonneg (hC.apply kl.2 kl.1) (mul_nonneg (hf kl.2) (hf kl.1)))

/-- Open rectangular spatial domain `D = (0, Lx) × (0, Ly) ⊂ ℝ²` (`main8.tex:1278`). -/
@[expose] def rectDomain (Lx Ly : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo 0 Lx ∧ x 1 ∈ Set.Ioo 0 Ly}

/-- Definitional unfolding of `rectDomain`. -/
theorem rectDomain_def (Lx Ly : ℝ) :
    rectDomain Lx Ly = {x | x 0 ∈ Set.Ioo 0 Lx ∧ x 1 ∈ Set.Ioo 0 Ly} := rfl

/-- Membership characterization for `rectDomain`. -/
@[simp]
theorem mem_rectDomain_iff (Lx Ly : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectDomain Lx Ly ↔ x 0 ∈ Set.Ioo 0 Lx ∧ x 1 ∈ Set.Ioo 0 Ly := Iff.rfl

/-- `rectDomain Lx Ly` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_rectDomain (Lx Ly : ℝ) : IsOpen (rectDomain Lx Ly) := by
  have heq : rectDomain Lx Ly =
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Ioo 0 Lx) ∩
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Ioo 0 Ly) := by ext x; rfl
  rw [heq]
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

private lemma euclideanSpace_fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

/-- `closure (rectDomain Lx Ly)` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_closure_rectDomain (Lx Ly : ℝ) : IsCompact (closure (rectDomain Lx Ly)) := by
  let R : ℝ := max (Lx + Ly) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsub : rectDomain Lx Ly ⊆ Metric.closedBall 0 R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0 : 0 < x 0 ∧ x 0 < Lx := hx.1
    have hx1 : 0 < x 1 ∧ x 1 < Ly := hx.2
    have hleR : x 0 + x 1 ≤ R := (add_le_add hx0.2.le hx1.2.le).trans (le_max_left _ _)
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by rw [euclideanSpace_fin2_norm_sq]; nlinarith [hx0.1, hx1.1]
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset
    isClosed_closure (closure_minimal hsub Metric.isClosed_closedBall)

/-- Every interior grid point `rectGridPoint Lx Ly Nx Ny ij` belongs to `rectDomain Lx Ly`. -/
theorem rectGridPoint_mem_rectDomain {Lx Ly : ℝ} {Nx Ny : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (ij : Fin (Nx - 1) × Fin (Ny - 1)) :
    rectGridPoint Lx Ly Nx Ny ij ∈ rectDomain Lx Ly :=
  rectGridPoint_mem_Ioo hLx hLy hNx hNy ij

/-- Sampled deterministic damping rates `b_m = r₁ - Q(z_m) β'(T^*(z_m))` at the row-major
interior grid nodes `z_m` (`\label{eq:coeffs-sampled}`, `main8.tex:1661-1662`). -/
@[expose] def sampledDriftDiag (Lx Ly : ℝ) (Nx Ny : ℕ)
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (r₁ βmin βmax Tl Tu : ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) : Fin ((Nx - 1) * (Ny - 1)) → ℝ :=
  fun m ↦
    let z := rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m)
    linearDriftRate (Q z) r₁ βmin βmax Tl Tu (Tstar z)

/-- Sampled multiplicative-noise slopes `d_m = β'(T^*(z_m))` at the row-major interior grid nodes
`z_m` (`\label{eq:coeffs-sampled}`, `main8.tex:1664`). -/
@[expose] def sampledNoiseSlope (Lx Ly : ℝ) (Nx Ny : ℕ)
    (βmin βmax Tl Tu : ℝ) (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Fin ((Nx - 1) * (Ny - 1)) → ℝ :=
  fun m ↦
    let z := rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m)
    linearNoiseSlope βmin βmax Tl Tu (Tstar z)

/-- Sampled additive-noise amplitudes `f_m = β(T^*(z_m))` at the row-major interior grid nodes
`z_m` (`\label{eq:coeffs-sampled}`, `main8.tex:1666`). -/
@[expose] def sampledNoiseConst (Lx Ly : ℝ) (Nx Ny : ℕ)
    (βmin βmax Tl Tu : ℝ) (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Fin ((Nx - 1) * (Ny - 1)) → ℝ :=
  fun m ↦
    let z := rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m)
    linearNoiseConst βmin βmax Tl Tu (Tstar z)

/-- Semi-discrete drift matrix `M = A_Δ - diag(b)` (`main8.tex:1652`). -/
@[expose] def semiDiscreteDriftMatrix (Lx Ly : ℝ) (Nx Ny : ℕ)
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (r₁ βmin βmax Tl Tu : ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ :=
  discreteDirichletLaplacian Lx Ly Nx Ny -
    Matrix.diagonal (sampledDriftDiag Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar)

/-- Definitional unfolding of `sampledDriftDiag`. -/
theorem sampledDriftDiag_def (Lx Ly : ℝ) (Nx Ny : ℕ)
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (r₁ βmin βmax Tl Tu : ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sampledDriftDiag Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar =
      fun m ↦
        let z := rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m)
        linearDriftRate (Q z) r₁ βmin βmax Tl Tu (Tstar z) := rfl

/-- Pointwise evaluation of `sampledDriftDiag`. -/
@[simp]
theorem sampledDriftDiag_apply (Lx Ly : ℝ) (Nx Ny : ℕ)
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (r₁ βmin βmax Tl Tu : ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) (m : Fin ((Nx - 1) * (Ny - 1))) :
    sampledDriftDiag Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar m =
      linearDriftRate (Q (rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m)))
        r₁ βmin βmax Tl Tu (Tstar (rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m))) :=
  rfl

/-- Definitional unfolding of `sampledNoiseSlope`. -/
theorem sampledNoiseSlope_def (Lx Ly : ℝ) (Nx Ny : ℕ)
    (βmin βmax Tl Tu : ℝ) (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu Tstar =
      fun m ↦
        let z := rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m)
        linearNoiseSlope βmin βmax Tl Tu (Tstar z) := rfl

/-- Pointwise evaluation of `sampledNoiseSlope`. -/
@[simp]
theorem sampledNoiseSlope_apply (Lx Ly : ℝ) (Nx Ny : ℕ)
    (βmin βmax Tl Tu : ℝ) (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (m : Fin ((Nx - 1) * (Ny - 1))) :
    sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu Tstar m =
      linearNoiseSlope βmin βmax Tl Tu
        (Tstar (rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m))) := rfl

/-- Definitional unfolding of `sampledNoiseConst`. -/
theorem sampledNoiseConst_def (Lx Ly : ℝ) (Nx Ny : ℕ)
    (βmin βmax Tl Tu : ℝ) (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu Tstar =
      fun m ↦
        let z := rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m)
        linearNoiseConst βmin βmax Tl Tu (Tstar z) := rfl

/-- Pointwise evaluation of `sampledNoiseConst`. -/
@[simp]
theorem sampledNoiseConst_apply (Lx Ly : ℝ) (Nx Ny : ℕ)
    (βmin βmax Tl Tu : ℝ) (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ)
    (m : Fin ((Nx - 1) * (Ny - 1))) :
    sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu Tstar m =
      linearNoiseConst βmin βmax Tl Tu
        (Tstar (rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m))) := rfl

/-- Definitional unfolding of `semiDiscreteDriftMatrix`. -/
theorem semiDiscreteDriftMatrix_def (Lx Ly : ℝ) (Nx Ny : ℕ)
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (r₁ βmin βmax Tl Tu : ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar =
      discreteDirichletLaplacian Lx Ly Nx Ny -
        Matrix.diagonal (sampledDriftDiag Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar) := rfl

end StationaryCovarianceAndGrid

/-! ### 2. Elliptic Sensitivity, Proposition 2.7, and Corollary 2.8 -/

section MonotoneCovariance

/-- **Step 1 of Proposition 2.7 (`main8.tex:1733-1751`)**: differentiating the elliptic Dirichlet
equilibrium PDE `\label{eq: elliptic equilibrium dirichlet}` with respect to radiative forcing `λ`
in the ice-sensitive regime `T^{*,λ}(x) ∈ (T_l, T_u)` yields `-Δ u + (r₁ - Q(x) s) u = 1` in `D`
with `u = 0` on `frontier D`, and hence `u(x) > 0` for all `x ∈ D` under coercivity. -/
theorem ellipticEquilibrium_hasDerivAt_pde
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_compact : IsCompact (closure D))
    {Q θ : EuclideanSpace ℝ (Fin 2) → ℝ} {r₀ r₁ βmin βmax Tl Tu lam : ℝ}
    {Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpde_ev : ∀ᶠ lam' in nhds lam, ∀ x ∈ D,
      euclideanLaplacian (Tstar lam') x +
        Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
        emittedRadiation r₀ r₁ (Tstar lam' x) = 0)
    (hbdry_ev : ∀ᶠ lam' in nhds lam, ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ)
    (hmem : ∀ x ∈ D, Tstar lam x ∈ Set.Ioo Tl Tu)
    (hT_deriv : ∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) lam)
    (hlap_deriv : ∀ x ∈ D,
      HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x) (euclideanLaplacian u x) lam)
    (hu_cont : ContinuousOn u (closure D))
    (hu_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hcoerc : ∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu) :
    (∀ x ∈ D,
        -euclideanLaplacian u x +
          (r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu) * u x = 1) ∧
      (∀ ξ ∈ frontier D, u ξ = 0) ∧
      (∀ x ∈ D, 0 < u x) := by
  have hu_bdry : ∀ ξ ∈ frontier D, u ξ = 0 := fun ξ hξ ↦
    (hT_deriv ξ (frontier_subset_closure hξ)).unique
      ((hasDerivAt_const lam (θ ξ)).congr_of_eventuallyEq
        (hbdry_ev.mono fun lam' h ↦ h ξ hξ))
  have hpde_u : ∀ x ∈ D,
      -euclideanLaplacian u x +
        (r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu) * u x = 1 := by
    intro x hx
    have hx_mem := hmem x hx
    have hβ_deriv : HasDerivAt (coAlbedo βmin βmax Tl Tu)
        (coAlbedoSlope βmin βmax Tl Tu) (Tstar lam x) := by
      simpa [coAlbedoDeriv_of_mem_Ioo hx_mem.1 hx_mem.2] using
        hasDerivAt_coAlbedo_of_mem_Ioo (βmin := βmin) (βmax := βmax) hx_mem.1 hx_mem.2
    have hT_x : HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) lam :=
      hT_deriv x (subset_closure hx)
    have hcomp : HasDerivAt (fun lam' ↦ coAlbedo βmin βmax Tl Tu (Tstar lam' x))
        (coAlbedoSlope βmin βmax Tl Tu * u x) lam := by
      simpa [Function.comp_def] using hβ_deriv.comp lam hT_x
    have hQ := hcomp.const_mul (Q x)
    have hem : HasDerivAt (fun lam' ↦ emittedRadiation r₀ r₁ (Tstar lam' x))
        (r₁ * u x) lam := by
      simpa [emittedRadiation_def] using
        ((hT_deriv x (subset_closure hx)).const_mul r₁).const_add r₀
    have hsum := (((hlap_deriv x hx).add hQ).add (hasDerivAt_id lam)).sub hem
    have hzero : HasDerivAt
        (fun lam' ↦ euclideanLaplacian (Tstar lam') x +
          Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
          emittedRadiation r₀ r₁ (Tstar lam' x)) 0 lam :=
      (hasDerivAt_const lam 0).congr_of_eventuallyEq (hpde_ev.mono fun lam' h ↦ h x hx)
    have heq := hsum.unique hzero
    linarith
  exact ⟨hpde_u, hu_bdry,
    elliptic_sens_pos_of_coercive hD_open hD_compact hu_cont hu_smooth hu_bdry hpde_u hcoerc⟩

/-- Symmetry of `lyapunovOperator τ M (Matrix.diagonal d_vec) C` whenever `M` is symmetric. -/
theorem isSymm_lyapunovOperator_of_isSymm {d : ℕ} (τ : ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (d_vec : Fin d → ℝ) (C : Matrix (Fin d) (Fin d) ℝ) :
    (lyapunovOperator τ M (Matrix.diagonal d_vec) C).IsSymm := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [lyapunovOperator_def, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.kroneckerSum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
    Matrix.diagonal_apply, Matrix.kronecker_apply]
  have h1 : M j₁ i₁ = M i₁ j₁ := congrFun (congrFun hM i₁) j₁
  have h2 : M j₂ i₂ = M i₂ j₂ := congrFun (congrFun hM i₂) j₂
  by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂ <;>
    simp [hi, hj, h1, h2, eq_comm]

/-- Symmetry of `lyapunovOperator` when
`M = discreteDirichletLaplacian Lx Ly Nx Ny - diagonal b_vec` and `D = Matrix.diagonal d_vec`. -/
theorem isSymm_lyapunovOperator_of_discreteDirichletLaplacian (Lx Ly : ℝ) (Nx Ny : ℕ)
    (τ : ℝ) (b_vec d_vec : Fin ((Nx - 1) * (Ny - 1)) → ℝ)
    (C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ) :
    (lyapunovOperator τ (discreteDirichletLaplacian Lx Ly Nx Ny - Matrix.diagonal b_vec)
      (Matrix.diagonal d_vec) C).IsSymm := by
  refine isSymm_lyapunovOperator_of_isSymm τ ?_ d_vec C
  ext m₁ m₂
  have hs : discreteDirichletLaplacian Lx Ly Nx Ny m₁ m₂ =
      discreteDirichletLaplacian Lx Ly Nx Ny m₂ m₁ := by
    simpa only [Matrix.transpose_apply] using
      congrFun (congrFun (isSymm_discreteDirichletLaplacian Lx Ly Nx Ny) m₂) m₁
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases hm : m₁ = m₂
  · simp [hm]
  · simp [hm, Ne.symm hm, hs]

/-- On the discrete grid operator, symmetry of `K` together with negative-definiteness of the
quadratic form `v ⬝ᵥ (K *ᵥ v) < 0` for `v ≠ 0` yields `(-K).PosDef`. -/
theorem posDef_neg_lyapunovOperator_of_dotProduct_neg {d : ℕ}
    {K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ}
    (hsymm : K.IsSymm) (hneg : ∀ v : Fin d × Fin d → ℝ, v ≠ 0 → v ⬝ᵥ (K *ᵥ v) < 0) :
    (-K).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm.neg) fun v hv ↦ ?_
  simpa [Matrix.neg_mulVec, dotProduct_neg] using neg_pos.mpr (hneg v hv)

private lemma offDiagNonnegPart_eq_offDiagMatrix_of_isZMatrix {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsZMatrix) :
    offDiagNonnegPart A = offDiagMatrix A := by
  ext i j
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, max_eq_left (neg_nonneg.mpr (hA.offDiag_nonpos hij))]

/-- **Step 4 of Proposition 2.7 (`main8.tex:1771-1793`)**: on any 2D rectangular grid (`0 < Lx`,
`0 < Ly`, `2 ≤ Nx`, `2 ≤ Ny`), if `M = A_Δ - diag(b)`, `D = diag(d)`, and `-K` is positive
definite, then every entry of `(-K)⁻¹` is strictly positive: `0 < (-K)⁻¹ p q` for all `p, q`. -/
theorem inv_neg_lyapunovOperator_pos_of_discreteDirichletLaplacian {Lx Ly : ℝ} {Nx Ny : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (τ : ℝ) (b_vec d_vec : Fin ((Nx - 1) * (Ny - 1)) → ℝ)
    (C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ)
    (hK : (-lyapunovOperator τ
      (discreteDirichletLaplacian Lx Ly Nx Ny - Matrix.diagonal b_vec)
      (Matrix.diagonal d_vec) C).PosDef)
    (p q : Fin ((Nx - 1) * (Ny - 1)) × Fin ((Nx - 1) * (Ny - 1))) :
    0 < (-lyapunovOperator τ
      (discreteDirichletLaplacian Lx Ly Nx Ny - Matrix.diagonal b_vec)
      (Matrix.diagonal d_vec) C)⁻¹ p q := by
  let d := (Nx - 1) * (Ny - 1)
  let A_Δ := discreteDirichletLaplacian Lx Ly Nx Ny
  let M := A_Δ - Matrix.diagonal b_vec
  let K := lyapunovOperator τ M (Matrix.diagonal d_vec) C
  let A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ := -K
  let Ainv : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ := A⁻¹
  change 0 < Ainv p q
  by_cases hdim : 3 ≤ Nx ∨ 3 ≤ Ny
  · have hA_Z : (-A_Δ).IsZMatrix := isZMatrix_neg_discreteDirichletLaplacian Lx Ly Nx Ny
    have hA_irr : (offDiagMatrix (-A_Δ)).IsIrreducible := by
      rw [← offDiagNonnegPart_eq_offDiagMatrix_of_isZMatrix hA_Z]
      exact isIrreducible_neg_discreteDirichletLaplacian_offDiag hLx hLy hNx hNy hdim
    have hM_eq : -M = (-A_Δ) - Matrix.diagonal (-b_vec) := by
      ext i j; by_cases hij : i = j <;> simp [M, hij]; ring
    obtain ⟨hMZ, hMirr⟩ := hM_eq ▸
      sub_diagonal_isZMatrix_and_offDiag_isIrreducible hA_Z hA_irr (-b_vec)
    obtain ⟨hSZ, hSirr⟩ := isIrreducible_offDiag_kroneckerSum hMZ hMirr
    have hK_eq : A = Matrix.kroneckerSum (-M) (-M) -
        Matrix.diagonal (fun ij ↦ τ * C.vec ij * (d_vec ij.1 * d_vec ij.2)) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [A, K, lyapunovOperator_def, Matrix.neg_apply, Matrix.add_apply,
        Matrix.kroneckerSum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
        Matrix.diagonal_apply, Matrix.kronecker_apply, Matrix.sub_apply]
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]; ring
    obtain ⟨_, hKirr⟩ := hK_eq ▸
      sub_diagonal_isZMatrix_and_offDiag_isIrreducible hSZ hSirr
        (fun ij ↦ τ * C.vec ij * (d_vec ij.1 * d_vec ij.2))
    exact inv_apply_pos_of_isNonsingularMMatrix_of_offDiag_isIrreducible
      (isNonsingularMMatrix_neg_lyapunovOperator d_vec hMZ hK) hKirr p q
  · have hNx2 : Nx = 2 := by omega
    have hNy2 : Ny = 2 := by omega
    subst hNx2
    subst hNy2
    let p₀ : Fin d × Fin d := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hp_eq : p = p₀ := by ext <;> simp [p₀]
    have hq_eq : q = p₀ := by ext <;> simp [p₀]
    rw [hp_eq, hq_eq]
    have hdiag_pos : 0 < A p₀ p₀ := by
      let e₀ : Fin d × Fin d → ℝ := Pi.single p₀ (1 : ℝ)
      have hv : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h p₀
      have hquad : 0 < star e₀ ⬝ᵥ ((-K) *ᵥ e₀) := hK.dotProduct_mulVec_pos hv
      have heval : star e₀ ⬝ᵥ ((-K) *ᵥ e₀) = A p₀ p₀ := by
        simp [e₀, A, dotProduct, Matrix.mulVec, Pi.single_apply]
      rwa [heval] at hquad
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
    have hmul : (A * Ainv) p₀ p₀ = 1 := by
      dsimp only [Ainv]; rw [Matrix.mul_nonsing_inv A hunit, Matrix.one_apply_eq]
    have hprod1 : A p₀ p₀ * Ainv p₀ p₀ = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single p₀] at hmul
      · exact hmul
      · intro r _ hr; exfalso; apply hr; ext <;> simp [p₀]
      · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
    rw [eq_inv_of_mul_eq_one_right hprod1]
    exact inv_pos.mpr hdiag_pos

/-- **Proposition 2.7 (derivative formula and local constancy, `\label{prop:monotone-covariance}`,
`main8.tex:1700-1829`)**: in the ice-sensitive equilibrium regime `T^{*,λ}(x) ∈ (T_l, T_u)` on a
bounded open domain `D ⊂ ℝ²` containing the rectangular grid nodes `z_m`, under coercivity
`r₁ - Q(x) s ≥ 0`, entrywise nonnegativity `C ≥ 0` with `C ≠ 0`, and positive definiteness of
`-K^λ`, the Lyapunov operator `K^λ` is locally constant around `λ` and every entry `(Γ_∞^λ)_{ij}`
is differentiable at `λ` with strictly positive derivative. -/
theorem hasDerivAt_stationaryCovariance_of_equilibrium
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_compact : IsCompact (closure D))
    {Q θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ r₀ r₁ βmin βmax Tl Tu Lx Ly : ℝ} {Nx Ny : ℕ}
    (hτ : 0 < τ) (hβ₀ : 0 < βmin) (hβ : βmin < βmax) (hT : Tl < Tu)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hgrid : ∀ ij : Fin (Nx - 1) × Fin (Ny - 1), rectGridPoint Lx Ly Nx Ny ij ∈ D)
    {Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam : ℝ}
    (hpde_ev : ∀ᶠ lam' in nhds lam, ∀ x ∈ D,
      euclideanLaplacian (Tstar lam') x +
        Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
        emittedRadiation r₀ r₁ (Tstar lam' x) = 0)
    (hbdry_ev : ∀ᶠ lam' in nhds lam, ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ)
    (hmem : ∀ x ∈ D, Tstar lam x ∈ Set.Ioo Tl Tu)
    (hT_deriv : ∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) lam)
    (hlap_deriv : ∀ x ∈ D,
      HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x)
        (euclideanLaplacian u x) lam)
    (hu_cont : ContinuousOn u (closure D))
    (hu_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hcoerc : ∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu)
    {C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ}
    (hC_nn : C.IsEntrywiseNonneg) (hC_ne : C ≠ 0)
    (hK : (-lyapunovOperator τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam))) C).PosDef) :
    let d := (Nx - 1) * (Ny - 1)
    let M := fun lam' ↦ semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam')
    let Dmat := fun lam' ↦
      Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam'))
    let f := fun lam' ↦ sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')
    let K := fun lam' ↦ lyapunovOperator τ (M lam') (Dmat lam') C
    let s := coAlbedoSlope βmin βmax Tl Tu
    let df : Fin d → ℝ := fun m ↦
      s * u (rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m))
    let dF : Fin d × Fin d → ℝ := fun kl ↦
      τ * (C kl.2 kl.1 * (df kl.2 * f lam kl.1 + f lam kl.2 * df kl.1))
    (∀ᶠ lam' in nhds lam, K lam' = K lam) ∧
      (∀ i j : Fin d,
        HasDerivAt (fun lam' ↦ stationaryCovariance τ (M lam') (Dmat lam') C (f lam') i j)
          (((-K lam)⁻¹ *ᵥ dF) (j, i)) lam) ∧
      (∀ i j : Fin d, 0 < ((-K lam)⁻¹ *ᵥ dF) (j, i)) := by
  dsimp only
  let d := (Nx - 1) * (Ny - 1)
  let z : Fin d → EuclideanSpace ℝ (Fin 2) :=
    fun m ↦ rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m)
  let M := fun lam' ↦ semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam')
  let Dmat := fun lam' ↦
    Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam'))
  let f := fun lam' ↦ sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')
  let K := fun lam' ↦ lyapunovOperator τ (M lam') (Dmat lam') C
  let s := coAlbedoSlope βmin βmax Tl Tu
  let df : Fin d → ℝ := fun m ↦ s * u (z m)
  let dF : Fin d × Fin d → ℝ := fun kl ↦
    τ * (C kl.2 kl.1 * (df kl.2 * f lam kl.1 + f lam kl.2 * df kl.1))
  obtain ⟨_, _, hu_pos⟩ := ellipticEquilibrium_hasDerivAt_pde hD_open hD_compact
    hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth hcoerc
  have hz_mem_D : ∀ m : Fin d, z m ∈ D := fun m ↦ hgrid _
  have hz_Ioo : ∀ m : Fin d, Tstar lam (z m) ∈ Set.Ioo Tl Tu := fun m ↦ hmem (z m) (hz_mem_D m)
  have hev_Ioo : ∀ᶠ lam' in nhds lam, ∀ m : Fin d, Tstar lam' (z m) ∈ Set.Ioo Tl Tu :=
    eventually_all.mpr fun m ↦
      (hT_deriv (z m) (subset_closure (hz_mem_D m))).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (hz_Ioo m))
  have hK_const : ∀ᶠ lam' in nhds lam, K lam' = K lam := by
    filter_upwards [hev_Ioo] with lam' hm'
    have hM_eq : M lam' = M lam := by
      dsimp only [M, semiDiscreteDriftMatrix]
      congr 2; ext m
      rw [sampledDriftDiag_apply, sampledDriftDiag_apply, linearDriftRate_def, linearDriftRate_def,
        coAlbedoDeriv_of_mem_Ioo (hm' m).1 (hm' m).2,
        coAlbedoDeriv_of_mem_Ioo (hz_Ioo m).1 (hz_Ioo m).2]
    have hD_eq : Dmat lam' = Dmat lam := by
      dsimp only [Dmat]; congr 1; ext m
      rw [sampledNoiseSlope_apply, sampledNoiseSlope_apply,
        linearNoiseSlope_def, linearNoiseSlope_def,
        coAlbedoDeriv_of_mem_Ioo (hm' m).1 (hm' m).2,
        coAlbedoDeriv_of_mem_Ioo (hz_Ioo m).1 (hz_Ioo m).2]
    simp only [K, hM_eq, hD_eq]
  have hf_deriv : ∀ m : Fin d, HasDerivAt (fun lam' ↦ f lam' m) (df m) lam := by
    intro m
    have hm := hz_Ioo m
    have hβ_deriv : HasDerivAt (coAlbedo βmin βmax Tl Tu) s (Tstar lam (z m)) := by
      simpa [s, coAlbedoDeriv_of_mem_Ioo hm.1 hm.2] using
        hasDerivAt_coAlbedo_of_mem_Ioo (βmin := βmin) (βmax := βmax) hm.1 hm.2
    exact hβ_deriv.comp lam (hT_deriv (z m) (subset_closure (hz_mem_D m)))
  have hdF_deriv : ∀ kl : Fin d × Fin d,
      HasDerivAt (fun lam' ↦ lyapunovForcing τ C (f lam') kl) (dF kl) lam := fun kl ↦ by
    simpa [lyapunovForcing_apply, dF] using
      (((hf_deriv kl.2).mul (hf_deriv kl.1)).const_mul (C kl.2 kl.1)).const_mul τ
  have hstat_deriv : ∀ i j : Fin d,
      HasDerivAt (fun lam' ↦ stationaryCovariance τ (M lam') (Dmat lam') C (f lam') i j)
        (((-K lam)⁻¹ *ᵥ dF) (j, i)) lam := by
    intro i j
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (kl : Fin d × Fin d) _ ↦
      (hdF_deriv kl).const_mul ((-K lam)⁻¹ (j, i) kl)
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hK_const] with lam' hK'
    simp only [stationaryCovariance_apply, Matrix.mulVec, dotProduct, K] at *; rw [hK']
  have hs_pos : 0 < s := coAlbedoSlope_pos hβ hT
  have hdf_pos : ∀ m : Fin d, 0 < df m := fun m ↦ mul_pos hs_pos (hu_pos (z m) (hz_mem_D m))
  have hf_pos : ∀ m : Fin d, 0 < f lam m := fun _ ↦ coAlbedo_pos hβ₀ hβ.le hT
  have hdF_nonneg : ∀ kl : Fin d × Fin d, 0 ≤ dF kl := fun kl ↦ by
    dsimp only [dF]
    have h1 := mul_pos (hdf_pos kl.2) (hf_pos kl.1)
    have h2 := mul_pos (hf_pos kl.2) (hdf_pos kl.1)
    exact mul_nonneg hτ.le (mul_nonneg (hC_nn.apply kl.2 kl.1) (by linarith))
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hC_ne
  obtain ⟨b, hab⟩ := Function.ne_iff.mp ha
  have hCab : 0 < C a b := lt_of_le_of_ne (hC_nn.apply a b) (Ne.symm hab)
  have hdF_pos_ab : 0 < dF (b, a) := by
    dsimp only [dF]
    have h1 := mul_pos (hdf_pos a) (hf_pos b)
    have h2 := mul_pos (hf_pos a) (hdf_pos b)
    positivity
  have hinv_pos : ∀ p q : Fin d × Fin d, 0 < (-K lam)⁻¹ p q :=
    inv_neg_lyapunovOperator_pos_of_discreteDirichletLaplacian hLx hLy hNx hNy τ
      (sampledDriftDiag Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam))
      (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam)) C hK
  refine ⟨hK_const, hstat_deriv, fun i j ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_pos' (fun kl _ ↦ mul_nonneg (hinv_pos (j, i) kl).le (hdF_nonneg kl)) ?_
  exact ⟨(b, a), Finset.mem_univ _, mul_pos (hinv_pos (j, i) (b, a)) hdF_pos_ab⟩

/-- **Proposition 2.7 (`\label{prop:monotone-covariance}`, `main8.tex:1700-1829`)**:
strict entrywise positivity `∂_λ (Γ_∞^λ)_{ij} > 0` for all interior grid nodes `(i, j)`. -/
theorem deriv_stationaryCovariance_pos_of_equilibrium
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_compact : IsCompact (closure D))
    {Q θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ r₀ r₁ βmin βmax Tl Tu Lx Ly : ℝ} {Nx Ny : ℕ}
    (hτ : 0 < τ) (hβ₀ : 0 < βmin) (hβ : βmin < βmax) (hT : Tl < Tu)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hgrid : ∀ ij : Fin (Nx - 1) × Fin (Ny - 1), rectGridPoint Lx Ly Nx Ny ij ∈ D)
    {Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam : ℝ}
    (hpde_ev : ∀ᶠ lam' in nhds lam, ∀ x ∈ D,
      euclideanLaplacian (Tstar lam') x +
        Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
        emittedRadiation r₀ r₁ (Tstar lam' x) = 0)
    (hbdry_ev : ∀ᶠ lam' in nhds lam, ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ)
    (hmem : ∀ x ∈ D, Tstar lam x ∈ Set.Ioo Tl Tu)
    (hT_deriv : ∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) lam)
    (hlap_deriv : ∀ x ∈ D,
      HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x)
        (euclideanLaplacian u x) lam)
    (hu_cont : ContinuousOn u (closure D))
    (hu_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hcoerc : ∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu)
    {C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ}
    (hC_nn : C.IsEntrywiseNonneg) (hC_ne : C ≠ 0)
    (hK : (-lyapunovOperator τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam))) C).PosDef)
    (i j : Fin ((Nx - 1) * (Ny - 1))) :
    0 < deriv (fun lam' ↦ stationaryCovariance τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
      C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')) i j) lam := by
  obtain ⟨_, hderiv, hpos⟩ := hasDerivAt_stationaryCovariance_of_equilibrium
    hD_open hD_compact hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid
    hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth hcoerc hC_nn hC_ne hK
  rw [(hderiv i j).deriv]
  exact hpos i j

/-- Specialization of `deriv_stationaryCovariance_pos_of_equilibrium` to the rectangular domain
`D = rectDomain Lx Ly = (0, Lx) × (0, Ly)`. -/
theorem deriv_stationaryCovariance_pos_rectDomain
    {Q θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ r₀ r₁ βmin βmax Tl Tu Lx Ly : ℝ} {Nx Ny : ℕ}
    (hτ : 0 < τ) (hβ₀ : 0 < βmin) (hβ : βmin < βmax) (hT : Tl < Tu)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    {Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam : ℝ}
    (hpde_ev : ∀ᶠ lam' in nhds lam, ∀ x ∈ rectDomain Lx Ly,
      euclideanLaplacian (Tstar lam') x +
        Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
        emittedRadiation r₀ r₁ (Tstar lam' x) = 0)
    (hbdry_ev : ∀ᶠ lam' in nhds lam, ∀ ξ ∈ frontier (rectDomain Lx Ly), Tstar lam' ξ = θ ξ)
    (hmem : ∀ x ∈ rectDomain Lx Ly, Tstar lam x ∈ Set.Ioo Tl Tu)
    (hT_deriv : ∀ x ∈ closure (rectDomain Lx Ly), HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) lam)
    (hlap_deriv : ∀ x ∈ rectDomain Lx Ly,
      HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x)
        (euclideanLaplacian u x) lam)
    (hu_cont : ContinuousOn u (closure (rectDomain Lx Ly)))
    (hu_smooth : ∀ x ∈ rectDomain Lx Ly, ContDiffAt ℝ 2 u x)
    (hcoerc : ∀ x ∈ rectDomain Lx Ly, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu)
    {C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ}
    (hC_nn : C.IsEntrywiseNonneg) (hC_ne : C ≠ 0)
    (hK : (-lyapunovOperator τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam))) C).PosDef)
    (i j : Fin ((Nx - 1) * (Ny - 1))) :
    0 < deriv (fun lam' ↦ stationaryCovariance τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
      C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')) i j) lam :=
  deriv_stationaryCovariance_pos_of_equilibrium
    (isOpen_rectDomain Lx Ly) (isCompact_closure_rectDomain Lx Ly)
    hτ hβ₀ hβ hT hLx hLy hNx hNy (rectGridPoint_mem_rectDomain hLx hLy hNx hNy)
    hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth hcoerc hC_nn hC_ne hK i j

/-- **Corollary 2.8 (positive derivative of spatial variance,
`main8.tex:1831-1837`)**: under the hypotheses of Proposition 2.7,
`∂_λ Var_sp(Γ_∞^λ) = ∂_λ Tr(Γ_∞^λ) > 0`. -/
theorem deriv_spatialVariance_stationaryCovariance_pos_of_equilibrium
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_compact : IsCompact (closure D))
    {Q θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ r₀ r₁ βmin βmax Tl Tu Lx Ly : ℝ} {Nx Ny : ℕ}
    (hτ : 0 < τ) (hβ₀ : 0 < βmin) (hβ : βmin < βmax) (hT : Tl < Tu)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hgrid : ∀ ij : Fin (Nx - 1) × Fin (Ny - 1), rectGridPoint Lx Ly Nx Ny ij ∈ D)
    {Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam : ℝ}
    (hpde_ev : ∀ᶠ lam' in nhds lam, ∀ x ∈ D,
      euclideanLaplacian (Tstar lam') x +
        Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
        emittedRadiation r₀ r₁ (Tstar lam' x) = 0)
    (hbdry_ev : ∀ᶠ lam' in nhds lam, ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ)
    (hmem : ∀ x ∈ D, Tstar lam x ∈ Set.Ioo Tl Tu)
    (hT_deriv : ∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) lam)
    (hlap_deriv : ∀ x ∈ D,
      HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x)
        (euclideanLaplacian u x) lam)
    (hu_cont : ContinuousOn u (closure D))
    (hu_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hcoerc : ∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu)
    {C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ}
    (hC_nn : C.IsEntrywiseNonneg) (hC_ne : C ≠ 0)
    (hK : (-lyapunovOperator τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam))) C).PosDef) :
    0 < deriv (fun lam' ↦ spatialVariance (stationaryCovariance τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
      C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))) lam := by
  obtain ⟨_, hderiv, hpos⟩ := hasDerivAt_stationaryCovariance_of_equilibrium
    hD_open hD_compact hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid
    hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth hcoerc hC_nn hC_ne hK
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    fun (i : Fin ((Nx - 1) * (Ny - 1))) _ ↦ hderiv i i
  simp only [spatialVariance_eq_sum_diag]
  rw [hsum.deriv]
  have hd_pos : 0 < (Nx - 1) * (Ny - 1) := Nat.mul_pos (by omega) (by omega)
  have _ : Nonempty (Fin ((Nx - 1) * (Ny - 1))) := ⟨⟨0, hd_pos⟩⟩
  exact Finset.sum_pos (fun i _ ↦ hpos i i) Finset.univ_nonempty

/-- **Corollary 2.8 (strict monotonicity on an interval,
`main8.tex:1831-1837`)**: if the hypotheses of Proposition 2.7 hold at every `λ ∈ [λ₁, λ₂]`, then
`λ ↦ Var_sp(Γ_∞^λ)` is strictly increasing on `[λ₁, λ₂]`. -/
theorem strictMonoOn_spatialVariance_stationaryCovariance
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_open : IsOpen D) (hD_compact : IsCompact (closure D))
    {Q θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ r₀ r₁ βmin βmax Tl Tu Lx Ly : ℝ} {Nx Ny : ℕ}
    (hτ : 0 < τ) (hβ₀ : 0 < βmin) (hβ : βmin < βmax) (hT : Tl < Tu)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hgrid : ∀ ij : Fin (Nx - 1) × Fin (Ny - 1), rectGridPoint Lx Ly Nx Ny ij ∈ D)
    {Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ}
    (hC_nn : C.IsEntrywiseNonneg) (hC_ne : C ≠ 0)
    {lam₁ lam₂ : ℝ}
    (hreg : ∀ lam ∈ Set.Icc lam₁ lam₂,
      (∀ᶠ lam' in nhds lam, ∀ x ∈ D,
        euclideanLaplacian (Tstar lam') x +
          Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
          emittedRadiation r₀ r₁ (Tstar lam' x) = 0) ∧
      (∀ᶠ lam' in nhds lam, ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ) ∧
      (∀ x ∈ D, Tstar lam x ∈ Set.Ioo Tl Tu) ∧
      (∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u lam x) lam) ∧
      (∀ x ∈ D,
        HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x)
          (euclideanLaplacian (u lam) x) lam) ∧
      ContinuousOn (u lam) (closure D) ∧
      (∀ x ∈ D, ContDiffAt ℝ 2 (u lam) x) ∧
      (∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu) ∧
      (-lyapunovOperator τ
        (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam))
        (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam))) C).PosDef) :
    StrictMonoOn (fun lam' ↦ spatialVariance (stationaryCovariance τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
      C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam'))))
      (Set.Icc lam₁ lam₂) := by
  let g : ℝ → ℝ := fun lam' ↦ spatialVariance (stationaryCovariance τ
    (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
    (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
    C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
  have hdiff : ∀ lam ∈ Set.Icc lam₁ lam₂, DifferentiableAt ℝ g lam ∧ 0 < deriv g lam := by
    intro lam hlam
    obtain ⟨hpde_ev, hbdry_ev, hmem, hT_deriv, hlap_deriv, hu_cont, hu_smooth, hcoerc, hK⟩ :=
      hreg lam hlam
    obtain ⟨_, hderiv, hpos⟩ := hasDerivAt_stationaryCovariance_of_equilibrium
      hD_open hD_compact hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid
      hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth hcoerc hC_nn hC_ne hK
    have hg_has := HasDerivAt.fun_sum (u := Finset.univ)
      fun (i : Fin ((Nx - 1) * (Ny - 1))) _ ↦ hderiv i i
    have hg_has' : HasDerivAt g _ lam := hg_has
    have hd_pos : 0 < (Nx - 1) * (Ny - 1) := Nat.mul_pos (by omega) (by omega)
    have _ : Nonempty (Fin ((Nx - 1) * (Ny - 1))) := ⟨⟨0, hd_pos⟩⟩
    refine ⟨hg_has'.differentiableAt, ?_⟩
    rw [hg_has'.deriv]
    exact Finset.sum_pos (fun i _ ↦ hpos i i) Finset.univ_nonempty
  exact strictMonoOn_of_deriv_pos (convex_Icc lam₁ lam₂)
    (fun lam hlam ↦ (hdiff lam hlam).1.continuousAt.continuousWithinAt)
    (fun lam hlam ↦ (hdiff lam (interior_subset hlam)).2)

private def coordCLM2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM2_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM2 i x = x i := rfl

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y i) ^ 2)
      ((2 * x i) • coordCLM2 i) x := by
  refine (((coordCLM2 i).hasFDerivAt).pow 2).congr_fderiv ?_
  ext v; simp [coordCLM2_apply]

private lemma euclideanLaplacian_quad_radial (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ a + b * (1 - ‖y‖ ^ 2) / 4) x =
      -b := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ a + b * (1 - ‖y‖ ^ 2) / 4) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        a + (b / 4) * (1 - ((y 0) ^ 2 + (y 1) ^ 2)) := by
    ext y; rw [euclideanSpace_fin2_norm_sq]; ring
  rw [hfn, euclideanLaplacian_def, Fin.sum_univ_two]
  have hfirst : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        a + (b / 4) * (1 - ((z 0) ^ 2 + (z 1) ^ 2))) y =
      (-(b / 2) * y 0) • coordCLM2 0 + (-(b / 2) * y 1) • coordCLM2 1 := by
    intro y
    have htot : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          a + (b / 4) * (1 - ((z 0) ^ 2 + (z 1) ^ 2)))
        ((-(b / 2) * y 0) • coordCLM2 0 + (-(b / 2) * y 1) • coordCLM2 1) y := by
      convert (((hasFDerivAt_const (1 : ℝ) y).sub
        ((hasFDerivAt_coord_sq 0 y).add (hasFDerivAt_coord_sq 1 y))).const_mul
          (b / 4)).const_add a using 1
      ext v; simp [coordCLM2_apply]; ring
    exact htot.fderiv
  have hdir0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        a + (b / 4) * (1 - ((z 0) ^ 2 + (z 1) ^ 2))) y (EuclideanSpace.single 0 1)) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ -(b / 2) * y 0 := by
    ext y; rw [hfirst y]; simp [coordCLM2_apply]
  have hdir1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        a + (b / 4) * (1 - ((z 0) ^ 2 + (z 1) ^ 2))) y (EuclideanSpace.single 1 1)) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ -(b / 2) * y 1 := by
    ext y; rw [hfirst y]; simp [coordCLM2_apply]
  rw [hdir0, hdir1]
  have hclm0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(b / 2) * y 0)
      ((-(b / 2)) • coordCLM2 0) x := (coordCLM2 0).hasFDerivAt.const_mul (-(b / 2))
  have hclm1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(b / 2) * y 1)
      ((-(b / 2)) • coordCLM2 1) x := (coordCLM2 1).hasFDerivAt.const_mul (-(b / 2))
  rw [hclm0.fderiv, hclm1.fderiv]
  simp [coordCLM2_apply]; ring

private lemma posDef_neg_lyapunovOperator_witness_fin2
    (τ s : ℝ) (hτs1 : τ * s ^ 2 ≤ 1) :
    (-lyapunovOperator τ (!![(-64 : ℝ), 16; 16, -64])
      (Matrix.diagonal fun _ : Fin 2 ↦ s) (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
      simp [lyapunovOperator_def, Matrix.kroneckerSum_apply]
  · have hquad : star v ⬝ᵥ ((-lyapunovOperator τ (!![(-64 : ℝ), 16; 16, -64])
        (Matrix.diagonal fun _ : Fin 2 ↦ s) (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) =
        96 * (v (0, 0) ^ 2 + v (0, 1) ^ 2 + v (1, 0) ^ 2 + v (1, 1) ^ 2) -
        τ * s ^ 2 * (v (0, 0) ^ 2 + v (1, 1) ^ 2) +
        16 * ((v (0, 0) - v (0, 1)) ^ 2 + (v (0, 0) - v (1, 0)) ^ 2 +
          (v (0, 1) - v (1, 1)) ^ 2 + (v (1, 0) - v (1, 1)) ^ 2) := by
      simp [star_trivial, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        lyapunovOperator_def, Matrix.kroneckerSum_apply, Matrix.mulVec]; ring
    have hsum_pos : 0 < ∑ ij : Fin 2 × Fin 2, v ij ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨_, Finset.mem_univ _, sq_pos_of_ne_zero (Function.ne_iff.mp hv).choose_spec⟩
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum_pos
    have hsq_nn : 0 ≤ (v (0, 0) - v (0, 1)) ^ 2 + (v (0, 0) - v (1, 0)) ^ 2 +
        (v (0, 1) - v (1, 1)) ^ 2 + (v (1, 0) - v (1, 1)) ^ 2 := by positivity
    rw [hquad]
    nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (0, 1)),
      sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1))]

/-- **Joint non-vacuity of Proposition 2.7 and Corollary 2.8
(`exists_nontrivial_monotone_covariance`)**: concrete 2D instance on the open unit disk
`D = Metric.ball 0 1` with `Nx = 3, Ny = 2` (`d = 2` interior nodes), `Lx = 0.75, Ly = 0.5`, Arctic
Sellers parameters `βmin = 0.38, βmax = 0.70, Tl = 263, Tu = 300, Q = 100, r₁ = 100 s,
τ = 1 / 365`, `C = I₂`, and explicit elliptic PDE equilibrium family
`T^{*,λ}(x) = 280 + λ (1 - ‖x‖²) / 4`, verifying all hypotheses jointly and concluding
`∂_λ (Γ_∞^λ)_{ij} > 0` for all `i, j` and `∂_λ Var_sp(Γ_∞^λ) > 0`. -/
theorem exists_nontrivial_monotone_covariance :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let Lx : ℝ := 0.75
    let Ly : ℝ := 0.5
    let Nx : ℕ := 3
    let Ny : ℕ := 2
    let βmin : ℝ := 0.38
    let βmax : ℝ := 0.70
    let Tl : ℝ := 263
    let Tu : ℝ := 300
    let s : ℝ := coAlbedoSlope βmin βmax Tl Tu
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 100
    let r₁ : ℝ := 100 * s
    let r₀ : ℝ := 100 * (βmin - s * Tl)
    let τ : ℝ := 1 / 365
    let C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ := 1
    let Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun lam x ↦ 280 + lam * (1 - ‖x‖ ^ 2) / 4
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 4
    let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 280
    IsOpen D ∧ IsCompact (closure D) ∧
      (∀ ij : Fin (Nx - 1) × Fin (Ny - 1), rectGridPoint Lx Ly Nx Ny ij ∈ D) ∧
      (∀ᶠ lam' in nhds (0 : ℝ), ∀ x ∈ D,
        euclideanLaplacian (Tstar lam') x +
          Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
          emittedRadiation r₀ r₁ (Tstar lam' x) = 0) ∧
      (∀ᶠ lam' in nhds (0 : ℝ), ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ) ∧
      (∀ x ∈ D, Tstar 0 x ∈ Set.Ioo Tl Tu) ∧
      (∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) 0) ∧
      (∀ x ∈ D,
        HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x) (euclideanLaplacian u x) 0) ∧
      ContinuousOn u (closure D) ∧
      (∀ x ∈ D, ContDiffAt ℝ 2 u x) ∧
      (∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu) ∧
      C.IsEntrywiseNonneg ∧ C ≠ 0 ∧
      (-lyapunovOperator τ
        (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar 0))
        (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar 0))) C).PosDef ∧
      (∀ i j : Fin ((Nx - 1) * (Ny - 1)),
        0 < deriv (fun lam' ↦ stationaryCovariance τ
          (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
          (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
          C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')) i j) 0) ∧
      0 < deriv (fun lam' ↦ spatialVariance (stationaryCovariance τ
        (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
        (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
        C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))) 0 := by
  dsimp only
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let Lx : ℝ := 0.75
  let Ly : ℝ := 0.5
  let Nx : ℕ := 3
  let Ny : ℕ := 2
  let βmin : ℝ := 0.38
  let βmax : ℝ := 0.70
  let Tl : ℝ := 263
  let Tu : ℝ := 300
  let s : ℝ := coAlbedoSlope βmin βmax Tl Tu
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 100
  let r₁ : ℝ := 100 * s
  let r₀ : ℝ := 100 * (βmin - s * Tl)
  let τ : ℝ := 1 / 365
  let C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ := 1
  let Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun lam x ↦ 280 + lam * (1 - ‖x‖ ^ 2) / 4
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 4
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 280
  have hD_open : IsOpen D := Metric.isOpen_ball
  have hD_compact : IsCompact (closure D) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  have hgrid : ∀ ij : Fin (Nx - 1) × Fin (Ny - 1), rectGridPoint Lx Ly Nx Ny ij ∈ D := by
    rintro ⟨i, j⟩
    simp only [D, Metric.mem_ball, dist_zero_right]
    have hsq : ‖rectGridPoint Lx Ly Nx Ny (i, j)‖ ^ 2 < 1 := by
      rw [euclideanSpace_fin2_norm_sq]
      fin_cases i <;> fin_cases j <;>
        simp [rectGridPoint_apply_zero, rectGridPoint_apply_one, Lx, Ly, Nx, Ny] <;> norm_num
    nlinarith [norm_nonneg (rectGridPoint Lx Ly Nx Ny (i, j))]
  have hpde_ev : ∀ᶠ lam' in nhds (0 : ℝ), ∀ x ∈ D,
      euclideanLaplacian (Tstar lam') x +
        Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
        emittedRadiation r₀ r₁ (Tstar lam' x) = 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with lam' hlam' x hx
    simp only [D, Metric.mem_ball, dist_zero_right] at hx
    have hnx0 : 0 ≤ ‖x‖ := norm_nonneg x
    have hnx2 : ‖x‖ ^ 2 < 1 := by nlinarith
    have hT_Ioo : Tstar lam' x ∈ Set.Ioo Tl Tu := by
      simp only [Tstar, Tl, Tu, Set.mem_Ioo]; constructor <;> nlinarith [hlam'.1, hlam'.2]
    rw [euclideanLaplacian_quad_radial 280 lam' x,
      coAlbedo_of_mem_Ioo hT_Ioo.1 hT_Ioo.2, emittedRadiation_def]
    dsimp only [Q, r₁, r₀, s, Tstar]; ring
  have hbdry_ev : ∀ᶠ lam' in nhds (0 : ℝ), ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ := by
    filter_upwards with lam' ξ hξ
    have hsph : ‖ξ‖ = 1 := by
      have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆ Metric.sphere 0 1 := by
        rw [frontier, Metric.isOpen_ball.interior_eq]
        intro y hy
        have hcl : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
          Metric.closure_ball_subset_closedBall hy.1
        rw [Metric.mem_closedBall, dist_zero_right] at hcl
        simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] at hy
        rw [Metric.mem_sphere, dist_zero_right]
        linarith [hy.2]
      simpa [Metric.mem_sphere, dist_zero_right] using hfr hξ
    simp [Tstar, θ, hsph]
  have hmem0 : ∀ x ∈ D, Tstar 0 x ∈ Set.Ioo Tl Tu := fun x _ ↦ by
    simp only [Tstar, Tl, Tu, Set.mem_Ioo]; constructor <;> norm_num
  have hT_deriv : ∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) 0 := by
    intro x _
    have hd : HasDerivAt (fun lam' : ℝ ↦ 280 + lam' * ((1 - ‖x‖ ^ 2) / 4)) (u x) 0 := by
      simpa [u] using ((hasDerivAt_id (0 : ℝ)).mul_const ((1 - ‖x‖ ^ 2) / 4)).const_add 280
    exact hd.congr_of_eventuallyEq (.of_forall fun lam' ↦ by dsimp only [Tstar]; ring)
  have hlap_deriv : ∀ x ∈ D,
      HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x) (euclideanLaplacian u x) 0 := by
    intro x _
    have hu_lap : euclideanLaplacian u x = -1 := by
      simpa [u] using euclideanLaplacian_quad_radial 0 1 x
    have hT_lap : (fun lam' ↦ euclideanLaplacian (Tstar lam') x) = fun lam' ↦ -lam' :=
      funext fun lam' ↦ euclideanLaplacian_quad_radial 280 lam' x
    rw [hu_lap, hT_lap]
    exact ((hasDerivAt_id (0 : ℝ)).neg).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hu_cont : ContinuousOn u (closure D) :=
    (by dsimp only [u]; fun_prop : Continuous u).continuousOn
  have hu_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 u x := by
    intro x _
    have heq : u = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 - ((coordCLM2 0 y) ^ 2 + (coordCLM2 1 y) ^ 2)) / 4 := by
      ext y; dsimp only [u, coordCLM2_apply]; rw [euclideanSpace_fin2_norm_sq]
    rw [heq]
    have h0 : ContDiff ℝ 2 (coordCLM2 0) := (coordCLM2 0).contDiff
    have h1 : ContDiff ℝ 2 (coordCLM2 1) := (coordCLM2 1).contDiff
    exact (((contDiff_const.sub ((h0.pow 2).add (h1.pow 2))).div_const 4)).contDiffAt
  have hcoerc : ∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu := fun x _ ↦ by
    simp [r₁, Q, s]
  have hC_nn : C.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [C]
  have hC_ne : C ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h ⟨0, by simp [Nx, Ny]⟩) ⟨0, by simp [Nx, Ny]⟩
    simp [C] at this
  have hK : (-lyapunovOperator τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar 0))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar 0))) C).PosDef := by
    have hM_entries :
        semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar 0) =
          !![(-64 : ℝ), 16; 16, -64] := by
      have he0 : rectGridEquiv 3 2 (0, 0) = 0 := by rw [Fin.ext_iff, rectGridEquiv_apply_val]; rfl
      have he1 : rectGridEquiv 3 2 (1, 0) = 1 := by rw [Fin.ext_iff, rectGridEquiv_apply_val]; rfl
      ext m₁ m₂
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (rectGridEquiv Nx Ny).surjective m₁
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (rectGridEquiv Nx Ny).surjective m₂
      simp only [semiDiscreteDriftMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
        discreteDirichletLaplacian_apply_grid, tridiagDirichlet1D_apply,
        sampledDriftDiag_apply, linearDriftRate_def, coAlbedoDeriv_def]
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp [he0, he1, coAlbedoSlope_def, Tstar, Q, r₁, s, Lx, Ly, Nx, Ny,
          Tl, Tu, βmin, βmax] <;>
        norm_num
    have hD_entries :
        sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar 0) = fun _ ↦ s := by
      ext m; fin_cases m <;>
        simp [sampledNoiseSlope_apply, linearNoiseSlope_def, coAlbedoDeriv_def,
          coAlbedoSlope_def, Tstar, s, Tl, Tu] <;>
        norm_num
    have hs_bound : τ * s ^ 2 ≤ 1 := by
      dsimp only [τ, s]
      rw [coAlbedoSlope_def]
      dsimp only [βmin, βmax, Tl, Tu]
      norm_num
    rw [hM_entries, hD_entries]
    exact posDef_neg_lyapunovOperator_witness_fin2 τ s hs_bound
  exact ⟨hD_open, hD_compact, hgrid, hpde_ev, hbdry_ev, hmem0, hT_deriv, hlap_deriv,
    hu_cont, hu_smooth, hcoerc, hC_nn, hC_ne, hK,
    fun i j ↦ deriv_stationaryCovariance_pos_of_equilibrium hD_open hD_compact
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) hgrid hpde_ev hbdry_ev hmem0 hT_deriv hlap_deriv hu_cont hu_smooth
      hcoerc hC_nn hC_ne hK i j,
    deriv_spatialVariance_stationaryCovariance_pos_of_equilibrium hD_open hD_compact
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) hgrid hpde_ev hbdry_ev hmem0 hT_deriv hlap_deriv hu_cont hu_smooth
      hcoerc hC_nn hC_ne hK⟩

end MonotoneCovariance

/-! ### 3. Counterexample: Failure of Monotonicity with Negative Correlations -/

section NegativeCorrelationCounterexample

/-- Symmetric `2 × 2` drift matrix `M = !![-1, s; s, -1]` (`main8.tex:1868`). -/
@[expose] def negCorrDriftMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-1 : ℝ), s; s, -1]

/-- Symmetric `2 × 2` noise correlation matrix `C = !![1, -c; -c, 1]` with negative off-diagonal
entry `-c` (`main8.tex:1874`). -/
@[expose] def negCorrCovMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), -c; -c, 1]

/-- Lower-triangular Cholesky factor `L = !![1, 0; -c, √(1 - c²)]` satisfying `L Lᵀ = C`
(`main8.tex:1878`). -/
@[expose] def negCorrNoiseFactor (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), 0; -c, Real.sqrt (1 - c ^ 2)]

/-- Monotone forcing amplitude vector `f^λ = ![λ, 1]` (`main8.tex:1880`). -/
@[expose] def negCorrForcing (lam : ℝ) : Fin 2 → ℝ :=
  ![lam, 1]

/-- Orthogonal eigenvector matrix `V = (1 / √2) !![1, 1; 1, -1]` diagonalising `M`
(`main8.tex:1910-1922`). -/
@[expose] def negCorrEigenMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![(1 : ℝ), 1; 1, -1]

/-- Definitional unfolding of `negCorrDriftMatrix`. -/
theorem negCorrDriftMatrix_def (s : ℝ) : negCorrDriftMatrix s = !![(-1 : ℝ), s; s, -1] := rfl

/-- Definitional unfolding of `negCorrCovMatrix`. -/
theorem negCorrCovMatrix_def (c : ℝ) : negCorrCovMatrix c = !![(1 : ℝ), -c; -c, 1] := rfl

/-- Definitional unfolding of `negCorrNoiseFactor`. -/
theorem negCorrNoiseFactor_def (c : ℝ) :
    negCorrNoiseFactor c = !![(1 : ℝ), 0; -c, Real.sqrt (1 - c ^ 2)] := rfl

/-- Definitional unfolding of `negCorrForcing`. -/
theorem negCorrForcing_def (lam : ℝ) : negCorrForcing lam = ![lam, 1] := rfl

/-- Definitional unfolding of `negCorrEigenMatrix`. -/
theorem negCorrEigenMatrix_def :
    negCorrEigenMatrix = (1 / Real.sqrt 2) • !![(1 : ℝ), 1; 1, -1] := rfl

/-- For `0 < s < 1`, `-negCorrDriftMatrix s` is positive definite. -/
theorem posDef_neg_negCorrDriftMatrix {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (-negCorrDriftMatrix s).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [negCorrDriftMatrix]) fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ ((-negCorrDriftMatrix s) *ᵥ v) =
      (1 - s) * (v 0 ^ 2 + v 1 ^ 2) + s * (v 0 - v 1) ^ 2 := by
    simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, negCorrDriftMatrix]; ring
  have hsum_pos : 0 < ∑ i : Fin 2, v i ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨_, Finset.mem_univ _, sq_pos_of_ne_zero (Function.ne_iff.mp hv).choose_spec⟩
  rw [Fin.sum_univ_two] at hsum_pos; rw [hquad]; nlinarith [sq_nonneg (v 0 - v 1)]

/-- For `0 < s < 1`, `-lyapunovOperator 1 (negCorrDriftMatrix s) 0 (negCorrCovMatrix c)` is
positive definite. -/
theorem posDef_neg_lyapunovOperator_negCorr {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (c : ℝ) :
    (-lyapunovOperator 1 (negCorrDriftMatrix s) 0 (negCorrCovMatrix c)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
      simp [lyapunovOperator_def, negCorrDriftMatrix, Matrix.kroneckerSum_apply]
  · have hquad : star x ⬝ᵥ ((-lyapunovOperator 1 (negCorrDriftMatrix s) 0
        (negCorrCovMatrix c)) *ᵥ x) =
        2 * (1 - s) * (x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2) +
        s * ((x (0, 0) - x (0, 1)) ^ 2 + (x (0, 0) - x (1, 0)) ^ 2 +
          (x (0, 1) - x (1, 1)) ^ 2 + (x (1, 0) - x (1, 1)) ^ 2) := by
      simp [star_trivial, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        lyapunovOperator_def, negCorrDriftMatrix, Matrix.kroneckerSum_apply, Matrix.mulVec]; ring
    have hsum_pos : 0 < ∑ ij : Fin 2 × Fin 2, x ij ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨_, Finset.mem_univ _, sq_pos_of_ne_zero (Function.ne_iff.mp hx).choose_spec⟩
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum_pos
    have hsq_nn : 0 ≤ (x (0, 0) - x (0, 1)) ^ 2 + (x (0, 0) - x (1, 0)) ^ 2 +
        (x (0, 1) - x (1, 1)) ^ 2 + (x (1, 0) - x (1, 1)) ^ 2 := by positivity
    rw [hquad]; nlinarith

/-- For `0 < c < 1`, `negCorrCovMatrix c` is positive definite and has negative off-diagonal
entry `negCorrCovMatrix c 0 1 = -c < 0`. -/
theorem posDef_negCorrCovMatrix {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (negCorrCovMatrix c).PosDef ∧ negCorrCovMatrix c 0 1 < 0 := by
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [negCorrCovMatrix]) fun v hv ↦ ?_,
    by simp [negCorrCovMatrix, hc0]⟩
  have hquad : star v ⬝ᵥ (negCorrCovMatrix c *ᵥ v) =
      (1 - c) * (v 0 ^ 2 + v 1 ^ 2) + c * (v 0 - v 1) ^ 2 := by
    simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, negCorrCovMatrix]; ring
  have hsum_pos : 0 < ∑ i : Fin 2, v i ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨_, Finset.mem_univ _, sq_pos_of_ne_zero (Function.ne_iff.mp hv).choose_spec⟩
  rw [Fin.sum_univ_two] at hsum_pos; rw [hquad]; nlinarith [sq_nonneg (v 0 - v 1)]

/-- Cholesky identity `L Lᵀ = C` for `L = negCorrNoiseFactor c` when `0 < c < 1`
(`main8.tex:1878`). -/
theorem negCorrNoiseFactor_mul_transpose {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    negCorrNoiseFactor c * (negCorrNoiseFactor c)ᵀ = negCorrCovMatrix c := by
  have hsq : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
    Real.mul_self_sqrt (by nlinarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negCorrNoiseFactor, negCorrCovMatrix, Matrix.mul_apply, Fin.sum_univ_two]; linarith

/-- Diffusion covariance `S^λ = Σ^λ (Σ^λ)ᵀ = !![λ², -c λ; -c λ, 1]` for
`Σ^λ = diag(f^λ) L` (`main8.tex:1894-1897`). -/
theorem negCorrNoiseDiff_mul_transpose {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (lam : ℝ) :
    (Matrix.diagonal (negCorrForcing lam) * negCorrNoiseFactor c) *
      (Matrix.diagonal (negCorrForcing lam) * negCorrNoiseFactor c)ᵀ =
      !![lam ^ 2, -c * lam; -c * lam, 1] := by
  have hsq : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
    Real.mul_self_sqrt (by nlinarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negCorrForcing, negCorrNoiseFactor, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Orthogonality `Vᵀ V = 1` of `negCorrEigenMatrix` (`main8.tex:1924`). -/
theorem negCorrEigenMatrix_transpose_mul_self :
    negCorrEigenMatrixᵀ * negCorrEigenMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negCorrEigenMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp; norm_num

/-- Orthogonality `V Vᵀ = 1` of `negCorrEigenMatrix` (`main8.tex:1924`). -/
theorem negCorrEigenMatrix_mul_transpose :
    negCorrEigenMatrix * negCorrEigenMatrixᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negCorrEigenMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp; norm_num

/-- Eigenbasis diagonalisation `Vᵀ M V = diag(-1 + s, -1 - s)` (`main8.tex:1926-1929`). -/
theorem negCorrEigenMatrix_diagonalize_drift (s : ℝ) :
    negCorrEigenMatrixᵀ * negCorrDriftMatrix s * negCorrEigenMatrix =
      Matrix.diagonal ![-1 + s, -1 - s] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negCorrEigenMatrix, negCorrDriftMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp; rw [hsq]; ring

/-- Diagonal entries of `S̃^λ = Vᵀ S^λ V` (`main8.tex:1955`). -/
theorem negCorrEigenMatrix_conj_noiseCov_diag (c lam : ℝ) :
    (negCorrEigenMatrixᵀ * !![lam ^ 2, -c * lam; -c * lam, 1] * negCorrEigenMatrix) 0 0 =
        (lam ^ 2 - 2 * c * lam + 1) / 2 ∧
      (negCorrEigenMatrixᵀ * !![lam ^ 2, -c * lam; -c * lam, 1] * negCorrEigenMatrix) 1 1 =
        (lam ^ 2 + 2 * c * lam + 1) / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;>
    (simp [negCorrEigenMatrix, Matrix.mul_apply, Fin.sum_univ_two]; field_simp; rw [hsq]; ring)

/-- Stationary Lyapunov equation `M Γ_∞^λ + Γ_∞^λ M + S^λ = 0` (`main8.tex:1902`). -/
theorem negCorr_stationaryCovariance_lyapunov_eq {s c : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hc0 : 0 < c) (hc1 : c < 1) (lam : ℝ) :
    let M := negCorrDriftMatrix s
    let C := negCorrCovMatrix c
    let f := negCorrForcing lam
    let Γ_inf := stationaryCovariance 1 M 0 C f
    let S := (Matrix.diagonal f * negCorrNoiseFactor c) *
      (Matrix.diagonal f * negCorrNoiseFactor c)ᵀ
    M * Γ_inf + Γ_inf * M + S = 0 := by
  dsimp only
  let M := negCorrDriftMatrix s
  let C := negCorrCovMatrix c
  let f := negCorrForcing lam
  let Γ_inf := stationaryCovariance 1 M 0 C f
  have hK := posDef_neg_lyapunovOperator_negCorr hs0 hs1 c
  have hvec := lyapunovOperator_mulVec_stationaryCovariance_vec_add (f := f) hK
  have hM_symm : Mᵀ = M := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, negCorrDriftMatrix]
  have hK_eq : lyapunovOperator 1 M 0 C = Matrix.kroneckerSum M M := by
    ext p q; simp
  have hF_eq : lyapunovForcing 1 C f =
      ((Matrix.diagonal f * negCorrNoiseFactor c) *
        (Matrix.diagonal f * negCorrNoiseFactor c)ᵀ).vec := by
    rw [negCorrNoiseDiff_mul_transpose hc0 hc1 lam]
    ext ⟨j, i⟩
    fin_cases i <;> fin_cases j <;>
      simp [lyapunovForcing_apply, C, negCorrCovMatrix, f, negCorrForcing, sq]
  rw [hK_eq, hF_eq] at hvec
  have hunvec : (M * Γ_inf + Γ_inf * M +
      (Matrix.diagonal f * negCorrNoiseFactor c) *
        (Matrix.diagonal f * negCorrNoiseFactor c)ᵀ).vec = 0 := by
    rw [Matrix.vec_add]
    conv_lhs =>
      lhs
      rhs
      rw [← hM_symm]
    rw [Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec, hM_symm]
    exact hvec
  ext i j; exact congrFun hunvec (j, i)

/-- Asymptotic convergence of the time-dependent covariance matrix to `Γ_∞^λ` in the 2D
negative-correlation example (`main8.tex:1895-1903`). -/
theorem negCorr_tendsto_stationaryCovariance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {s c : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hc0 : 0 < c) (hc1 : c < 1) (lam : ℝ)
    {Y : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hY : IsSemiDiscreteAnomalySolution hW 1 (negCorrDriftMatrix s) 0
      (negCorrNoiseFactor c) (negCorrForcing lam) 0 Y) :
    Tendsto (fun t : ℝ ↦ covarianceMatrix P Y t.toNNReal) atTop
      (nhds (stationaryCovariance 1 (negCorrDriftMatrix s) 0
        (negCorrCovMatrix c) (negCorrForcing lam))) := by
  have hD : (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ 0) := by
    ext i j; simp
  have hC : negCorrCovMatrix c = negCorrNoiseFactor c * (negCorrNoiseFactor c)ᵀ :=
    (negCorrNoiseFactor_mul_transpose hc0 hc1).symm
  have hK := posDef_neg_lyapunovOperator_negCorr hs0 hs1 c
  rw [hD] at hY
  rw [hD, hC] at hK ⊢
  obtain ⟨Γ_inf, hvec, ht⟩ := tendsto_covarianceMatrix hW hc (by norm_num) hY hK
  have hΓ_eq : Γ_inf = stationaryCovariance 1 (negCorrDriftMatrix s)
      (Matrix.diagonal fun _ ↦ 0) (negCorrNoiseFactor c * (negCorrNoiseFactor c)ᵀ)
      (negCorrForcing lam) := by
    ext i j; exact congrFun hvec (j, i)
  exact hΓ_eq ▸ ht

/-- **Closed-form stationary spatial variance (`main8.tex:1959`)**: for `0 < s < 1`, `0 < c < 1`,
and `λ ∈ ℝ`, the stationary covariance `Γ_∞^λ` of the additive-noise system satisfies
`Tr(Γ_∞^λ) = (λ² - 2 c s λ + 1) / (2 (1 - s²))`. -/
theorem spatialVariance_stationaryCovariance_negCorr_eq {s c : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hc0 : 0 < c) (hc1 : c < 1) (lam : ℝ) :
    spatialVariance
      (stationaryCovariance 1 (negCorrDriftMatrix s) 0 (negCorrCovMatrix c) (negCorrForcing lam)) =
      (lam ^ 2 - 2 * c * s * lam + 1) / (2 * (1 - s ^ 2)) := by
  let M := negCorrDriftMatrix s
  let C := negCorrCovMatrix c
  let f := negCorrForcing lam
  let Γ_inf := stationaryCovariance 1 M 0 C f
  let V := negCorrEigenMatrix
  let S := (Matrix.diagonal f * negCorrNoiseFactor c) *
    (Matrix.diagonal f * negCorrNoiseFactor c)ᵀ
  let Γtilde := Vᵀ * Γ_inf * V
  let Stilde := Vᵀ * S * V
  have hlyap : M * Γ_inf + Γ_inf * M + S = 0 :=
    negCorr_stationaryCovariance_lyapunov_eq hs0 hs1 hc0 hc1 lam
  have hVV : V * Vᵀ = 1 := negCorrEigenMatrix_mul_transpose
  have hconj : (Vᵀ * M * V) * Γtilde + Γtilde * (Vᵀ * M * V) + Stilde = 0 := by
    have h1 : (Vᵀ * M * V) * Γtilde = Vᵀ * (M * Γ_inf) * V := by
      calc (Vᵀ * M * V) * (Vᵀ * Γ_inf * V)
          = Vᵀ * M * (V * Vᵀ) * Γ_inf * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * (M * Γ_inf) * V := by rw [hVV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have h2 : Γtilde * (Vᵀ * M * V) = Vᵀ * (Γ_inf * M) * V := by
      calc (Vᵀ * Γ_inf * V) * (Vᵀ * M * V)
          = Vᵀ * Γ_inf * (V * Vᵀ) * M * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * (Γ_inf * M) * V := by rw [hVV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    calc (Vᵀ * M * V) * Γtilde + Γtilde * (Vᵀ * M * V) + Stilde
        = Vᵀ * (M * Γ_inf + Γ_inf * M + S) * V := by
          rw [h1, h2]; simp only [Stilde, Matrix.mul_add, Matrix.add_mul]
      _ = 0 := by rw [hlyap, Matrix.mul_zero, Matrix.zero_mul]
  rw [negCorrEigenMatrix_diagonalize_drift s] at hconj
  have h00 : 2 * (-1 + s) * Γtilde 0 0 + Stilde 0 0 = 0 := by
    have := congrFun (congrFun hconj 0) 0
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.zero_apply] at this
    linarith
  have h11 : 2 * (-1 - s) * Γtilde 1 1 + Stilde 1 1 = 0 := by
    have := congrFun (congrFun hconj 1) 1
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.zero_apply] at this
    linarith
  have hS_diag := negCorrEigenMatrix_conj_noiseCov_diag c lam
  have hS_eq : S = !![lam ^ 2, -c * lam; -c * lam, 1] :=
    negCorrNoiseDiff_mul_transpose hc0 hc1 lam
  have hStilde00 : Stilde 0 0 = (lam ^ 2 - 2 * c * lam + 1) / 2 := by
    dsimp only [Stilde]; rw [hS_eq]; exact hS_diag.1
  have hStilde11 : Stilde 1 1 = (lam ^ 2 + 2 * c * lam + 1) / 2 := by
    dsimp only [Stilde]; rw [hS_eq]; exact hS_diag.2
  have htr : Γtilde.trace = Γ_inf.trace := by
    dsimp only [Γtilde]; rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
  have hs_ne1 : -1 + s ≠ 0 := by linarith
  have hs_ne2 : -1 - s ≠ 0 := by linarith
  have hs_ne3 : 1 - s ^ 2 ≠ 0 := by nlinarith
  have hΓ00 : Γtilde 0 0 = -Stilde 0 0 / (2 * (-1 + s)) := by field_simp [hs_ne1]; linarith
  have hΓ11 : Γtilde 1 1 = -Stilde 1 1 / (2 * (-1 - s)) := by field_simp [hs_ne2]; linarith
  change Γ_inf.trace = _
  rw [← htr, Matrix.trace_fin_two, hΓ00, hΓ11, hStilde00, hStilde11]
  field_simp [hs_ne1, hs_ne2, hs_ne3]; ring

/-- **Failure of monotonicity under negative spatial correlation (`main8.tex:1963-1965`)**:
for `0 < s < 1`, `0 < c < 1`, and `0 ≤ λ < c s`, the derivative of the stationary spatial
variance equals `(λ - c s) / (1 - s²) < 0`. -/
theorem deriv_spatialVariance_stationaryCovariance_negCorr_neg {s c : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hc0 : 0 < c) (hc1 : c < 1)
    {lam : ℝ} (hlam : lam < c * s) :
    deriv (fun lam' ↦ spatialVariance
      (stationaryCovariance 1 (negCorrDriftMatrix s) 0 (negCorrCovMatrix c) (negCorrForcing lam')))
      lam = (lam - c * s) / (1 - s ^ 2) ∧
    deriv (fun lam' ↦ spatialVariance
      (stationaryCovariance 1 (negCorrDriftMatrix s) 0 (negCorrCovMatrix c) (negCorrForcing lam')))
      lam < 0 := by
  have hfn : (fun lam' ↦ spatialVariance
      (stationaryCovariance 1 (negCorrDriftMatrix s) 0
        (negCorrCovMatrix c) (negCorrForcing lam'))) =
      fun lam' ↦ (lam' ^ 2 - 2 * c * s * lam' + 1) / (2 * (1 - s ^ 2)) :=
    funext fun lam' ↦ spatialVariance_stationaryCovariance_negCorr_eq hs0 hs1 hc0 hc1 lam'
  have hd : HasDerivAt (fun lam' ↦ (lam' ^ 2 - 2 * c * s * lam' + 1) / (2 * (1 - s ^ 2)))
      ((lam - c * s) / (1 - s ^ 2)) lam := by
    have hnum : HasDerivAt (fun lam' ↦ lam' ^ 2 - 2 * c * s * lam' + 1)
        (2 * lam - 2 * c * s) lam := by
      have h1 : HasDerivAt (fun lam' : ℝ ↦ lam' ^ 2) (2 * lam) lam :=
        (((hasDerivAt_id' lam).pow 2).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by simp)
      have h2 : HasDerivAt (fun lam' : ℝ ↦ 2 * c * s * lam') (2 * c * s) lam := by
        simpa using (hasDerivAt_id' lam).const_mul (2 * c * s)
      simpa using (h1.sub h2).const_add (1 : ℝ)
    refine (hnum.div_const (2 * (1 - s ^ 2))).congr_deriv ?_
    have hs_ne : 1 - s ^ 2 ≠ 0 := by nlinarith
    field_simp [hs_ne]
  rw [hfn, hd.deriv]
  refine ⟨rfl, div_neg_of_neg_of_pos (sub_neg.mpr hlam) (by nlinarith)⟩

/-- Concrete parameter witness (`s = 1 / 2`, `c = 1 / 2`, `λ = 1 / 8`) demonstrating strict
decrease `∂_λ Var_sp(Γ_∞^λ) = -1 / 6 < 0` when `C` has a negative off-diagonal entry. -/
theorem exists_negCorr_spatialVariance_decreasing :
    ∃ s c lam : ℝ,
      0 < s ∧ s < 1 ∧ 0 < c ∧ c < 1 ∧ 0 ≤ lam ∧ lam < c * s ∧
      deriv (fun lam' ↦ spatialVariance
        (stationaryCovariance 1 (negCorrDriftMatrix s) 0
          (negCorrCovMatrix c) (negCorrForcing lam')))
        lam < 0 := by
  refine ⟨1 / 2, 1 / 2, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  exact (deriv_spatialVariance_stationaryCovariance_negCorr_neg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

end NegativeCorrelationCounterexample

end Papers.arxiv_2603_01617

end
end
