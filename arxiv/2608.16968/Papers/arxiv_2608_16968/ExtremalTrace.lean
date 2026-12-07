module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, Mikhail S. Arbatskiy,
   Dmitriy E. Balandin, Alexey V. Churov, "Diagonal Multi-omics Integration of Heterogeneous
   Datasets", arXiv:2608.16968 (v2), https://arxiv.org/abs/2608.16968. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KNumericalRange.BergerConvexity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2608_16968.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Extremal Trace Problems, Stationarity, Spectral Pencils, and Local Analyticity

Formalization of the extremal trace optimization problems, metric gap, first-order stationarity,
spectral pencil reduction, global analytic unordered eigenvalue branches, local analytic simple
eigenpairs, trace derivative, and strict concavity of the bottom envelope under standard Lean
axioms.

## Main declarations

- `problemPISet`, `problemPIISet`, `metricGap`, `metricGap_le_two_mul_sqrt_div`:
  solution sets of the minimum/maximum trace modulus problems and metric gap stability bound.
- `exists_mem_problemPISet`, `exists_mem_problemPIISet`, `theorem_one_repaired`,
  `theorem_one_scalar_connection`, `ambient_stationarity_of_isLocalExtr`:
  existence of extrema and first-order stationarity (projected on `R(L)` or unprojected).
- `scaledSectorialPencil`, `generalized_eigenvector_iff_scaledSectorialPencil`,
  `finrank_range_sectorialHermitian`, `finrank_range_scaledSectorialPencil`:
  square-root pencil normalization and exact positive rank `n - 1`.
- `subspaceCompressedPencil`, `subspaceBottomEnvelope`, `subspaceTopEnvelope`,
  `lemma_two_global_analytic_eigenvalues`, `lemma_two_subspace_global_analytic_eigenvalues`,
  `lemma_two_subspace_local_analytic_eigenvector`, `lemma_two_local_analytic_eigenvector`,
  `hasDerivAt_sectorial_trace_of_differentiable`, `deriv_sectorial_trace_eq_zero_iff_arg`,
  `exists_arg_coupledTrace_eq_on_interval`, `subspace_antiSupport_strictConcave_unique_max`:
  compressed subspace pencil, global real-analytic unordered eigenvalue branches, local analytic
  simple eigenpairs, trace derivative, argument fixed point, and strict concavity.

## Source correspondence

`Kukushkin.tex` (`arXiv:2608.16968v2`), Section 3 (`Kukushkin.tex:310–528`):
- Eq. (3)–(4) (`Kukushkin.tex:311–336`): `problemPISet`, `problemPIISet`, `metricGap`,
  `metricGap_le_two_mul_sqrt_div`.
- Theorem 1 (`Kukushkin.tex:401–405`) and Eq. (5)–(8) (`Kukushkin.tex:402–417`):
  `exists_mem_problemPISet`, `exists_mem_problemPIISet`, `theorem_one_repaired`,
  `theorem_one_scalar_connection`, `scaledSectorialPencil`, `finrank_range_scaledSectorialPencil`.
- Lemma 2 (`Kukushkin.tex:467–511`) and Eq. (9) (`Kukushkin.tex:469–470`):
  `lemma_two_global_analytic_eigenvalues`, `lemma_two_subspace_global_analytic_eigenvalues`,
  `lemma_two_local_analytic_eigenvector`, `lemma_two_subspace_local_analytic_eigenvector`,
  `hasDerivAt_sectorial_trace_of_differentiable`, `deriv_sectorial_trace_eq_zero_iff_arg`,
  `exists_arg_coupledTrace_eq_on_interval`, `subspace_antiSupport_strictConcave_unique_max`.
-/

public section

noncomputable section

open Complex Matrix Set Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder Real

namespace Papers.arxiv_2608_16968

/-! ### 1. Optimization Sets PI / PII and Metric Gap -/

section OptimizationAndMetricGap

/-- Solution set of the minimum coupled trace modulus problem on `coupledStiefelSet W ζ m`. -/
def problemPISet {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    Set (Matrix (Fin n) (Fin m) ℂ) :=
  {X₀ ∈ coupledStiefelSet W ζ m |
    ∀ X ∈ coupledStiefelSet W ζ m, ‖coupledTrace W X₀‖ ≤ ‖coupledTrace W X‖}

/-- Definitional expansion of `problemPISet`. -/
theorem problemPISet_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    problemPISet W ζ m = {X₀ ∈ coupledStiefelSet W ζ m |
      ∀ X ∈ coupledStiefelSet W ζ m, ‖coupledTrace W X₀‖ ≤ ‖coupledTrace W X‖} := by rfl

/-- Membership criterion for `problemPISet`. -/
@[simp, grind =]
theorem mem_problemPISet_iff {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    {X₀ : Matrix (Fin n) (Fin m) ℂ} :
    X₀ ∈ problemPISet W ζ m ↔ X₀ ∈ coupledStiefelSet W ζ m ∧
      ∀ X ∈ coupledStiefelSet W ζ m, ‖coupledTrace W X₀‖ ≤ ‖coupledTrace W X‖ := Iff.rfl

/-- Solution set of the maximum coupled trace modulus problem on `coupledStiefelSet W ζ m`. -/
def problemPIISet {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    Set (Matrix (Fin n) (Fin m) ℂ) :=
  {X₀ ∈ coupledStiefelSet W ζ m |
    ∀ X ∈ coupledStiefelSet W ζ m, ‖coupledTrace W X‖ ≤ ‖coupledTrace W X₀‖}

/-- Definitional expansion of `problemPIISet`. -/
theorem problemPIISet_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    problemPIISet W ζ m = {X₀ ∈ coupledStiefelSet W ζ m |
      ∀ X ∈ coupledStiefelSet W ζ m, ‖coupledTrace W X‖ ≤ ‖coupledTrace W X₀‖} := by rfl

/-- Membership criterion for `problemPIISet`. -/
@[simp, grind =]
theorem mem_problemPIISet_iff {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    {X₀ : Matrix (Fin n) (Fin m) ℂ} :
    X₀ ∈ problemPIISet W ζ m ↔ X₀ ∈ coupledStiefelSet W ζ m ∧
      ∀ X ∈ coupledStiefelSet W ζ m, ‖coupledTrace W X‖ ≤ ‖coupledTrace W X₀‖ := Iff.rfl

/-- Every element of `problemPISet W ζ m` is a global minimizer on `coupledStiefelSet W ζ m`. -/
theorem isMinOn_of_mem_problemPISet {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    {X₀ : Matrix (Fin n) (Fin m) ℂ} (hX₀ : X₀ ∈ problemPISet W ζ m) :
    IsMinOn (fun X ↦ ‖coupledTrace W X‖) (coupledStiefelSet W ζ m) X₀ :=
  fun _ hX ↦ (mem_problemPISet_iff.mp hX₀).2 _ hX

/-- Every element of `problemPIISet W ζ m` is a global maximizer on `coupledStiefelSet W ζ m`. -/
theorem isMaxOn_of_mem_problemPIISet {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    {X₀ : Matrix (Fin n) (Fin m) ℂ} (hX₀ : X₀ ∈ problemPIISet W ζ m) :
    IsMaxOn (fun X ↦ ‖coupledTrace W X‖) (coupledStiefelSet W ζ m) X₀ :=
  fun _ hX ↦ (mem_problemPIISet_iff.mp hX₀).2 _ hX

open scoped Matrix.Norms.L2Operator in
/-- The metric gap `‖(X₁ - X₂)ᵀ‖` in the Euclidean operator norm from `ℂⁿ` to `ℂᵐ`. -/
def metricGap {n m : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin m) ℂ) : ℝ := ‖(X₁ - X₂)ᵀ‖

open scoped Matrix.Norms.L2Operator in
/-- Definitional expansion of `metricGap`. -/
theorem metricGap_def {n m : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin m) ℂ) :
    metricGap X₁ X₂ = ‖(X₁ - X₂)ᵀ‖ := by rfl

/-- `metricGap` is nonnegative. -/
theorem metricGap_nonneg {n m : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin m) ℂ) : 0 ≤ metricGap X₁ X₂ := by
  open scoped Matrix.Norms.L2Operator in exact norm_nonneg _

/-- `metricGap` is symmetric in its two arguments. -/
theorem metricGap_symm {n m : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin m) ℂ) :
    metricGap X₁ X₂ = metricGap X₂ X₁ := by
  open scoped Matrix.Norms.L2Operator in
  rw [metricGap_def, metricGap_def, Matrix.transpose_sub, norm_sub_rev, ← Matrix.transpose_sub]

/-- `metricGap X₁ X₂ = 0` if and only if `X₁ = X₂`. -/
theorem metricGap_eq_zero_iff {n m : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin m) ℂ) :
    metricGap X₁ X₂ = 0 ↔ X₁ = X₂ := by
  open scoped Matrix.Norms.L2Operator in
  rw [metricGap_def, norm_eq_zero, Matrix.transpose_eq_zero, sub_eq_zero]

/-- The metric gap is bounded above by the Frobenius norm of `X₁ - X₂`. -/
theorem metricGap_le_sqrt_sum_norm_sq {n m : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin m) ℂ) :
    metricGap X₁ X₂ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖(X₁ - X₂) i j‖ ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  rw [metricGap_def, Matrix.l2_opNorm_def]
  let C : ℝ := Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖(X₁ - X₂) i j‖ ^ 2)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  change ‖((X₁ - X₂)ᵀ).toEuclideanLin x‖ ≤ C * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  have hsq_C : C ^ 2 = ∑ i : Fin n, ∑ j : Fin m, ‖(X₁ - X₂) i j‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [mul_pow, hsq_C, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ j : Fin m, ‖((X₁ - X₂)ᵀ).toEuclideanLin x j‖ ^ 2 ≤
      (∑ i : Fin n, ‖(X₁ - X₂) i j‖ ^ 2) * ∑ i : Fin n, ‖x i‖ ^ 2 := fun j ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have htri : ‖∑ i : Fin n, (X₁ - X₂) i j * x i‖ ≤ ∑ i : Fin n, ‖(X₁ - X₂) i j‖ * ‖x i‖ := by
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun i ↦ (X₁ - X₂) i j * x i)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖(X₁ - X₂) i j‖) (fun i ↦ ‖x i‖))
  calc ∑ j : Fin m, ‖((X₁ - X₂)ᵀ).toEuclideanLin x j‖ ^ 2
      ≤ ∑ j : Fin m, (∑ i : Fin n, ‖(X₁ - X₂) i j‖ ^ 2) * ∑ i : Fin n, ‖x i‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hrow j
    _ = (∑ i : Fin n, ∑ j : Fin m, ‖(X₁ - X₂) i j‖ ^ 2) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_comm]

/-- Frobenius stability bound for the metric gap on `ambientStiefelSet W ζ m`:
`metricGap X₁ X₂ ≤ 2 * √(m / λ_min(T_ζ))`. -/
theorem metricGap_le_two_mul_sqrt_div_of_mem_ambientStiefelSet {n m : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {X₁ X₂ : Matrix (Fin n) (Fin m) ℂ}
    (hX₁ : X₁ ∈ ambientStiefelSet W ζ m) (hX₂ : X₂ ∈ ambientStiefelSet W ζ m) :
    metricGap X₁ X₂ ≤ 2 * Real.sqrt ((m : ℝ) /
      hT.isHermitian.eigenvalues₀ ⟨n - 1, by simp [Nat.sub_lt hn zero_lt_one]⟩) := by
  open scoped Matrix.Norms.Frobenius in
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let lam_min : ℝ :=
    hT.isHermitian.eigenvalues₀ ⟨n - 1, by simp [Nat.sub_lt hn zero_lt_one]⟩
  rw [ambientStiefelSet_def] at hX₁ hX₂
  have h1 : ‖X₁‖ ≤ Real.sqrt ((m : ℝ) / lam_min) := Real.le_sqrt_of_sq_le <| by
    simpa [lam_min] using Matrix.frobenius_norm_sq_le_of_mem_weightedComplexStiefelSet hT hX₁
  have h2 : ‖X₂‖ ≤ Real.sqrt ((m : ℝ) / lam_min) := Real.le_sqrt_of_sq_le <| by
    simpa [lam_min] using Matrix.frobenius_norm_sq_le_of_mem_weightedComplexStiefelSet hT hX₂
  have hfrob : Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖(X₁ - X₂) i j‖ ^ 2) = ‖X₁ - X₂‖ := by
    have hsq := Matrix.frobenius_norm_sq_eq_sum_normSq (X₁ - X₂)
    simp_rw [Complex.normSq_eq_norm_sq] at hsq; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  exact (metricGap_le_sqrt_sum_norm_sq X₁ X₂).trans
    (hfrob ▸ (norm_sub_le X₁ X₂).trans (by linarith))

/-- Frobenius stability bound for the metric gap on `coupledStiefelSet W ζ m`:
`metricGap X₁ X₂ ≤ 2 * √(m / λ_min(T_ζ))`. -/
theorem metricGap_le_two_mul_sqrt_div {n m : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {X₁ X₂ : Matrix (Fin n) (Fin m) ℂ}
    (hX₁ : X₁ ∈ coupledStiefelSet W ζ m) (hX₂ : X₂ ∈ coupledStiefelSet W ζ m) :
    metricGap X₁ X₂ ≤ 2 * Real.sqrt ((m : ℝ) /
      hT.isHermitian.eigenvalues₀ ⟨n - 1, by simp [Nat.sub_lt hn zero_lt_one]⟩) :=
  metricGap_le_two_mul_sqrt_div_of_mem_ambientStiefelSet hn hT
    (mem_ambientStiefelSet_iff.mpr (mem_coupledStiefelSet_iff.mp hX₁).2)
    (mem_ambientStiefelSet_iff.mpr (mem_coupledStiefelSet_iff.mp hX₂).2)

end OptimizationAndMetricGap

/-! ### 2. Existence, Stationarity, and Generalized Spectral Pencil Reduction -/

section ExistenceStationarityPencil

private lemma continuous_norm_coupledTrace {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun X : Matrix (Fin n) (Fin m) ℂ ↦ ‖coupledTrace W X‖) := by
  simp_rw [coupledTrace_def]
  exact (((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
    continuous_id).matrix_trace).norm

/-- Existence of a minimizer in `problemPISet W ζ m` under `1 ≤ n` and `m < n`. -/
theorem exists_mem_problemPISet {n m : ℕ} (hn : 1 ≤ n) (hm : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) :
    (problemPISet W ζ m).Nonempty := by
  obtain ⟨X₀, hX₀, hmin⟩ := (isCompact_coupledStiefelSet (m := m) hT).exists_isMinOn
    (nonempty_coupledStiefelSet_of_lt hn hm hW hT) (continuous_norm_coupledTrace W).continuousOn
  exact ⟨X₀, hX₀, fun _ hX ↦ hmin hX⟩

/-- Existence of a maximizer in `problemPIISet W ζ m` under `1 ≤ n` and `m < n`. -/
theorem exists_mem_problemPIISet {n m : ℕ} (hn : 1 ≤ n) (hm : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) :
    (problemPIISet W ζ m).Nonempty := by
  obtain ⟨X₀, hX₀, hmax⟩ := (isCompact_coupledStiefelSet (m := m) hT).exists_isMaxOn
    (nonempty_coupledStiefelSet_of_lt hn hm hW hT) (continuous_norm_coupledTrace W).continuousOn
  exact ⟨X₀, hX₀, fun _ hX ↦ hmax hX⟩

/-- Existence and projected first-order Riemannian stationarity on `coupledStiefelSet W ζ m`. -/
theorem theorem_one_repaired {n m : ℕ} (hn : 1 ≤ n) (hm : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef)
    {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) :
    (problemPISet W ζ m).Nonempty ∧ (problemPIISet W ζ m).Nonempty ∧
      ∀ X₀ ∈ coupledStiefelSet W ζ m,
        IsLocalExtrOn (fun X ↦ ‖coupledTrace W X‖) (coupledStiefelSet W ζ m) X₀ →
          let P := V * Vᴴ
          let H := eulerHermitian W X₀
          let T := connectionMatrix W ζ
          P * (H * X₀ - T * X₀ * (X₀ᴴ * H * X₀)) = 0 ∧
            ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ, ∃ lam : Fin m → ℝ,
              X₀ * Q ∈ coupledStiefelSet W ζ m ∧
              P * (H * (X₀ * Q) - T * (X₀ * Q) * Matrix.diagonal (fun j ↦ (lam j : ℂ))) = 0 := by
  refine ⟨exists_mem_problemPISet hn hm hW hT, exists_mem_problemPIISet hn hm hW hT, ?_⟩
  intro X₀ hX₀ hextr
  rw [coupledStiefelSet_def] at hX₀
  simp_rw [coupledTrace_def, coupledStiefelSet_def] at hextr
  simpa only [coupledTrace_def, eulerHermitian_def, ← coupledStiefelSet_def] using
    Matrix.subspace_weighted_stationarity_of_isLocalExtr hT (coupledLaplacian W) hV hrange
      hX₀ hextr

/-- The adjoint `(coupledLaplacian W)ᴴ` maps every vector into `R(L)`. -/
theorem coupledLaplacian_conjTranspose_mapsTo_range {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (x : EuclideanSpace ℂ (Fin n)) :
    (coupledLaplacian W)ᴴ.toEuclideanLin x ∈
      LinearMap.range (coupledLaplacian W).toEuclideanLin := by
  rw [range_coupledLaplacian_eq_ker_orthogonal hW]; intro z hz
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    LinearMap.mem_ker.mp hz, inner_zero_left]

/-- An orthogonal frame projector `V * Vᴴ` fixes any matrix `M` whose columns lie in `range V`. -/
theorem frame_proj_mul_eq_self_of_col_mem_range {n m d : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ (Fin n))} {V : Matrix (Fin n) (Fin d) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin = S)
    {M : Matrix (Fin n) (Fin m) ℂ} (hM : ∀ j : Fin m, WithLp.toLp 2 (M.col j) ∈ S) :
    (V * Vᴴ) * M = M := by
  obtain ⟨Y, hVY⟩ := (Matrix.col_toLp_mem_range_toEuclideanLin_iff hV M).mp fun j ↦ hrange ▸ hM j
  calc (V * Vᴴ) * M = V * (Vᴴ * V) * Y := by rw [← hVY]; simp only [Matrix.mul_assoc]
    _ = M := by rw [Matrix.mem_stiefelSet_iff.mp hV, Matrix.mul_one, hVY]

private lemma eulerHermitian_mul_col_mem_range {n m k : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (X₀ : Matrix (Fin n) (Fin m) ℂ) {X : Matrix (Fin n) (Fin k) ℂ}
    (hX : ∀ j : Fin k, WithLp.toLp 2 (X.col j) ∈
      LinearMap.range (coupledLaplacian W).toEuclideanLin) (j : Fin k) :
    WithLp.toLp 2 ((eulerHermitian W X₀ * X).col j) ∈
      LinearMap.range (coupledLaplacian W).toEuclideanLin := by
  let S := LinearMap.range (coupledLaplacian W).toEuclideanLin
  rw [show WithLp.toLp 2 ((eulerHermitian W X₀ * X).col j) =
      star (coupledTrace W X₀) • (coupledLaplacian W).toEuclideanLin (WithLp.toLp 2 (X.col j)) +
      coupledTrace W X₀ • (coupledLaplacian W)ᴴ.toEuclideanLin (WithLp.toLp 2 (X.col j)) by
    ext i; simp only [eulerHermitian_def, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.col_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]]
  exact S.add_mem (S.smul_mem _ (coupledLaplacian_mapsTo_range W (hX j)))
    (S.smul_mem _ (coupledLaplacian_conjTranspose_mapsTo_range hW _))

/-- Right multiplication preserves column membership in any submodule `S`. -/
theorem mul_right_col_mem_range {n k l : ℕ} (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    {X : Matrix (Fin n) (Fin k) ℂ} (hX : ∀ j : Fin k, WithLp.toLp 2 (X.col j) ∈ S)
    (A : Matrix (Fin k) (Fin l) ℂ) (j : Fin l) :
    WithLp.toLp 2 ((X * A).col j) ∈ S := by
  rw [show WithLp.toLp 2 ((X * A).col j) = ∑ r : Fin k, A r j • WithLp.toLp 2 (X.col r) by
    ext i; simp [Matrix.mul_apply, Matrix.col_apply, mul_comm]]
  exact S.sum_mem fun r _ ↦ S.smul_mem _ (hX r)

/-- Every coupled weight matrix `W` admits an orthonormal frame `V` of size `n × (n - 1)` whose
columns span `R(L)`. -/
theorem exists_coupledLaplacian_range_frame {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) :
    ∃ V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ,
      LinearMap.range V.toEuclideanLin = LinearMap.range (coupledLaplacian W).toEuclideanLin := by
  let S := LinearMap.range (coupledLaplacian W).toEuclideanLin
  obtain ⟨V₀, hV₀, hrange₀⟩ := Matrix.exists_stiefelSet_range_eq S
  let e := (Fin.castOrderIso (finrank_range_coupledLaplacian hW).symm).toEquiv
  let V := V₀.submatrix id e
  refine ⟨V, ?_, ?_⟩
  · rw [Matrix.mem_stiefelSet_iff, show Vᴴ * V = (V₀ᴴ * V₀).submatrix e e by
      ext i j; simp [V, Matrix.mul_apply, Matrix.submatrix_apply],
      Matrix.mem_stiefelSet_iff.mp hV₀, Matrix.submatrix_one _ e.injective]
  · change LinearMap.range V.toEuclideanLin = S; rw [← hrange₀]; ext x; constructor
    · rintro ⟨y, rfl⟩; refine ⟨WithLp.toLp 2 (fun r ↦ y (e.symm r)), ?_⟩; ext i
      simp only [V, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (e.sum_comp (fun r ↦ V₀ i r * y (e.symm r))).symm.trans (by simp)
    · rintro ⟨y, rfl⟩; refine ⟨WithLp.toLp 2 (fun j ↦ y (e j)), ?_⟩; ext i
      simp only [V, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact e.sum_comp (fun r ↦ V₀ i r * y r)

private lemma col_mem_range_euler_sub_scalar_mul {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ} {c : ℝ}
    (hc : connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (X₀ X : Matrix (Fin n) (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ)
    (hcol : ∀ j : Fin m, WithLp.toLp 2 (X.col j) ∈
      LinearMap.range (coupledLaplacian W).toEuclideanLin) (j : Fin m) :
    WithLp.toLp 2 ((eulerHermitian W X₀ * X - connectionMatrix W ζ * X * A).col j) ∈
      LinearMap.range (coupledLaplacian W).toEuclideanLin := by
  let S := LinearMap.range (coupledLaplacian W).toEuclideanLin
  have h2 : WithLp.toLp 2 ((connectionMatrix W ζ * X * A).col j) ∈ S := by
    rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      show WithLp.toLp 2 (((c : ℂ) • (X * A)).col j) =
        (c : ℂ) • WithLp.toLp 2 ((X * A).col j) from rfl]
    exact S.smul_mem _ (mul_right_col_mem_range S hcol A j)
  exact S.sub_mem (eulerHermitian_mul_col_mem_range hW X₀ hcol j) h2

/-- Unprojected first-order stationarity on `coupledStiefelSet W ζ m` when `T_ζ = c I`. -/
theorem theorem_one_scalar_connection {n m : ℕ} (hn : 1 ≤ n) (hm : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {c : ℝ}
    (hc : connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    {X₀ : Matrix (Fin n) (Fin m) ℂ} (hX₀ : X₀ ∈ coupledStiefelSet W ζ m)
    (hextr : IsLocalExtrOn (fun X ↦ ‖coupledTrace W X‖) (coupledStiefelSet W ζ m) X₀) :
    let H := eulerHermitian W X₀
    let T := connectionMatrix W ζ
    H * X₀ - T * X₀ * (X₀ᴴ * H * X₀) = 0 ∧
      ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ, ∃ lam : Fin m → ℝ,
        X₀ * Q ∈ coupledStiefelSet W ζ m ∧
        H * (X₀ * Q) - T * (X₀ * Q) * Matrix.diagonal (fun j ↦ (lam j : ℂ)) = 0 := by
  obtain ⟨V, hV, hrange⟩ := exists_coupledLaplacian_range_frame hW
  obtain ⟨-, -, hstat⟩ := theorem_one_repaired hn hm hW hT hV hrange
  obtain ⟨hP0, Q, hQ, lam, hXQ, hP1⟩ := hstat X₀ hX₀ hextr
  refine ⟨(frame_proj_mul_eq_self_of_col_mem_range hV hrange
      (col_mem_range_euler_sub_scalar_mul hW hc X₀ X₀ _
        (mem_coupledStiefelSet_iff.mp hX₀).1)).symm.trans hP0,
    Q, hQ, lam, hXQ,
    (frame_proj_mul_eq_self_of_col_mem_range hV hrange
      (col_mem_range_euler_sub_scalar_mul hW hc X₀ (X₀ * Q) _
        (mem_coupledStiefelSet_iff.mp hXQ).1)).symm.trans hP1⟩

/-- Unprojected first-order stationarity on the ambient Stiefel set `ambientStiefelSet W ζ m`. -/
theorem ambient_stationarity_of_isLocalExtr {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {X₀ : Matrix (Fin n) (Fin m) ℂ} (hX₀ : X₀ ∈ ambientStiefelSet W ζ m)
    (hextr : IsLocalExtrOn (fun X ↦ ‖coupledTrace W X‖) (ambientStiefelSet W ζ m) X₀) :
    let H := eulerHermitian W X₀
    let T := connectionMatrix W ζ
    H * X₀ = T * X₀ * (X₀ᴴ * H * X₀) ∧
      ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ, ∃ lam : Fin m → ℝ,
        X₀ * Q ∈ ambientStiefelSet W ζ m ∧
        H * (X₀ * Q) = T * (X₀ * Q) * Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
  rw [ambientStiefelSet_def] at hX₀
  simp_rw [coupledTrace_def, ambientStiefelSet_def] at hextr
  simpa only [coupledTrace_def, eulerHermitian_def, ← ambientStiefelSet_def] using
    Matrix.weighted_stationarity_of_isLocalExtr hT (coupledLaplacian W) hX₀ hextr

/-- The square-root-normalized Hermitian pencil `T(θ) = T_ζ^{-1/2} Ψ(θ) T_ζ^{-1/2}`. -/
def scaledSectorialPencil {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (CFC.sqrt (connectionMatrix W ζ))⁻¹ * sectorialHermitian W θ *
    (CFC.sqrt (connectionMatrix W ζ))⁻¹

/-- Definitional expansion of `scaledSectorialPencil`. -/
theorem scaledSectorialPencil_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (θ : ℝ) :
    scaledSectorialPencil W ζ θ =
      (CFC.sqrt (connectionMatrix W ζ))⁻¹ * sectorialHermitian W θ *
        (CFC.sqrt (connectionMatrix W ζ))⁻¹ := by rfl

/-- `scaledSectorialPencil W ζ θ` is Hermitian for every `θ : ℝ`. -/
theorem isHermitian_scaledSectorialPencil {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (θ : ℝ) : (scaledSectorialPencil W ζ θ).IsHermitian :=
  Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt (isHermitian_sectorialHermitian W θ)
    (connectionMatrix W ζ)

/-- Equivalence between `Ψ(θ) e = μ T_ζ e` and `T(θ) (√T_ζ e) = μ (√T_ζ e)`. -/
theorem generalized_eigenvector_iff_scaledSectorialPencil {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    (θ : ℝ) (e : Fin n → ℂ) (μ : ℂ) :
    sectorialHermitian W θ *ᵥ e = μ • (connectionMatrix W ζ *ᵥ e) ↔
      scaledSectorialPencil W ζ θ *ᵥ (CFC.sqrt (connectionMatrix W ζ) *ᵥ e) =
        μ • (CFC.sqrt (connectionMatrix W ζ) *ᵥ e) :=
  Matrix.mulVec_eq_smul_posDef_iff (sectorialHermitian W θ) hT e μ

/-- For `θ ∈ [0, π / 2]`, the range of `sectorialHermitian W θ` has dimension `n - 1`. -/
theorem finrank_range_sectorialHermitian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    Module.finrank ℂ (LinearMap.range (sectorialHermitian W θ).toEuclideanLin) = n - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (sectorialHermitian W θ).toEuclideanLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (coupledLaplacian W).toEuclideanLin
  rw [ker_sectorialHermitian_eq_ker_coupledLaplacian hW hθ] at h1
  rw [finrank_range_coupledLaplacian hW] at h2; omega

/-- For `θ ∈ [0, π / 2]` and `(connectionMatrix W ζ).PosDef`, the range of
`scaledSectorialPencil W ζ θ` has dimension `n - 1`. -/
theorem finrank_range_scaledSectorialPencil {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    Module.finrank ℂ (LinearMap.range (scaledSectorialPencil W ζ θ).toEuclideanLin) = n - 1 := by
  let Sinv := (CFC.sqrt (connectionMatrix W ζ))⁻¹
  have hdet : Sinv.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Sinv).mp
    (Matrix.isUnit_nonsing_inv_iff.2 (hT.isStrictlyPositive.isUnit_cfcSqrt _))).ne_zero
  let e := Matrix.toEuclideanCLE Sinv hdet
  have hlin : (scaledSectorialPencil W ζ θ).toEuclideanLin =
      (e : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
        (sectorialHermitian W θ).toEuclideanLin ∘ₗ
        (e : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    ext x i
    simp [e, scaledSectorialPencil_def, Sinv, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hlin, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range e.toLinearEquiv,
    Submodule.map_top, LinearEquiv.finrank_map_eq e.toLinearEquiv,
    finrank_range_sectorialHermitian hW hθ]

end ExistenceStationarityPencil

/-! ### 3. Compressed Subspace Pencil, Local Analytic Eigenpairs, and Concavity -/

section SubspacePencilAndLemmaTwo

/-- Compressed square-root-normalized Hermitian pencil on the range of an orthonormal frame `V`:
`T_V(θ) = (Vᴴ T_ζ V)^{-1/2} (Vᴴ Ψ(θ) V) (Vᴴ T_ζ V)^{-1/2}`. -/
def subspaceCompressedPencil {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin d) ℂ) (θ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  (CFC.sqrt (Vᴴ * connectionMatrix W ζ * V))⁻¹ * (Vᴴ * sectorialHermitian W θ * V) *
    (CFC.sqrt (Vᴴ * connectionMatrix W ζ * V))⁻¹

/-- Definitional expansion of `subspaceCompressedPencil`. -/
theorem subspaceCompressedPencil_def {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin d) ℂ) (θ : ℝ) :
    subspaceCompressedPencil W ζ V θ =
      (CFC.sqrt (Vᴴ * connectionMatrix W ζ * V))⁻¹ * (Vᴴ * sectorialHermitian W θ * V) *
        (CFC.sqrt (Vᴴ * connectionMatrix W ζ * V))⁻¹ := by rfl

/-- `Vᴴ * sectorialHermitian W θ * V` equals the sectorial Hermitian pencil of `Vᴴ * L * V`. -/
theorem conjTranspose_mul_sectorialHermitian_mul {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin d) ℂ) (θ : ℝ) :
    Vᴴ * sectorialHermitian W θ * V = (Vᴴ * coupledLaplacian W * V).sectorialPencilHerm θ := by
  rw [sectorialHermitian_def]
  exact Matrix.conjTranspose_mul_sectorialPencilHerm_mul V (coupledLaplacian W) θ

/-- `subspaceCompressedPencil W ζ V θ` is Hermitian for every `V` and `θ : ℝ`. -/
theorem isHermitian_subspaceCompressedPencil {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (ζ : Fin n → ℝ) (V : Matrix (Fin n) (Fin d) ℂ) (θ : ℝ) :
    (subspaceCompressedPencil W ζ V θ).IsHermitian :=
  Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
    (Matrix.isHermitian_conjTranspose_mul_mul V (isHermitian_sectorialHermitian W θ))
    (Vᴴ * connectionMatrix W ζ * V)

/-- Compression `Vᴴ * T_ζ * V` by an orthonormal frame `V` preserves positive definiteness. -/
theorem posDef_conjTranspose_mul_connectionMatrix_mul {n d : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {V : Matrix (Fin n) (Fin d) ℂ} (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin d) ℂ) :
    (Vᴴ * connectionMatrix W ζ * V).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_conjTranspose_mul_mul V hT.isHermitian) fun x hx ↦ ?_
  have hVx : V *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = (Vᴴ * V) *ᵥ x := by rw [Matrix.mem_stiefelSet_iff.mp hV, one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ x) := (mulVec_mulVec x Vᴴ V).symm
      _ = 0 := by rw [h0, mulVec_zero]
  have hdot : star x ⬝ᵥ ((Vᴴ * connectionMatrix W ζ * V) *ᵥ x) =
      star (V *ᵥ x) ⬝ᵥ (connectionMatrix W ζ *ᵥ (V *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]; simp [mulVec_mulVec]
  exact hdot ▸ (Matrix.posDef_iff_dotProduct_mulVec.mp hT).2 hVx

/-- Bottom-`m` subspace Ky Fan envelope `(1 / 2) * ∑ i, λ_{d - 1 - i}(T_V(θ))`. -/
def subspaceBottomEnvelope {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin d) ℂ) (m : ℕ) (hm : m ≤ d) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, (isHermitian_subspaceCompressedPencil W ζ V θ).eigenvalues₀
    ((Fin.castLE (by simp [hm]) i).rev)

/-- Definitional expansion of `subspaceBottomEnvelope`. -/
theorem subspaceBottomEnvelope_def {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin d) ℂ) (m : ℕ) (hm : m ≤ d) (θ : ℝ) :
    subspaceBottomEnvelope W ζ V m hm θ =
      (1 / 2 : ℝ) * ∑ i : Fin m, (isHermitian_subspaceCompressedPencil W ζ V θ).eigenvalues₀
        ((Fin.castLE (by simp [hm]) i).rev) := by rfl

/-- Top-`m` subspace Ky Fan envelope `(1 / 2) * ∑ i, λ_i(T_V(θ))`. -/
def subspaceTopEnvelope {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin d) ℂ) (m : ℕ) (hm : m ≤ d) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, (isHermitian_subspaceCompressedPencil W ζ V θ).eigenvalues₀
    (Fin.castLE (by simp [hm]) i)

/-- Definitional expansion of `subspaceTopEnvelope`. -/
theorem subspaceTopEnvelope_def {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin d) ℂ) (m : ℕ) (hm : m ≤ d) (θ : ℝ) :
    subspaceTopEnvelope W ζ V m hm θ =
      (1 / 2 : ℝ) * ∑ i : Fin m, (isHermitian_subspaceCompressedPencil W ζ V θ).eigenvalues₀
        (Fin.castLE (by simp [hm]) i) := by rfl

private lemma analyticOnNhd_sectorialHermitian_entry {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    AnalyticOnNhd ℝ (fun θ ↦ sectorialHermitian W θ i j) univ := fun θ _ ↦ by
  rw [show (fun t : ℝ ↦ sectorialHermitian W t i j) = fun t : ℝ ↦
      Complex.exp (-(t : ℂ) * Complex.I) * coupledLaplacian W i j +
        Complex.exp ((t : ℂ) * Complex.I) * (coupledLaplacian W)ᴴ i j by
    ext t; simp [sectorialHermitian_apply]]
  exact (((analyticAt_cexp.restrictScalars).comp
      (((Complex.ofRealCLM.analyticAt θ).neg).mul analyticAt_const)).mul analyticAt_const).add
    (((analyticAt_cexp.restrictScalars).comp
      ((Complex.ofRealCLM.analyticAt θ).mul analyticAt_const)).mul analyticAt_const)

private lemma analyticOnNhd_conj_mul_sectorialHermitian_entry {n d : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (L : Matrix (Fin d) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin d) ℂ) (i j : Fin d) :
    AnalyticOnNhd ℝ (fun θ ↦ (L * sectorialHermitian W θ * R) i j) univ := fun θ _ ↦ by
  rw [show (fun t ↦ (L * sectorialHermitian W t * R) i j) = fun t ↦
      ∑ a : Fin n, ∑ b : Fin n, L i a * sectorialHermitian W t a b * R b j by
    ext t; simp only [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm]
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ ↦ Finset.analyticAt_fun_sum Finset.univ
    fun b _ ↦ (analyticAt_const.mul (analyticOnNhd_sectorialHermitian_entry W a b θ trivial)).mul
      analyticAt_const

/-- Global real-analytic factorization of the characteristic polynomial of the compressed
subspace Hermitian pencil `subspaceCompressedPencil W ζ V θ` across all of `ℝ` (Rellich's
theorem). -/
theorem lemma_two_subspace_global_analytic_eigenvalues {n d : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (V : Matrix (Fin n) (Fin d) ℂ) :
    ∃ μ : Fin d → ℝ → ℝ, (∀ i : Fin d, AnalyticOnNhd ℝ (μ i) univ) ∧
      ∀ θ : ℝ, (subspaceCompressedPencil W ζ V θ).charpoly =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C ((μ i θ : ℝ) : ℂ)) := by
  let SV := CFC.sqrt (Vᴴ * connectionMatrix W ζ * V)
  have hA : ∀ i j : Fin d,
      AnalyticOnNhd ℝ (fun θ ↦ subspaceCompressedPencil W ζ V θ i j) univ := fun i j θ _ ↦ by
    have hmul := analyticOnNhd_conj_mul_sectorialHermitian_entry W (SV⁻¹ * Vᴴ) (V * SV⁻¹) i j θ
      trivial
    have heq : (fun t ↦ subspaceCompressedPencil W ζ V t i j) =
        fun t ↦ ((SV⁻¹ * Vᴴ) * sectorialHermitian W t * (V * SV⁻¹)) i j := by
      ext t; simp [subspaceCompressedPencil_def, SV, Matrix.mul_assoc]
    rwa [heq]
  exact RobustControl.exists_analyticOnNhd_charpoly_eq_prod_univ hA
    (isHermitian_subspaceCompressedPencil W ζ V)

/-- Global real-analytic factorization of the characteristic polynomial of the scaled Hermitian
pencil `scaledSectorialPencil W ζ θ` across all of `ℝ` (Rellich's theorem). -/
theorem lemma_two_global_analytic_eigenvalues {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) :
    ∃ μ : Fin n → ℝ → ℝ, (∀ i : Fin n, AnalyticOnNhd ℝ (μ i) univ) ∧
      ∀ θ : ℝ, (scaledSectorialPencil W ζ θ).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C ((μ i θ : ℝ) : ℂ)) := by
  have hA : ∀ i j : Fin n,
      AnalyticOnNhd ℝ (fun θ ↦ scaledSectorialPencil W ζ θ i j) univ := fun i j θ _ ↦
    analyticOnNhd_conj_mul_sectorialHermitian_entry W
      (CFC.sqrt (connectionMatrix W ζ))⁻¹ (CFC.sqrt (connectionMatrix W ζ))⁻¹ i j θ trivial
  exact RobustControl.exists_analyticOnNhd_charpoly_eq_prod_univ hA
    (isHermitian_scaledSectorialPencil W ζ)

/-- Local real-analytic continuation of a simple generalized eigenpair on the range `R(L)`
along an orthonormal frame `V` spanning `R(L)`. -/
theorem lemma_two_subspace_local_analytic_eigenvector {n d : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {V : Matrix (Fin n) (Fin d) ℂ} (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin d) ℂ)
    {θ₀ μ₀ : ℝ}
    (hsimple : Polynomial.rootMultiplicity (μ₀ : ℂ)
      (subspaceCompressedPencil W ζ V θ₀).charpoly = 1) :
    ∃ (U : Set ℝ) (μ : ℝ → ℝ) (y : ℝ → (Fin d → ℂ)),
      IsOpen U ∧ θ₀ ∈ U ∧ μ θ₀ = μ₀ ∧ AnalyticOnNhd ℝ μ U ∧
      (∀ i : Fin d, AnalyticOnNhd ℝ (fun θ ↦ y θ i) U) ∧
      ∀ θ ∈ U, (Vᴴ * sectorialHermitian W θ * V) *ᵥ y θ =
          (μ θ : ℂ) • ((Vᴴ * connectionMatrix W ζ * V) *ᵥ y θ) ∧
        star (V *ᵥ y θ) ⬝ᵥ (connectionMatrix W ζ *ᵥ (V *ᵥ y θ)) = 1 := by
  let TV := Vᴴ * connectionMatrix W ζ * V
  have hTV : TV.PosDef := posDef_conjTranspose_mul_connectionMatrix_mul hT hV
  let SV := CFC.sqrt TV
  have hA : ∀ i j : Fin d,
      AnalyticOnNhd ℝ (fun θ ↦ subspaceCompressedPencil W ζ V θ i j) univ := fun i j θ _ ↦ by
    have hmul := analyticOnNhd_conj_mul_sectorialHermitian_entry W (SV⁻¹ * Vᴴ) (V * SV⁻¹) i j θ
      trivial
    have heq : (fun t ↦ subspaceCompressedPencil W ζ V t i j) =
        fun t ↦ ((SV⁻¹ * Vᴴ) * sectorialHermitian W t * (V * SV⁻¹)) i j := by
      ext t; simp [subspaceCompressedPencil_def, TV, SV, Matrix.mul_assoc]
    rwa [heq]
  obtain ⟨U, μ, _P, v, hU_open, hθ₀U, hμ₀, hμ_ana, _hP_ana, hv_ana, _hP_props, hv_eig⟩ :=
    Matrix.exists_analyticOnNhd_simpleEigenprojection_at hA
      (isHermitian_subspaceCompressedPencil W ζ V) hsimple
  let y : ℝ → (Fin d → ℂ) := fun θ ↦ SV⁻¹ *ᵥ v θ
  have hy_ana : ∀ i : Fin d, AnalyticOnNhd ℝ (fun θ ↦ y θ i) U := fun i θ hθ ↦ by
    rw [show (fun t ↦ y t i) = fun t ↦ ∑ j : Fin d, SV⁻¹ i j * v t j by
      ext t; simp [y, Matrix.mulVec, dotProduct]]
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_const.mul (hv_ana j θ hθ)
  have hSV_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg TV)).isHermitian
  have hSV_unit : IsUnit SV.det :=
    (Matrix.isUnit_iff_isUnit_det SV).mp (Matrix.posDef_cfcSqrt_of_posDef hTV).2
  refine ⟨U, μ, y, hU_open, hθ₀U, hμ₀, hμ_ana, hy_ana, fun θ hθ ↦ ?_⟩
  have hSVy : SV *ᵥ y θ = v θ := by
    dsimp only [y]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hSV_unit, one_mulVec]
  refine ⟨(Matrix.mulVec_eq_smul_posDef_iff _ hTV _ _).mpr (hSVy ▸ (hv_eig θ hθ).1), ?_⟩
  have hdotV : star (V *ᵥ y θ) ⬝ᵥ (connectionMatrix W ζ *ᵥ (V *ᵥ y θ)) =
      star (y θ) ⬝ᵥ (TV *ᵥ y θ) := by
    dsimp only [TV]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  calc star (V *ᵥ y θ) ⬝ᵥ (connectionMatrix W ζ *ᵥ (V *ᵥ y θ))
      = star (y θ) ⬝ᵥ (SV *ᵥ (SV *ᵥ y θ)) := by
        rw [hdotV, ← CFC.sqrt_mul_sqrt_self TV hTV.posSemidef.nonneg, ← mulVec_mulVec]
    _ = (star (y θ) ᵥ* SVᴴ) ⬝ᵥ (SV *ᵥ y θ) := by rw [Matrix.dotProduct_mulVec, hSV_herm.eq]
    _ = star (v θ) ⬝ᵥ v θ := by rw [← Matrix.star_mulVec, hSVy]
    _ = 1 := (hv_eig θ hθ).2

/-- Local real-analytic continuation of a simple generalized eigenvector and eigenvalue of the
sectorial pencil `(Ψ(θ), T_ζ)` around `θ₀`. -/
theorem lemma_two_local_analytic_eigenvector {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    {θ₀ μ₀ : ℝ}
    (hsimple : Polynomial.rootMultiplicity (μ₀ : ℂ)
      (scaledSectorialPencil W ζ θ₀).charpoly = 1) :
    ∃ (U : Set ℝ) (μ : ℝ → ℝ) (e : ℝ → (Fin n → ℂ)),
      IsOpen U ∧ θ₀ ∈ U ∧ μ θ₀ = μ₀ ∧ AnalyticOnNhd ℝ μ U ∧
      (∀ i : Fin n, AnalyticOnNhd ℝ (fun θ ↦ e θ i) U) ∧
      ∀ θ ∈ U, sectorialHermitian W θ *ᵥ e θ = (μ θ : ℂ) • (connectionMatrix W ζ *ᵥ e θ) ∧
        star (e θ) ⬝ᵥ (connectionMatrix W ζ *ᵥ e θ) = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.stiefelSet (Fin n) (Fin n) ℂ := by
    simp [Matrix.mem_stiefelSet_iff]
  have hcp : subspaceCompressedPencil W ζ (1 : Matrix (Fin n) (Fin n) ℂ) θ₀ =
      scaledSectorialPencil W ζ θ₀ := by
    simp [subspaceCompressedPencil, scaledSectorialPencil]
  rw [← hcp] at hsimple
  simpa using lemma_two_subspace_local_analytic_eigenvector hT h1 hsimple

private lemma hasDerivAt_sectorialHermitian_entry {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (θ₀ : ℝ) (i j : Fin n) :
    HasDerivAt (fun θ ↦ sectorialHermitian W θ i j)
      (((-Complex.I * Complex.exp (-(θ₀ : ℂ) * Complex.I)) • coupledLaplacian W +
        (Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I)) • (coupledLaplacian W)ᴴ) i j) θ₀ := by
  have hneg : HasDerivAt (fun θ : ℝ ↦ -(θ : ℂ) * Complex.I) (-Complex.I) θ₀ := by
    simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt.neg.mul_const Complex.I
  have hpos : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I θ₀ := by
    simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const Complex.I
  have hexp1 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (-(θ : ℂ) * Complex.I))
      ((-Complex.I) * Complex.exp (-(θ₀ : ℂ) * Complex.I)) θ₀ :=
    ((Complex.hasDerivAt_exp (-(θ₀ : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
      |>.comp_hasDerivAt θ₀ hneg).congr_deriv (by simp [mul_comm])
  have hexp2 : HasDerivAt (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I)) θ₀ :=
    ((Complex.hasDerivAt_exp ((θ₀ : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
      |>.comp_hasDerivAt θ₀ hpos).congr_deriv (by simp [mul_comm])
  refine (((hexp1.mul_const (coupledLaplacian W i j)).add
    (hexp2.mul_const ((coupledLaplacian W)ᴴ i j))).congr_of_eventuallyEq
    (Eventually.of_forall fun θ ↦ by simp [sectorialHermitian_apply])).congr_deriv (by simp)

private lemma hasDerivAt_star_of_differentiableAt {f : ℝ → ℂ} {θ₀ : ℝ}
    (hf : DifferentiableAt ℝ f θ₀) :
    HasDerivAt (fun θ ↦ star (f θ)) (star (deriv f θ₀)) θ₀ :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ₀ hf.hasDerivAt

private lemma trace_conjTranspose_mul_mul_eq {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin m) ℂ) :
    (Uᴴ * A * V).trace =
      ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, star (U i k) * A i j * V j k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

private lemma conjTranspose_mul_mul_diag {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin m) ℂ) (k : Fin m) :
    (Uᴴ * A * V) k k = ∑ i : Fin n, ∑ j : Fin n, star (U i k) * A i j * V j k := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma hasDerivAt_trace_sandwich {n m : ℕ} {E : ℝ → Matrix (Fin n) (Fin m) ℂ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' : Matrix (Fin n) (Fin n) ℂ} {θ₀ : ℝ}
    (hE : ∀ i j, DifferentiableAt ℝ (fun θ ↦ E θ i j) θ₀)
    (hA : ∀ i j, HasDerivAt (fun θ ↦ A θ i j) (A' i j) θ₀) :
    let E' : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j ↦ deriv (fun θ ↦ E θ i j) θ₀
    HasDerivAt (fun θ ↦ ((E θ)ᴴ * A θ * E θ).trace)
      ((E'ᴴ * A θ₀ * E θ₀ + (E θ₀)ᴴ * A' * E θ₀ + (E θ₀)ᴴ * A θ₀ * E').trace) θ₀ := by
  intro E'
  rw [show (fun θ ↦ ((E θ)ᴴ * A θ * E θ).trace) = fun θ ↦ ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
      star (E θ i k) * A θ i j * E θ j k from
    funext fun θ ↦ trace_conjTranspose_mul_mul_eq (E θ) (A θ) (E θ)]
  have hd : HasDerivAt (fun θ ↦ ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
      star (E θ i k) * A θ i j * E θ j k)
      (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        ((star (E' i k) * A θ₀ i j + star (E θ₀ i k) * A' i j) * E θ₀ j k +
          star (E θ₀ i k) * A θ₀ i j * E' j k)) θ₀ :=
    HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j _ ↦
        (((hasDerivAt_star_of_differentiableAt (hE i k)).mul (hA i j)).mul
          (hE j k).hasDerivAt).congr_deriv rfl
  refine hd.congr_deriv ?_
  rw [Matrix.trace_add, Matrix.trace_add, trace_conjTranspose_mul_mul_eq E' (A θ₀) (E θ₀),
    trace_conjTranspose_mul_mul_eq (E θ₀) A' (E θ₀),
    trace_conjTranspose_mul_mul_eq (E θ₀) (A θ₀) E']
  simp_rw [add_mul, Finset.sum_add_distrib]

private lemma re_trace_conjTranspose_mul_herm_eq {n m : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (X Y : Matrix (Fin n) (Fin m) ℂ) :
    (Xᴴ * M * Y).trace.re = (Yᴴ * M * X).trace.re := by
  have hconj : star (Xᴴ * M * Y).trace = (Yᴴ * M * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  simpa only [RCLike.star_def, Complex.conj_re] using congrArg Complex.re hconj

/-- First derivative of the rotated sectorial quadratic trace along a differentiable
`T_ζ`-orthonormal frame `E` whose columns at `θ₀` are generalized eigenvectors of
`(Ψ(θ₀), T_ζ)`. -/
theorem hasDerivAt_sectorial_trace_of_differentiable {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    {E : ℝ → Matrix (Fin n) (Fin m) ℂ} {θ₀ : ℝ}
    (hE : ∀ i j, DifferentiableAt ℝ (fun θ ↦ E θ i j) θ₀)
    (hStiefel : ∀ᶠ θ in 𝓝 θ₀, E θ ∈ ambientStiefelSet W ζ m)
    (heig : ∃ μ : Fin m → ℝ, ∀ j : Fin m,
      sectorialHermitian W θ₀ *ᵥ (E θ₀).col j =
        (μ j : ℂ) • (connectionMatrix W ζ *ᵥ (E θ₀).col j)) :
    HasDerivAt (fun θ ↦ RCLike.re ((E θ)ᴴ * sectorialHermitian W θ * E θ).trace)
      (2 * (Complex.exp (-(θ₀ : ℂ) * Complex.I) * coupledTrace W (E θ₀)).im) θ₀ := by
  let E' : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j ↦ deriv (fun θ ↦ E θ i j) θ₀
  let Ψ' : Matrix (Fin n) (Fin n) ℂ :=
    (-Complex.I * Complex.exp (-(θ₀ : ℂ) * Complex.I)) • coupledLaplacian W +
      (Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I)) • (coupledLaplacian W)ᴴ
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀
    (hasDerivAt_trace_sandwich (E := E) (A := fun θ ↦ sectorialHermitian W θ)
      (A' := Ψ') hE (hasDerivAt_sectorialHermitian_entry W θ₀))
  have hT_col0 : ∀ k : Fin m, ((E'ᴴ * connectionMatrix W ζ * E θ₀) k k).re = 0 := fun k ↦ by
    have hconst : HasDerivAt (fun θ ↦ ((E θ)ᴴ * connectionMatrix W ζ * E θ) k k) 0 θ₀ :=
      (hasDerivAt_const θ₀ _).congr_of_eventuallyEq
        (hStiefel.mono fun θ hθ ↦ congrFun (congrFun (mem_ambientStiefelSet_iff.mp hθ) k) k)
    have hsum : HasDerivAt (fun θ ↦ ((E θ)ᴴ * connectionMatrix W ζ * E θ) k k)
        ((E'ᴴ * connectionMatrix W ζ * E θ₀) k k + ((E θ₀)ᴴ * connectionMatrix W ζ * E') k k)
        θ₀ := by
      rw [show (fun θ ↦ ((E θ)ᴴ * connectionMatrix W ζ * E θ) k k) = fun θ ↦
          ∑ i : Fin n, ∑ j : Fin n, star (E θ i k) * connectionMatrix W ζ i j * E θ j k from
        funext fun θ ↦ conjTranspose_mul_mul_diag (E θ) (connectionMatrix W ζ) (E θ) k]
      refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (((hasDerivAt_star_of_differentiableAt (hE i k)).mul_const _).mul
          (hE j k).hasDerivAt).congr_deriv rfl).congr_deriv ?_
      rw [conjTranspose_mul_mul_diag E' (connectionMatrix W ζ) (E θ₀) k,
        conjTranspose_mul_mul_diag (E θ₀) (connectionMatrix W ζ) E' k, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib
    have heq0 := congrArg Complex.re (hsum.unique hconst)
    have hsym : ((E θ₀)ᴴ * connectionMatrix W ζ * E') k k =
        star ((E'ᴴ * connectionMatrix W ζ * E θ₀) k k) := by
      have h := congr_fun (congr_fun
        (show ((E'ᴴ * connectionMatrix W ζ * E θ₀)ᴴ) = (E θ₀)ᴴ * connectionMatrix W ζ * E' by
          simp [Matrix.conjTranspose_mul, (isHermitian_connectionMatrix W ζ).eq,
            Matrix.mul_assoc]) k) k
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [Complex.add_re, hsym, RCLike.star_def, Complex.conj_re, Complex.zero_re] at heq0; linarith
  obtain ⟨μ, hμ⟩ := heig
  have hE'_zero : (E'ᴴ * sectorialHermitian W θ₀ * E θ₀).trace.re = 0 := by
    have hmul : sectorialHermitian W θ₀ * E θ₀ =
        connectionMatrix W ζ * E θ₀ * Matrix.diagonal (fun j ↦ (μ j : ℂ)) := by
      ext i j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
        Matrix.diagonal_apply, mul_comm] using congr_fun (hμ j) i
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hT_col0 k, zero_mul]
  have hΨ'_re : ((E θ₀)ᴴ * Ψ' * E θ₀).trace.re =
      2 * (Complex.exp (-(θ₀ : ℂ) * Complex.I) * coupledTrace W (E θ₀)).im := by
    have hconj_tr : ((E θ₀)ᴴ * (coupledLaplacian W)ᴴ * E θ₀).trace =
        star (coupledTrace W (E θ₀)) := by
      rw [coupledTrace_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hexp_conj : Complex.exp ((θ₀ : ℂ) * Complex.I) =
        star (Complex.exp (-(θ₀ : ℂ) * Complex.I)) := by
      rw [RCLike.star_def, ← Complex.exp_conj]; simp [map_neg, map_mul]
    have htr : ((E θ₀)ᴴ * Ψ' * E θ₀).trace =
        -(Complex.I * (Complex.exp (-(θ₀ : ℂ) * Complex.I) * coupledTrace W (E θ₀))) +
          Complex.I * star (Complex.exp (-(θ₀ : ℂ) * Complex.I) * coupledTrace W (E θ₀)) := by
      dsimp only [Ψ']
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, hexp_conj, hconj_tr, ← coupledTrace_def, star_mul]; ring
    rw [htr]; simp [Complex.add_re, Complex.neg_re, Complex.mul_re]; ring
  refine hR.congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  rw [Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, hE'_zero,
    (re_trace_conjTranspose_mul_herm_eq (isHermitian_sectorialHermitian W θ₀) _ _).trans hE'_zero,
    hΨ'_re]; ring

/-- Vanishing of the derivative factor `Im(e^{-i θ₀} ψ(E(θ₀)))` on `θ₀ ∈ [-π / 2, π / 2]` when
`0 < Re(ψ(E(θ₀)))` is equivalent to the argument fixed-point equation `arg(ψ(E(θ₀))) = θ₀`. -/
theorem deriv_sectorial_trace_eq_zero_iff_arg {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (E : Matrix (Fin n) (Fin m) ℂ) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Icc (-Real.pi / 2) (Real.pi / 2)) (hre : 0 < (coupledTrace W E).re) :
    (Complex.exp (-(θ₀ : ℂ) * Complex.I) * coupledTrace W E).im = 0 ↔
      Complex.arg (coupledTrace W E) = θ₀ := by
  let z := coupledTrace W E
  have hz_ne : z ≠ 0 := fun h0 ↦ by have : (0 : ℝ) < (0 : ℂ).re := h0 ▸ hre; simp at this
  have him : (Complex.exp (-(θ₀ : ℂ) * Complex.I) * z).im =
      ‖z‖ * Real.sin (Complex.arg z - θ₀) := by
    have hre_e : (Complex.exp (-(θ₀ : ℂ) * Complex.I)).re = Real.cos θ₀ := by
      rw [show -(θ₀ : ℂ) * Complex.I = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have him_e : (Complex.exp (-(θ₀ : ℂ) * Complex.I)).im = -Real.sin θ₀ := by
      rw [show -(θ₀ : ℂ) * Complex.I = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    rw [Complex.mul_im, hre_e, him_e, ← Complex.norm_mul_sin_arg z,
      ← Complex.norm_mul_cos_arg z, Real.sin_sub]; ring
  rw [him, mul_eq_zero, or_iff_right (norm_pos_iff.mpr hz_ne).ne', Real.sin_eq_zero_iff]
  obtain ⟨harg_lo, harg_hi⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun heq ↦ ⟨0, by simp [z, heq]⟩⟩
  have hlt : -Real.pi < (k : ℝ) * Real.pi ∧ (k : ℝ) * Real.pi < Real.pi :=
    hk ▸ ⟨by linarith [hθ₀.2], by linarith [hθ₀.1]⟩
  have hkZ : (-1 : ℤ) < k ∧ k < 1 := by
    exact_mod_cast (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
      (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul] at hk; linarith

/-- Continuous families mapping `[0, π / 2]` into `coupledStiefelSet W ζ m` (`0 < m`) always
admit an interior angle `θ₀ ∈ (0, π / 2)` solving `Complex.arg (coupledTrace W (E θ₀)) = θ₀`. -/
theorem exists_arg_coupledTrace_eq_on_interval {n m : ℕ} (hm : 0 < m)
    {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ} (hW : IsCoupledWeight W)
    {E : ℝ → Matrix (Fin n) (Fin m) ℂ} (hE_cont : ContinuousOn E (Icc 0 (Real.pi / 2)))
    (hE_mem : ∀ θ ∈ Icc 0 (Real.pi / 2), E θ ∈ coupledStiefelSet W ζ m) :
    ∃ θ₀ ∈ Ioo 0 (Real.pi / 2), Complex.arg (coupledTrace W (E θ₀)) = θ₀ := by
  let f : ℝ → ℝ := fun θ ↦ Complex.arg (coupledTrace W (E θ)) - θ
  have hf_cont : ContinuousOn f (Icc 0 (Real.pi / 2)) := by
    have htr : Continuous fun X : Matrix (Fin n) (Fin m) ℂ ↦ coupledTrace W X := by
      simp_rw [coupledTrace_def]
      exact ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        continuous_id).matrix_trace
    exact (Complex.continuousOn_arg.comp (htr.continuousOn.comp hE_cont (mapsTo_univ _ _))
      fun θ hθ ↦ Complex.mem_slitPlane_iff.mpr
      (Or.inl (coupledTrace_pos_re_im_of_mem hW hm (hE_mem θ hθ)).1)).sub continuousOn_id
  have harg_mem : ∀ θ ∈ Icc 0 (Real.pi / 2),
      Complex.arg (coupledTrace W (E θ)) ∈ Ioo 0 (Real.pi / 2) := fun θ hθ ↦ by
    have hpos := coupledTrace_pos_re_im_of_mem hW hm (hE_mem θ hθ)
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hpos.2.le) fun h0 ↦ ?_,
      lt_of_le_of_ne (Complex.arg_le_pi_div_two_iff.mpr (Or.inl hpos.1.le)) fun hpi2 ↦ ?_⟩
    · linarith [(Complex.arg_eq_zero_iff.mp h0.symm).2]
    · linarith [(Complex.arg_eq_pi_div_two_iff.mp hpi2).1]
  have hf0 : 0 < f 0 := by
    have h := (harg_mem 0 ⟨le_rfl, Real.pi_div_two_pos.le⟩).1; dsimp [f]; linarith
  have hfpi2 : f (Real.pi / 2) < 0 := by
    have h := (harg_mem (Real.pi / 2) ⟨Real.pi_div_two_pos.le, le_rfl⟩).2; dsimp [f]; linarith
  obtain ⟨θ₀, hθ₀Icc, hθ₀_eq⟩ :=
    intermediate_value_Icc' Real.pi_div_two_pos.le hf_cont ⟨hfpi2.le, hf0.le⟩
  refine ⟨θ₀, ⟨lt_of_le_of_ne hθ₀Icc.1 ?_, lt_of_le_of_ne hθ₀Icc.2 ?_⟩, sub_eq_zero.mp hθ₀_eq⟩
  · rintro rfl; linarith
  · intro hpi; rw [hpi] at hθ₀_eq; linarith

private lemma eigenvalues₀_eq_of_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card (Fin d))} (hij : (i : ℕ) = j) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ j := by subst h; cases Fin.ext hij; rfl

/-- Strict concavity of `Matrix.complexAntiSupport (coupledNumericalRange W ζ m)` on
`[0, π / 2]`, unique interior maximizer `θ₁ ∈ (0, π / 2)`, and exact identification with the
bottom-`m` subspace Ky Fan envelope along any orthonormal frame `V` spanning `R(L)`. -/
theorem subspace_antiSupport_strictConcave_unique_max {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) {V : Matrix (Fin n) (Fin (n - 1)) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin n) (Fin (n - 1)) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin =
      LinearMap.range (coupledLaplacian W).toEuclideanLin) :
    StrictConcaveOn ℝ (Icc 0 (Real.pi / 2))
        (Matrix.complexAntiSupport (coupledNumericalRange W ζ m)) ∧
      (∃! θ₁ ∈ Icc 0 (Real.pi / 2),
        IsMaxOn (Matrix.complexAntiSupport (coupledNumericalRange W ζ m))
          (Icc 0 (Real.pi / 2)) θ₁) ∧
      (∀ θ₁ ∈ Icc 0 (Real.pi / 2),
        IsMaxOn (Matrix.complexAntiSupport (coupledNumericalRange W ζ m))
          (Icc 0 (Real.pi / 2)) θ₁ → θ₁ ∈ Ioo 0 (Real.pi / 2)) ∧
      ∀ θ : ℝ, Matrix.complexAntiSupport (coupledNumericalRange W ζ m) θ =
          subspaceBottomEnvelope W ζ V m (Nat.le_sub_one_of_lt hmn) θ := by
  have hKne : (coupledNumericalRange W ζ m).Nonempty :=
    (nonempty_coupledNumericalRange_iff hW hT).mpr (Nat.le_sub_one_of_lt hmn)
  have hKc : IsCompact (coupledNumericalRange W ζ m) := isCompact_coupledNumericalRange hT
  have hKpos := coupledNumericalRange_subset_openFirstQuadrant (ζ := ζ) hW hm
  refine ⟨Matrix.strictConcaveOn_complexAntiSupport_Icc hKne hKc hKpos,
    Matrix.existsUnique_isMaxOn_complexAntiSupport_Icc hKne hKc hKpos,
    fun θ₁ hθ₁ hmax ↦ Matrix.mem_Ioo_of_isMaxOn_complexAntiSupport_Icc hKne hKc hKpos hθ₁ hmax,
    fun θ ↦ ?_⟩
  have hsup :=
    Matrix.complexAntiSupport_subspaceWeightedKNumericalRange_eq_half_sum_rev_eigenvalues₀
      (coupledLaplacian W) hT hV hrange (Nat.le_sub_one_of_lt hmn) θ
  rw [← coupledNumericalRange_def] at hsup
  refine hsup.trans (congrArg ((1 / 2 : ℝ) * ·) <| Finset.sum_congr rfl fun i _ ↦ ?_)
  exact eigenvalues₀_eq_of_eq
    (by simp [subspaceCompressedPencil, conjTranspose_mul_sectorialHermitian_mul]) _ _ (by simp)

end SubspacePencilAndLemmaTwo

end Papers.arxiv_2608_16968
