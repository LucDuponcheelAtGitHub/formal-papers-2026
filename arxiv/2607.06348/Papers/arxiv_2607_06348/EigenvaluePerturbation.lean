module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Jimenez, Svitlana Mayboroda, Pavlos
   Protopapas, Leonid Sarieddine, David N. Spergel, Pedro Tarancón-Álvarez, "Physics-Informed
   Neural Embeddings of PDE Solution Families", arXiv:2607.06348 (v1),
   https://arxiv.org/abs/2607.06348v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_06348.BurgersCounterexample
public import Papers.arxiv_2607_06348.BurgersStability
public import Papers.arxiv_2607_06348.HardyBound
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Continuum Covariance Perturbation and Quantitative PCA Eigenvalue Error Bound

This module formalizes the continuum covariance perturbation analysis and unconditional
quantitative PCA eigenvalue error bounds from Section 3.3 and Appendix D of Raul Jimenez, Svitlana
Mayboroda, Pavlos Protopapas, Leonid Sarieddine, David N. Spergel, and Pedro Tarancón-Álvarez,
*Physics-Informed Neural Embeddings of PDE Solution Families*, `arXiv:2607.06348v1`, under standard
Lean axioms.

Specifically, we formalize:
1. The continuum empirical covariance matrix `C_{i j} = ∫ ξ, H ξ i * H ξ j ∂ν`, its symmetry
   and positive semidefiniteness, and the congruence identity
   `A * continuumCovariance ν H_hat * Aᵀ = continuumCovariance ν (fun ξ ↦ A *ᵥ H_hat ξ)`.
2. The rank-one outer-product Euclidean operator norm estimate `‖u ⊗ v‖₂ ≤ ‖u‖₂ ‖v‖₂` and
   the continuum covariance perturbation bound
   `‖C - A Ĉ Aᵀ‖₂ ≤ (‖H‖_{L²(ν)} + ‖A Ĥ‖_{L²(ν)}) ‖H - A Ĥ‖_{L²(ν)}`.
3. Spectral similarity between `A Ĉ Aᵀ` and `Ĉ^{1/2} Aᵀ A Ĉ^{1/2}` via `CFC.sqrt` and
   `Matrix.charpoly_mul_comm`, yielding via Weyl's eigenvalue inequality
   `|λ_k(A Ĉ Aᵀ) - λ_k(Ĉ)| ≤ ‖Aᵀ A - I‖₂ ‖Ĉ‖₂`.
4. The unconditional quantitative PCA eigenvalue estimate error bound on any positive-time window
   `D_τ = (xMin, xMax) × (τ, T)` (`0 < τ < T`) directly in terms of the viscous Burgers PDE
   residual energies `ε = ‖R(ψ)‖_{L²(D)}²` and `ε̂ = ‖R(ψ̂)‖_{L²(D)}²`, the full-cylinder `[0, T]`
   space-time Hardy eigenvalue bound via `∂_t ∂_x(ψ - ψ̂)`, and a genuine non-zero perturbation
   witness (`W ≠ W_hat`, `z ≠ 0`, `C ≠ C_hat`) on `n = 2`.

## Main declarations

* `Papers.arxiv_2607_06348.continuumCovariance`: continuum `L²(ν)` empirical covariance matrix.
* `Papers.arxiv_2607_06348.continuumCovariance_isHermitian`,
  `Papers.arxiv_2607_06348.continuumCovariance_posSemidef`,
  `Papers.arxiv_2607_06348.continuumCovariance_posSemidef_of_sq_integrable`,
  `Papers.arxiv_2607_06348.mul_continuumCovariance_mul_transpose`: symmetry, positive
  semidefiniteness, and congruence transformation of `continuumCovariance`.
* `Papers.arxiv_2607_06348.outerProduct`, `Papers.arxiv_2607_06348.l2_opNorm_outerProduct_le`,
  `Papers.arxiv_2607_06348.continuumCovariance_sub_conj_l2_opNorm_le`: outer-product operator
  norm bound and continuum covariance perturbation inequality.
* `Papers.arxiv_2607_06348.eigenvalues₀_conj_eq_sqrt_conj`,
  `Papers.arxiv_2607_06348.abs_eigenvalues₀_conj_sub_le`,
  `Papers.arxiv_2607_06348.eigenvalue_perturbation_bound`,
  `Papers.arxiv_2607_06348.eigenvalue_perturbation_bound_param`,
  `Papers.arxiv_2607_06348.eigenvalue_perturbation_bound_full_cylinder_time_hardy`: Weyl
  eigenvalue perturbation bounds and unconditional end-to-end PCA eigenvalue error estimates.
* `Papers.arxiv_2607_06348.nonvacuous_eigenvalue_perturbation_instantiation`: non-degenerate
  `n = 2` witness (`W ≠ W_hat`, `z ≠ 0`, `C ≠ C_hat`) instantiating `eigenvalue_perturbation_bound`.

## Source correspondence

* `paper_NCA.tex` (`arXiv:2607.06348v1`):
  * Section 3.3, lines 301–328: main quantitative eigenvalue error bound.
  * Appendix D, line 880, lines 918–1117, and lines 1283–1299: `continuumCovariance`,
    `continuumCovariance_sub_conj_l2_opNorm_le`, `eigenvalues₀_conj_eq_sqrt_conj`,
    `abs_eigenvalues₀_conj_sub_le`, `eigenvalue_perturbation_bound`,
    `eigenvalue_perturbation_bound_param`, and
    `eigenvalue_perturbation_bound_full_cylinder_time_hardy`.

## Formalization Notes

* Section 3.3 (lines 301–328) and Appendix D (line 880, lines 1257–1299): because the
  singular-time `H¹_x` stability bound down to `t = 0` is refuted on `(0, π) × (0, 1)`
  (`not_singular_time_h1_stability_bound` in `BurgersCounterexample`),
  `eigenvalue_perturbation_bound` (for fixed viscosity `ν > 0`) and
  `eigenvalue_perturbation_bound_param` (for parametric viscosity `ν(θ) ≥ ν_min > 0` over a
  parameter measure space `(Ω, μ_Ω)`) establish unconditional bounds in terms of the viscous
  Burgers residuals `ε, ε̂` on `(xMin, xMax) × (0, T)` for any positive-time window
  `D_τ = (xMin, xMax) × (τ, T)` (`0 < τ < T`, with factor `K_{H¹} / (1 - exp(-τ))`), while
  `eigenvalue_perturbation_bound_full_cylinder_time_hardy` establishes the full-cylinder `[0, T]`
  eigenvalue bound via `‖∂_t ∂_x(ψ - ψ̂)‖_{L²(D)}`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_06348

open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace MatrixOrder ContDiff

private theorem integrable_finset_sum_fun' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_fun' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun' s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-! ### 1. Continuum empirical covariance matrix and congruence -/

/-- Continuum `L²(ν)` empirical covariance matrix `C_{i j} = ∫ ξ, H ξ i * H ξ j ∂ν`. -/
@[expose] noncomputable def continuumCovariance {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {n : ℕ} (H : α → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ, H ξ i * H ξ j ∂ν

theorem continuumCovariance_def {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {n : ℕ} (H : α → Fin n → ℝ) :
    continuumCovariance ν H = Matrix.of fun i j ↦ ∫ ξ, H ξ i * H ξ j ∂ν :=
  rfl

@[simp]
theorem continuumCovariance_apply {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {n : ℕ} (H : α → Fin n → ℝ) (i j : Fin n) :
    continuumCovariance ν H i j = ∫ ξ, H ξ i * H ξ j ∂ν :=
  rfl

/-- The continuum empirical covariance matrix is symmetric (real Hermitian). -/
theorem continuumCovariance_isHermitian {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {n : ℕ} (H : α → Fin n → ℝ) : (continuumCovariance ν H).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, continuumCovariance_apply]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ mul_comm _ _)

/-- Under pairwise integrability of `H ξ i * H ξ j`, the continuum empirical covariance matrix is
positive semidefinite. -/
theorem continuumCovariance_posSemidef {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {n : ℕ} (H : α → Fin n → ℝ)
    (hint : ∀ i j : Fin n, Integrable (fun ξ ↦ H ξ i * H ξ j) ν) :
    (continuumCovariance ν H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (continuumCovariance_isHermitian ν H) ?_
  intro x
  have hterm_int : ∀ i j : Fin n, Integrable (fun ξ ↦ x i * (H ξ i * H ξ j * x j)) ν := by
    intro i j
    have heq : (fun ξ ↦ x i * (H ξ i * H ξ j * x j)) =
        fun ξ ↦ (x i * x j) * (H ξ i * H ξ j) := by
      ext ξ; ring
    rw [heq]
    exact (hint i j).const_mul (x i * x j)
  have hquad :
      star x ⬝ᵥ (continuumCovariance ν H *ᵥ x) =
        ∫ ξ, (∑ i : Fin n, x i * H ξ i) ^ 2 ∂ν := by
    simp only [star_trivial, dotProduct, mulVec, continuumCovariance_apply]
    have hmul1 :
        ∑ i : Fin n, x i * ∑ j : Fin n, (∫ ξ, H ξ i * H ξ j ∂ν) * x j =
          ∑ i : Fin n, ∑ j : Fin n, ∫ ξ, x i * (H ξ i * H ξ j * x j) ∂ν := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_mul_const, ← integral_const_mul]
    rw [hmul1]
    have hinner_i : ∀ i : Fin n,
        (∑ j : Fin n, ∫ ξ, x i * (H ξ i * H ξ j * x j) ∂ν) =
          ∫ ξ, ∑ j : Fin n, x i * (H ξ i * H ξ j * x j) ∂ν :=
      fun i ↦ (integral_finset_sum_fun' Finset.univ fun j _ ↦ hterm_int i j).symm
    have hsum1 :
        (∑ i : Fin n, ∑ j : Fin n, ∫ ξ, x i * (H ξ i * H ξ j * x j) ∂ν) =
          ∫ ξ, ∑ i : Fin n, ∑ j : Fin n, x i * (H ξ i * H ξ j * x j) ∂ν := by
      rw [Finset.sum_congr rfl fun i _ ↦ hinner_i i]
      exact (integral_finset_sum_fun' Finset.univ fun i _ ↦
        integrable_finset_sum_fun' Finset.univ fun j _ ↦ hterm_int i j).symm
    rw [hsum1]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hsplit :
        ∑ i : Fin n, ∑ j : Fin n, x i * (H ξ i * H ξ j * x j) =
          ∑ i : Fin n, (x i * H ξ i) * ∑ j : Fin n, x j * H ξ j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, ← Finset.sum_mul, sq]
  rw [hquad]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Congruence identity `A * C_hat * Aᵀ = continuumCovariance ν (fun ξ ↦ A *ᵥ H_hat ξ)`. -/
theorem mul_continuumCovariance_mul_transpose {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (H_hat : α → Fin n → ℝ)
    (hint : ∀ k m : Fin n, Integrable (fun ξ ↦ H_hat ξ k * H_hat ξ m) ν) :
    A * continuumCovariance ν H_hat * Aᵀ = continuumCovariance ν (fun ξ ↦ A *ᵥ H_hat ξ) := by
  ext i j
  rw [continuumCovariance_apply, Matrix.mul_apply]
  have hterm_int : ∀ k m : Fin n,
      Integrable (fun ξ ↦ (A i k * H_hat ξ k) * (A j m * H_hat ξ m)) ν := by
    intro k m
    have heq : (fun ξ ↦ (A i k * H_hat ξ k) * (A j m * H_hat ξ m)) =
        fun ξ ↦ (A i k * A j m) * (H_hat ξ k * H_hat ξ m) := by
      ext ξ; ring
    rw [heq]
    exact (hint k m).const_mul (A i k * A j m)
  have hrhs (m : Fin n) :
      (A * continuumCovariance ν H_hat) i m * Aᵀ m j =
        ∑ k : Fin n, ∫ ξ, (A i k * H_hat ξ k) * (A j m * H_hat ξ m) ∂ν := by
    rw [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [continuumCovariance_apply, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)
  simp_rw [hrhs]
  have hinner : ∀ m : Fin n,
      (∑ k : Fin n, ∫ ξ, (A i k * H_hat ξ k) * (A j m * H_hat ξ m) ∂ν) =
        ∫ ξ, ∑ k : Fin n, (A i k * H_hat ξ k) * (A j m * H_hat ξ m) ∂ν :=
    fun m ↦ (integral_finset_sum_fun' Finset.univ fun k _ ↦ hterm_int k m).symm
  simp_rw [hinner]
  rw [(integral_finset_sum_fun' Finset.univ fun x _ ↦
    integrable_finset_sum_fun' Finset.univ fun k _ ↦ hterm_int k x).symm]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]

/-! ### 2. Outer-product rank-one operator norm and covariance perturbation bound -/

/-- Rank-one outer product `(u ⊗ v)_{i j} = u i * v j`. -/
@[expose] def outerProduct {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j

@[simp]
theorem outerProduct_apply {n : ℕ} (u v : Fin n → ℝ) (i j : Fin n) :
    outerProduct u v i j = u i * v j :=
  rfl

/-- Euclidean operator norm bound `‖u ⊗ v‖₂ ≤ ‖u‖₂ * ‖v‖₂` for a rank-one outer product. -/
theorem l2_opNorm_outerProduct_le {n : ℕ} (u v : Fin n → ℝ) :
    ‖outerProduct u v‖ ≤
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := by
  let eu : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm u
  let ev : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg eu) (norm_nonneg ev)) ?_
  intro w
  have hvec :
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (outerProduct u v) w =
        (inner ℝ ev w) • eu := by
    ext i
    change ((outerProduct u v) *ᵥ w) i = (inner ℝ ev w) * eu.ofLp i
    simp only [mulVec, dotProduct, outerProduct_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, eu, ev]
    calc
      ∑ j : Fin n, u i * v j * w j = u i * ∑ j : Fin n, w j * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin n, w j * v j) * u i := mul_comm _ _
  rw [hvec, norm_smul, Real.norm_eq_abs]
  calc
    |inner ℝ ev w| * ‖eu‖ ≤ (‖ev‖ * ‖w‖) * ‖eu‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ev w) (norm_nonneg eu)
    _ = (‖eu‖ * ‖ev‖) * ‖w‖ := by ring

/-- Pointwise outer-product difference bound
`‖x ⊗ x - y ⊗ y‖₂ ≤ (‖x‖₂ + ‖y‖₂) * ‖x - y‖₂`. -/
theorem l2_opNorm_outerProduct_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    ‖outerProduct x x - outerProduct y y‖ ≤
      (‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖ +
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm y‖) *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (x - y)‖ := by
  have hdecomp :
      outerProduct x x - outerProduct y y =
        outerProduct (x - y) x + outerProduct y (x - y) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, outerProduct_apply, Pi.sub_apply]
    ring
  rw [hdecomp]
  have htri :
      ‖outerProduct (x - y) x + outerProduct y (x - y)‖ ≤
        ‖outerProduct (x - y) x‖ + ‖outerProduct y (x - y)‖ :=
    norm_add_le _ _
  have h1 := l2_opNorm_outerProduct_le (x - y) x
  have h2 := l2_opNorm_outerProduct_le y (x - y)
  linarith

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f g : α → ℝ}
    (hf2 : Integrable (fun ξ ↦ (f ξ) ^ 2) ν) (hg2 : Integrable (fun ξ ↦ (g ξ) ^ 2) ν)
    (hfg : Integrable (fun ξ ↦ f ξ * g ξ) ν) :
    ∫ ξ, f ξ * g ξ ∂ν ≤
      Real.sqrt (∫ ξ, (f ξ) ^ 2 ∂ν) * Real.sqrt (∫ ξ, (g ξ) ^ 2 ∂ν) := by
  set A2 : ℝ := ∫ ξ, (f ξ) ^ 2 ∂ν
  set B2 : ℝ := ∫ ξ, (g ξ) ^ 2 ∂ν
  have hA2_nn : 0 ≤ A2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hB2_nn : 0 ≤ B2 := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA2_nn with hA0 | hApos
  · have hae_f2 : (fun ξ ↦ (f ξ) ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp hA0.symm
    have hae_fg : (fun ξ ↦ f ξ * g ξ) =ᵐ[ν] 0 := by
      filter_upwards [hae_f2] with ξ hξ
      have hf0 : f ξ = 0 := sq_eq_zero_iff.mp hξ
      simp [hf0]
    rw [integral_congr_ae hae_fg]
    simp [← hA0]
  · rcases eq_or_lt_of_le hB2_nn with hB0 | hBpos
    · have hae_g2 : (fun ξ ↦ (g ξ) ^ 2) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg2).mp hB0.symm
      have hae_fg : (fun ξ ↦ f ξ * g ξ) =ᵐ[ν] 0 := by
        filter_upwards [hae_g2] with ξ hξ
        have hg0 : g ξ = 0 := sq_eq_zero_iff.mp hξ
        simp [hg0]
      rw [integral_congr_ae hae_fg]
      simp [← hB0]
    · set a : ℝ := Real.sqrt A2
      set b : ℝ := Real.sqrt B2
      have ha : 0 < a := Real.sqrt_pos.mpr hApos
      have hb : 0 < b := Real.sqrt_pos.mpr hBpos
      have ha2 : a ^ 2 = A2 := Real.sq_sqrt hA2_nn
      have hb2 : b ^ 2 = B2 := Real.sq_sqrt hB2_nn
      have hpt : ∀ ξ, (2 / (a * b)) * (f ξ * g ξ) ≤
          (1 / a ^ 2) * (f ξ) ^ 2 + (1 / b ^ 2) * (g ξ) ^ 2 := by
        intro ξ
        have hsq : 0 ≤ (f ξ / a - g ξ / b) ^ 2 := sq_nonneg _
        have hexp : (f ξ / a - g ξ / b) ^ 2 =
            (1 / a ^ 2) * (f ξ) ^ 2 + (1 / b ^ 2) * (g ξ) ^ 2 -
              (2 / (a * b)) * (f ξ * g ξ) := by
          field_simp [ha.ne', hb.ne']
          ring
        linarith
      have hint :
          ∫ ξ, (2 / (a * b)) * (f ξ * g ξ) ∂ν ≤
            ∫ ξ, ((1 / a ^ 2) * (f ξ) ^ 2 + (1 / b ^ 2) * (g ξ) ^ 2) ∂ν :=
        integral_mono (hfg.const_mul _) ((hf2.const_mul _).add (hg2.const_mul _)) hpt
      rw [integral_const_mul, integral_add (hf2.const_mul _) (hg2.const_mul _),
        integral_const_mul, integral_const_mul] at hint
      change (2 / (a * b)) * ∫ ξ, f ξ * g ξ ∂ν ≤ (1 / a ^ 2) * A2 + (1 / b ^ 2) * B2 at hint
      have hrhs : (1 / a ^ 2) * A2 + (1 / b ^ 2) * B2 = 2 := by
        rw [← ha2, ← hb2]
        field_simp [ha.ne', hb.ne']
        ring
      rw [hrhs] at hint
      have hab : 0 < a * b := mul_pos ha hb
      have hmul := mul_le_mul_of_nonneg_left hint hab.le
      have hlhs : a * b * ((2 / (a * b)) * ∫ ξ, f ξ * g ξ ∂ν) = 2 * ∫ ξ, f ξ * g ξ ∂ν := by
        field_simp [hab.ne']
      linarith

/-- **Continuum covariance perturbation bound** (Appendix D, lines 993–1052):
`‖C - A Ĉ Aᵀ‖₂ ≤ (‖H‖_{L²(ν)} + ‖A Ĥ‖_{L²(ν)}) * ‖H - A Ĥ‖_{L²(ν)}`. -/
theorem continuumCovariance_sub_conj_l2_opNorm_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (H H_hat : α → Fin n → ℝ)
    (hH_meas : AEStronglyMeasurable H ν) (hHhat_meas : AEStronglyMeasurable H_hat ν)
    (hH_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H ξ i) ^ 2) ν)
    (hHhat_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H_hat ξ i) ^ 2) ν) :
    ‖continuumCovariance ν H - A * continuumCovariance ν H_hat * Aᵀ‖ ≤
      (continuumL2Norm ν H + continuumL2Norm ν (fun ξ ↦ A *ᵥ H_hat ξ)) *
        continuumL2Norm ν (fun ξ ↦ H ξ - A *ᵥ H_hat ξ) := by
  let X : α → Fin n → ℝ := H
  let Y : α → Fin n → ℝ := fun ξ ↦ A *ᵥ H_hat ξ
  have hY_meas : AEStronglyMeasurable Y ν :=
    (Matrix.mulVecLin A).toContinuousLinearMap.continuous.comp_aestronglyMeasurable hHhat_meas
  have hXY_meas : AEStronglyMeasurable (fun ξ ↦ X ξ - Y ξ) ν := hH_meas.sub hY_meas
  have hY_sq_le : ∀ ξ, ∑ i : Fin n, (Y ξ i) ^ 2 ≤ ‖A‖ ^ 2 * ∑ i : Fin n, (H_hat ξ i) ^ 2 := by
    intro ξ
    let x : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (H_hat ξ)
    let y : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (Y ξ)
    have hop : ‖y‖ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x
    have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, (H_hat ξ i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [x, Real.norm_eq_abs, sq_abs]
    have hy_sq : ‖y‖ ^ 2 = ∑ i : Fin n, (Y ξ i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [y, Y, Real.norm_eq_abs, sq_abs]
    rw [← hy_sq, ← hx_sq, ← mul_pow]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hop)
  have hY_int : Integrable (fun ξ ↦ ∑ i : Fin n, (Y ξ i) ^ 2) ν := by
    have hmeas : AEStronglyMeasurable (fun ξ ↦ ∑ i : Fin n, (Y ξ i) ^ 2) ν :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        ((continuous_apply i).comp_aestronglyMeasurable hY_meas).pow 2
    refine (hHhat_int.const_mul (‖A‖ ^ 2)).mono hmeas ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    exact hY_sq_le ξ
  have hXY_int : Integrable (fun ξ ↦ ∑ i : Fin n, ((X ξ - Y ξ) i) ^ 2) ν := by
    have hmeas : AEStronglyMeasurable (fun ξ ↦ ∑ i : Fin n, ((X ξ - Y ξ) i) ^ 2) ν :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        ((continuous_apply i).comp_aestronglyMeasurable hXY_meas).pow 2
    refine ((hH_int.add hY_int).const_mul 2).mono hmeas ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Pi.add_apply,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    have hsq : 0 ≤ (X ξ i + Y ξ i) ^ 2 := sq_nonneg _
    linarith
  have hHhat_pair_int : ∀ k m : Fin n, Integrable (fun ξ ↦ H_hat ξ k * H_hat ξ m) ν := by
    intro k m
    have hmeas : AEStronglyMeasurable (fun ξ ↦ H_hat ξ k * H_hat ξ m) ν :=
      ((continuous_apply k).comp_aestronglyMeasurable hHhat_meas).mul
        ((continuous_apply m).comp_aestronglyMeasurable hHhat_meas)
    refine hHhat_int.mono hmeas ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have habs : |H_hat ξ k * H_hat ξ m| ≤ (H_hat ξ k) ^ 2 + (H_hat ξ m) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|H_hat ξ k| - |H_hat ξ m|), sq_abs (H_hat ξ k), sq_abs (H_hat ξ m)]
    have hk_le : (H_hat ξ k) ^ 2 ≤ ∑ i : Fin n, (H_hat ξ i) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
    by_cases hkm : k = m
    · subst hkm
      calc
        |H_hat ξ k * H_hat ξ k| = (H_hat ξ k) ^ 2 := by rw [← sq, abs_sq]
        _ ≤ ∑ i : Fin n, (H_hat ξ i) ^ 2 := hk_le
    · have hsum2 : (H_hat ξ k) ^ 2 + (H_hat ξ m) ^ 2 ≤ ∑ i : Fin n, (H_hat ξ i) ^ 2 :=
        Finset.add_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k) (Finset.mem_univ m) hkm
      exact habs.trans hsum2
  have hH_pair_int : ∀ i j : Fin n, Integrable (fun ξ ↦ X ξ i * X ξ j) ν := by
    intro i j
    have hmeas : AEStronglyMeasurable (fun ξ ↦ X ξ i * X ξ j) ν :=
      ((continuous_apply i).comp_aestronglyMeasurable hH_meas).mul
        ((continuous_apply j).comp_aestronglyMeasurable hH_meas)
    refine hH_int.mono hmeas ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have habs : |X ξ i * X ξ j| ≤ (X ξ i) ^ 2 + (X ξ j) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|X ξ i| - |X ξ j|), sq_abs (X ξ i), sq_abs (X ξ j)]
    by_cases hij : i = j
    · subst hij
      calc
        |X ξ i * X ξ i| = (X ξ i) ^ 2 := by rw [← sq, abs_sq]
        _ ≤ ∑ r : Fin n, (X ξ r) ^ 2 :=
          Finset.single_le_sum (fun r _ ↦ sq_nonneg _) (Finset.mem_univ i)
    · exact habs.trans (Finset.add_le_sum (fun r _ ↦ sq_nonneg _)
        (Finset.mem_univ i) (Finset.mem_univ j) hij)
  have hY_pair_int : ∀ i j : Fin n, Integrable (fun ξ ↦ Y ξ i * Y ξ j) ν := by
    intro i j
    have hmeas : AEStronglyMeasurable (fun ξ ↦ Y ξ i * Y ξ j) ν :=
      ((continuous_apply i).comp_aestronglyMeasurable hY_meas).mul
        ((continuous_apply j).comp_aestronglyMeasurable hY_meas)
    refine hY_int.mono hmeas ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have habs : |Y ξ i * Y ξ j| ≤ (Y ξ i) ^ 2 + (Y ξ j) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|Y ξ i| - |Y ξ j|), sq_abs (Y ξ i), sq_abs (Y ξ j)]
    by_cases hij : i = j
    · subst hij
      calc
        |Y ξ i * Y ξ i| = (Y ξ i) ^ 2 := by rw [← sq, abs_sq]
        _ ≤ ∑ r : Fin n, (Y ξ r) ^ 2 :=
          Finset.single_le_sum (fun r _ ↦ sq_nonneg _) (Finset.mem_univ i)
    · exact habs.trans (Finset.add_le_sum (fun r _ ↦ sq_nonneg _)
        (Finset.mem_univ i) (Finset.mem_univ j) hij)
  let nx : α → ℝ := fun ξ ↦ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (X ξ)‖
  let ny : α → ℝ := fun ξ ↦ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (Y ξ)‖
  let nxy : α → ℝ := fun ξ ↦ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (X ξ - Y ξ)‖
  have hnx_sq : (fun ξ ↦ (nx ξ) ^ 2) = fun ξ ↦ ∑ i : Fin n, (X ξ i) ^ 2 := by
    ext ξ
    simp only [nx, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hny_sq : (fun ξ ↦ (ny ξ) ^ 2) = fun ξ ↦ ∑ i : Fin n, (Y ξ i) ^ 2 := by
    ext ξ
    simp only [ny, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hnxy_sq : (fun ξ ↦ (nxy ξ) ^ 2) = fun ξ ↦ ∑ i : Fin n, ((X ξ - Y ξ) i) ^ 2 := by
    ext ξ
    simp only [nxy, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hnx_meas : AEStronglyMeasurable nx ν :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable hH_meas).norm
  have hny_meas : AEStronglyMeasurable ny ν :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable hY_meas).norm
  have hnxy_meas : AEStronglyMeasurable nxy ν :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable hXY_meas).norm
  have hnx_nxy_int : Integrable (fun ξ ↦ nx ξ * nxy ξ) ν := by
    refine ((hH_int.add hXY_int)).mono (hnx_meas.mul hnxy_meas) ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    have hnx_pt : (nx ξ) ^ 2 = ∑ i : Fin n, (X ξ i) ^ 2 := congrFun hnx_sq ξ
    have hnxy_pt : (nxy ξ) ^ 2 = ∑ i : Fin n, ((X ξ - Y ξ) i) ^ 2 := congrFun hnxy_sq ξ
    rw [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    nlinarith [sq_nonneg (nx ξ - nxy ξ)]
  have hny_nxy_int : Integrable (fun ξ ↦ ny ξ * nxy ξ) ν := by
    refine ((hY_int.add hXY_int)).mono (hny_meas.mul hnxy_meas) ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    have hny_pt : (ny ξ) ^ 2 = ∑ i : Fin n, (Y ξ i) ^ 2 := congrFun hny_sq ξ
    have hnxy_pt : (nxy ξ) ^ 2 = ∑ i : Fin n, ((X ξ - Y ξ) i) ^ 2 := congrFun hnxy_sq ξ
    rw [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    nlinarith [sq_nonneg (ny ξ - nxy ξ)]
  let C_diff : Matrix (Fin n) (Fin n) ℝ :=
    continuumCovariance ν H - A * continuumCovariance ν H_hat * Aᵀ
  have hC_diff_entry : ∀ i j : Fin n,
      C_diff i j = ∫ ξ, (X ξ i * X ξ j - Y ξ i * Y ξ j) ∂ν := by
    intro i j
    dsimp only [C_diff]
    rw [mul_continuumCovariance_mul_transpose ν A H_hat hHhat_pair_int,
      Matrix.sub_apply, continuumCovariance_apply, continuumCovariance_apply,
      ← integral_sub (hH_pair_int i j) (hY_pair_int i j)]
  have hop_le : ‖C_diff‖ ≤ ∫ ξ, (nx ξ * nxy ξ + ny ξ * nxy ξ) ∂ν := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _
      (integral_nonneg fun ξ ↦ add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
    intro w
    let v : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) C_diff w
    have hterm_vw_int : ∀ i j : Fin n,
        Integrable (fun ξ ↦ v.ofLp i * (X ξ i * X ξ j - Y ξ i * Y ξ j) * w.ofLp j) ν := by
      intro i j
      have heq : (fun ξ ↦ v.ofLp i * (X ξ i * X ξ j - Y ξ i * Y ξ j) * w.ofLp j) =
          fun ξ ↦ (v.ofLp i * w.ofLp j) * (X ξ i * X ξ j - Y ξ i * Y ξ j) := by
        ext ξ; ring
      rw [heq]
      exact ((hH_pair_int i j).sub (hY_pair_int i j)).const_mul _
    have hquad_int :
        Integrable (fun ξ ↦ ∑ i : Fin n, ∑ j : Fin n,
          v.ofLp i * (X ξ i * X ξ j - Y ξ i * Y ξ j) * w.ofLp j) ν :=
      integrable_finset_sum_fun' Finset.univ fun i _ ↦
        integrable_finset_sum_fun' Finset.univ fun j _ ↦ hterm_vw_int i j
    have hinner_pt : ∀ ξ : α,
        inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) w) =
        ∑ i : Fin n, ∑ j : Fin n, v.ofLp i * (X ξ i * X ξ j - Y ξ i * Y ξ j) * w.ofLp j := by
      intro ξ
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∑ j : Fin n,
          (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) i j * w.ofLp j) * v.ofLp i = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.sub_apply, outerProduct_apply]
      ring
    have hinner_vv : inner ℝ v v = ∑ i : Fin n, ∑ j : Fin n, v.ofLp i * C_diff i j * w.ofLp j := by
      simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hcoord : ∀ i : Fin n,
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) C_diff w).ofLp i =
            ∑ j : Fin n, C_diff i j * w.ofLp j := fun _ ↦ rfl
      simp_rw [hcoord, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hinner_eq :
        inner ℝ v v =
          ∫ ξ, inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) w) ∂ν := by
      simp_rw [hinner_pt]
      rw [hinner_vv]
      simp_rw [hC_diff_entry]
      have hterm : ∀ i j : Fin n,
          v.ofLp i * (∫ ξ, (X ξ i * X ξ j - Y ξ i * Y ξ j) ∂ν) * w.ofLp j =
            ∫ ξ, v.ofLp i * (X ξ i * X ξ j - Y ξ i * Y ξ j) * w.ofLp j ∂ν := by
        intro i j
        rw [← integral_const_mul, ← integral_mul_const]
      simp_rw [hterm]
      have hinner_j : ∀ i : Fin n,
          (∑ j : Fin n, ∫ ξ, v.ofLp i * (X ξ i * X ξ j - Y ξ i * Y ξ j) * w.ofLp j ∂ν) =
            ∫ ξ, ∑ j : Fin n, v.ofLp i * (X ξ i * X ξ j - Y ξ i * Y ξ j) * w.ofLp j ∂ν :=
        fun i ↦ (integral_finset_sum_fun' Finset.univ fun j _ ↦ hterm_vw_int i j).symm
      rw [Finset.sum_congr rfl fun i _ ↦ hinner_j i]
      exact (integral_finset_sum_fun' Finset.univ fun i _ ↦
        integrable_finset_sum_fun' Finset.univ fun j _ ↦ hterm_vw_int i j).symm
    have hinner_meas :
        AEStronglyMeasurable (fun ξ ↦ inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) w)) ν := by
      have heq :
          (fun ξ ↦ inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) w)) =
          fun ξ ↦ ∑ i : Fin n, ∑ j : Fin n,
            v.ofLp i * (X ξ i * X ξ j - Y ξ i * Y ξ j) * w.ofLp j :=
        funext hinner_pt
      rw [heq]
      exact hquad_int.aestronglyMeasurable
    have hinner_pt_le : ∀ ξ : α,
        inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) w) ≤
        (‖v‖ * ‖w‖) * (nx ξ * nxy ξ + ny ξ * nxy ξ) := by
      intro ξ
      have hcs := abs_real_inner_le_norm v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) w)
      have hop_pt := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ))) w
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hop_pt
      have hmat := l2_opNorm_outerProduct_sub_le (X ξ) (Y ξ)
      calc
        inner ℝ v _ ≤ |inner ℝ v _| := le_abs_self _
        _ ≤ ‖v‖ * (‖outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)‖ * ‖w‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hop_pt (norm_nonneg v))
        _ ≤ ‖v‖ * (((nx ξ + ny ξ) * nxy ξ) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmat (norm_nonneg w))
            (norm_nonneg v)
        _ = (‖v‖ * ‖w‖) * (nx ξ * nxy ξ + ny ξ * nxy ξ) := by ring
    have hinner_bound_int :
        Integrable (fun ξ ↦ inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) w)) ν := by
      refine ((hnx_nxy_int.add hny_nxy_int).const_mul (‖v‖ * ‖w‖)).mono hinner_meas ?_
      refine Eventually.of_forall fun ξ ↦ ?_
      rw [Pi.add_apply, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))))]
      have hcs := abs_real_inner_le_norm v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)) w)
      have hop_pt := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ))) w
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hop_pt
      have hmat := l2_opNorm_outerProduct_sub_le (X ξ) (Y ξ)
      calc
        |inner ℝ v _| ≤ ‖v‖ * (‖outerProduct (X ξ) (X ξ) - outerProduct (Y ξ) (Y ξ)‖ * ‖w‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hop_pt (norm_nonneg v))
        _ ≤ ‖v‖ * (((nx ξ + ny ξ) * nxy ξ) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmat (norm_nonneg w))
            (norm_nonneg v)
        _ = (‖v‖ * ‖w‖) * (nx ξ * nxy ξ + ny ξ * nxy ξ) := by ring
    have hv_sq : ‖v‖ ^ 2 ≤ (‖v‖ * ‖w‖) * ∫ ξ, (nx ξ * nxy ξ + ny ξ * nxy ξ) ∂ν := by
      rw [← real_inner_self_eq_norm_sq, hinner_eq, ← integral_const_mul]
      exact integral_mono hinner_bound_int ((hnx_nxy_int.add hny_nxy_int).const_mul _) hinner_pt_le
    by_cases hv0 : ‖v‖ = 0
    · change ‖v‖ ≤ _
      rw [hv0]
      exact mul_nonneg (integral_nonneg fun _ ↦ add_nonneg (mul_nonneg (norm_nonneg _)
        (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg w)
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      change ‖v‖ ≤ (∫ ξ, (nx ξ * nxy ξ + ny ξ * nxy ξ) ∂ν) * ‖w‖
      nlinarith
  rw [integral_add hnx_nxy_int hny_nxy_int] at hop_le
  have hcs1 := integral_mul_le_sqrt_mul_sqrt ν
    (hnx_sq ▸ hH_int) (hnxy_sq ▸ hXY_int) hnx_nxy_int
  have hcs2 := integral_mul_le_sqrt_mul_sqrt ν
    (hny_sq ▸ hY_int) (hnxy_sq ▸ hXY_int) hny_nxy_int
  rw [hnx_sq] at hcs1
  rw [hny_sq] at hcs2
  rw [hnxy_sq] at hcs1 hcs2
  rw [continuumL2Norm_def, continuumL2Norm_def, continuumL2Norm_def]
  change ‖C_diff‖ ≤
    (Real.sqrt (∫ ξ, ∑ i : Fin n, (X ξ i) ^ 2 ∂ν) +
      Real.sqrt (∫ ξ, ∑ i : Fin n, (Y ξ i) ^ 2 ∂ν)) *
      Real.sqrt (∫ ξ, ∑ i : Fin n, ((X ξ - Y ξ) i) ^ 2 ∂ν)
  linarith

/-- Combining `continuumCovariance_sub_conj_l2_opNorm_le` with `latent_sub_l2_le` yields the
quotient-form covariance perturbation estimate of Appendix D (lines 1058–1072). -/
theorem continuumCovariance_sub_conj_l2_opNorm_le_quotient {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {n : ℕ} (W W_hat : Matrix (Fin n) (Fin n) ℝ)
    (H H_hat : α → Fin n → ℝ)
    (hH_meas : AEStronglyMeasurable H ν) (hHhat_meas : AEStronglyMeasurable H_hat ν)
    (hH_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H ξ i) ^ 2) ν)
    (hHhat_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H_hat ξ i) ^ 2) ν)
    {Q_z : α → Fin n → ℝ} (hQz_meas : AEStronglyMeasurable Q_z ν)
    (hQz_int : Integrable (fun ξ ↦ ∑ i : Fin n, (Q_z ξ i) ^ 2) ν)
    (hrel : ∀ᵐ ξ ∂ν, H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ = W⁻¹ *ᵥ Q_z ξ) :
    ‖continuumCovariance ν H - (W⁻¹ * W_hat) * continuumCovariance ν H_hat * (W⁻¹ * W_hat)ᵀ‖ ≤
      (continuumL2Norm ν H + continuumL2Norm ν (fun ξ ↦ (W⁻¹ * W_hat) *ᵥ H_hat ξ)) *
        ‖W⁻¹‖ * continuumL2Norm ν Q_z := by
  have hcov := continuumCovariance_sub_conj_l2_opNorm_le ν (W⁻¹ * W_hat) H H_hat
    hH_meas hHhat_meas hH_int hHhat_int
  have hlat := latent_sub_l2_le ν W W_hat H H_hat hQz_meas hQz_int hrel
  have hnn : 0 ≤ continuumL2Norm ν H + continuumL2Norm ν (fun ξ ↦ (W⁻¹ * W_hat) *ᵥ H_hat ξ) :=
    add_nonneg (continuumL2Norm_nonneg _ _) (continuumL2Norm_nonneg _ _)
  calc
    ‖continuumCovariance ν H - (W⁻¹ * W_hat) * continuumCovariance ν H_hat * (W⁻¹ * W_hat)ᵀ‖
      ≤ (continuumL2Norm ν H + continuumL2Norm ν (fun ξ ↦ (W⁻¹ * W_hat) *ᵥ H_hat ξ)) *
          continuumL2Norm ν (fun ξ ↦ H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ) := hcov
    _ ≤ (continuumL2Norm ν H + continuumL2Norm ν (fun ξ ↦ (W⁻¹ * W_hat) *ᵥ H_hat ξ)) *
          (‖W⁻¹‖ * continuumL2Norm ν Q_z) :=
        mul_le_mul_of_nonneg_left hlat hnn
    _ = (continuumL2Norm ν H + continuumL2Norm ν (fun ξ ↦ (W⁻¹ * W_hat) *ᵥ H_hat ξ)) *
          ‖W⁻¹‖ * continuumL2Norm ν Q_z := by ring

/-! ### 3. Spectral similarity with `Ĉ^{1/2}` and Weyl eigenvalue perturbation bound -/

private lemma isHermitian_mul_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (A * M * Aᵀ).IsHermitian := by
  have hMt : Mᵀ = M := by
    have h1 : Mᴴ = M := hM.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hMt,
    Matrix.mul_assoc]

private lemma isHermitian_transpose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

private lemma isHermitian_cfc_sqrt {n : ℕ} (C_hat : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt C_hat).IsHermitian :=
  (CFC.sqrt_nonneg C_hat).isSelfAdjoint

/-- Characteristic polynomial equality `(A Ĉ Aᵀ).charpoly = (Ĉ^{1/2} Aᵀ A Ĉ^{1/2}).charpoly`
for a real positive semidefinite matrix `Ĉ` (Appendix D, line 1090). -/
theorem charpoly_conj_eq_sqrt_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_hat : Matrix (Fin n) (Fin n) ℝ} (hChat : C_hat.PosSemidef) :
    (A * C_hat * Aᵀ).charpoly = (CFC.sqrt C_hat * (Aᵀ * A) * CFC.sqrt C_hat).charpoly := by
  obtain ⟨S, hS_eq⟩ : ∃ S, S = CFC.sqrt C_hat := ⟨_, rfl⟩
  rw [← hS_eq]
  have hS_herm : S.IsHermitian := hS_eq ▸ isHermitian_cfc_sqrt C_hat
  have hS_trans : Sᵀ = S := by
    have h1 : Sᴴ = S := hS_herm.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hSS : S * Sᵀ = C_hat := hS_eq ▸ hChat.sqrt_mul_transpose_sqrt
  have hleft : A * C_hat * Aᵀ = (A * S) * (A * S)ᵀ := by
    calc
      A * C_hat * Aᵀ = A * (S * Sᵀ) * Aᵀ := by rw [hSS]
      _ = (A * S) * (Sᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = (A * S) * (A * S)ᵀ := by rw [Matrix.transpose_mul]
  have hright : S * (Aᵀ * A) * S = (A * S)ᵀ * (A * S) := by
    calc
      S * (Aᵀ * A) * S = Sᵀ * (Aᵀ * A) * S := by rw [hS_trans]
      _ = (Sᵀ * Aᵀ) * (A * S) := by simp only [Matrix.mul_assoc]
      _ = (A * S)ᵀ * (A * S) := by rw [Matrix.transpose_mul]
  rw [hleft, hright]
  exact Matrix.charpoly_mul_comm (A * S) (A * S)ᵀ

/-- Sorted eigenvalues of `A Ĉ Aᵀ` coincide with those of `Ĉ^{1/2} Aᵀ A Ĉ^{1/2}`
(Appendix D, line 1090). -/
theorem eigenvalues₀_conj_eq_sqrt_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_hat : Matrix (Fin n) (Fin n) ℝ} (hChat : C_hat.PosSemidef)
    (hConj : (A * C_hat * Aᵀ).IsHermitian)
    (hSqrtConj : (CFC.sqrt C_hat * (Aᵀ * A) * CFC.sqrt C_hat).IsHermitian)
    (k : Fin (Fintype.card (Fin n))) :
    hConj.eigenvalues₀ k = hSqrtConj.eigenvalues₀ k := by
  have hchar := charpoly_conj_eq_sqrt_conj A hChat
  have hlist : List.ofFn hConj.eigenvalues₀ = List.ofFn hSqrtConj.eigenvalues₀ := by
    rw [← hConj.sort_roots_charpoly_eq_eigenvalues₀,
      ← hSqrtConj.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  exact congrFun (List.ofFn_inj.mp hlist) k

/-- Orthogonalization-error Weyl bound `|λ_k(A Ĉ Aᵀ) - λ_k(Ĉ)| ≤ ‖Aᵀ A - I‖₂ ‖Ĉ‖₂`
(Appendix D, lines 1092–1105). -/
theorem abs_eigenvalues₀_conj_sub_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C_hat : Matrix (Fin n) (Fin n) ℝ} (hChat : C_hat.PosSemidef)
    (hConj : (A * C_hat * Aᵀ).IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    |hConj.eigenvalues₀ k - hChat.isHermitian.eigenvalues₀ k| ≤ ‖Aᵀ * A - 1‖ * ‖C_hat‖ := by
  obtain ⟨S, hS_eq⟩ : ∃ S, S = CFC.sqrt C_hat := ⟨_, rfl⟩
  have hS_herm : S.IsHermitian := hS_eq ▸ isHermitian_cfc_sqrt C_hat
  have hS_trans : Sᵀ = S := by
    have h1 : Sᴴ = S := hS_herm.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hSS : S * S = C_hat := by
    have h1 : S * Sᵀ = C_hat := hS_eq ▸ hChat.sqrt_mul_transpose_sqrt
    rwa [hS_trans] at h1
  have hSqrtConj : (CFC.sqrt C_hat * (Aᵀ * A) * CFC.sqrt C_hat).IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt C_hat (isHermitian_transpose_mul_self A)
  rw [eigenvalues₀_conj_eq_sqrt_conj A hChat hConj hSqrtConj k]
  have hweyl := hSqrtConj.abs_eigenvalues₀_sub_le_norm hChat.isHermitian k
  have hdiff : S * (Aᵀ * A) * S - C_hat = S * (Aᵀ * A - 1) * S := by
    calc
      S * (Aᵀ * A) * S - C_hat = S * (Aᵀ * A) * S - S * S := by rw [hSS]
      _ = S * (Aᵀ * A - 1) * S := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have hnorm_S_sq : ‖S‖ * ‖S‖ = ‖C_hat‖ := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self S
    have h2 : Sᴴ * S = C_hat := by
      rw [hS_herm.eq]
      exact hSS
    rw [h2] at h1
    exact h1.symm
  have hnorm_bound : ‖CFC.sqrt C_hat * (Aᵀ * A) * CFC.sqrt C_hat - C_hat‖ ≤
      ‖Aᵀ * A - 1‖ * ‖C_hat‖ := by
    rw [← hS_eq, hdiff]
    calc
      ‖S * (Aᵀ * A - 1) * S‖ ≤ ‖S * (Aᵀ * A - 1)‖ * ‖S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖Aᵀ * A - 1‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖Aᵀ * A - 1‖ * (‖S‖ * ‖S‖) := by ring
      _ = ‖Aᵀ * A - 1‖ * ‖C_hat‖ := by rw [hnorm_S_sq]
  exact hweyl.trans hnorm_bound

/-- Two-step Weyl eigenvalue perturbation bound comparing `C` and `Ĉ` via `A Ĉ Aᵀ`
(Appendix D, lines 1076–1116). -/
theorem abs_eigenvalues₀_sub_le_of_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C C_hat : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian) (hChat : C_hat.PosSemidef)
    (k : Fin (Fintype.card (Fin n))) :
    |hC.eigenvalues₀ k - hChat.isHermitian.eigenvalues₀ k| ≤
      ‖C - A * C_hat * Aᵀ‖ + ‖Aᵀ * A - 1‖ * ‖C_hat‖ := by
  have hConj : (A * C_hat * Aᵀ).IsHermitian :=
    isHermitian_mul_mul_transpose A hChat.isHermitian
  have htri :
      |hC.eigenvalues₀ k - hChat.isHermitian.eigenvalues₀ k| ≤
        |hC.eigenvalues₀ k - hConj.eigenvalues₀ k| +
          |hConj.eigenvalues₀ k - hChat.isHermitian.eigenvalues₀ k| :=
    abs_sub_le _ _ _
  have h1 := hC.abs_eigenvalues₀_sub_le_norm hConj k
  have h2 := abs_eigenvalues₀_conj_sub_le A hChat hConj k
  linarith

/-! ### 4. Unconditional quantitative PCA eigenvalue estimate error bounds -/

/-- Square-integrability of `∑ i, (H_hat ξ i) ^ 2` implies `continuumCovariance ν H_hat` is
positive semidefinite. -/
theorem continuumCovariance_posSemidef_of_sq_integrable {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {n : ℕ} (H_hat : α → Fin n → ℝ)
    (hHhat_meas : AEStronglyMeasurable H_hat ν)
    (hHhat_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H_hat ξ i) ^ 2) ν) :
    (continuumCovariance ν H_hat).PosSemidef := by
  refine continuumCovariance_posSemidef ν H_hat fun r m ↦ ?_
  have hm : AEStronglyMeasurable (fun ξ ↦ H_hat ξ r * H_hat ξ m) ν :=
    ((continuous_apply r).comp_aestronglyMeasurable hHhat_meas).mul
      ((continuous_apply m).comp_aestronglyMeasurable hHhat_meas)
  refine hHhat_int.mono hm (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have habs : |H_hat ξ r * H_hat ξ m| ≤ (H_hat ξ r) ^ 2 + (H_hat ξ m) ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|H_hat ξ r| - |H_hat ξ m|), sq_abs (H_hat ξ r), sq_abs (H_hat ξ m)]
  by_cases hrm : r = m
  · subst hrm
    calc
      |H_hat ξ r * H_hat ξ r| = (H_hat ξ r) ^ 2 := by rw [← sq, abs_sq]
      _ ≤ ∑ s : Fin n, (H_hat ξ s) ^ 2 :=
        Finset.single_le_sum (fun s _ ↦ sq_nonneg _) (Finset.mem_univ r)
  · exact habs.trans (Finset.add_le_sum (fun s _ ↦ sq_nonneg _)
      (Finset.mem_univ r) (Finset.mem_univ m) hrm)

/-- **Unconditional Quantitative PCA Eigenvalue Estimate Error Bound on Positive-Time Windows**
(Section 3.3, lines 301–328; Appendix D, lines 1283–1299):
For two `C²` multihead PINN realizations `(W, H, ψ)` and `(W_hat, H_hat, ψ_hat)` on
`D = (xMin, xMax) × (0, T)` (`xMin < xMax`, `0 < τ < T`, viscosity `ν > 0`) sharing the same
Dirichlet boundary values at `xMin, xMax` and initial values at `t = 0`, with uniform regularity
bounds `|ψ| ≤ M_ψ` and `|∂_x ψ_hat| ≤ M_ψhat_x`, `A = W⁻¹ * W_hat`, and viscous Burgers PDE
residual energies `ε = burgersResidualEnergy ν xMin xMax 0 T ψ` and
`ε̂ = burgersResidualEnergy ν xMin xMax 0 T ψ_hat`, the `k`-th sorted eigenvalues of their
continuum latent covariance matrices on `D_τ = (xMin, xMax) × (τ, T)` satisfy
`|λ_k(C) - λ_k(Ĉ)| ≤ (‖H‖_{L²(D_τ)} + ‖A Ĥ‖_{L²(D_τ)}) ‖W⁻¹‖₂ *
  (4 L K_{H¹} / (1 - exp(-τ))) (√ε + √ε̂) + ‖Aᵀ A - I‖₂ ‖Ĉ‖₂`,
with explicit constant `K_{H¹} = parabolicH1Const ν T M_ψ M_ψhat_x` and zero external stability
assumptions. -/
theorem eigenvalue_perturbation_bound {n : ℕ} {ν xMin xMax τ T M_ψ M_ψhat_x : ℝ}
    (hν : 0 < ν) (hx : xMin < xMax) (hτ : 0 < τ) (hτT : τ < T)
    (hM_ψ_nn : 0 ≤ M_ψ) (hM_ψhat_nn : 0 ≤ M_ψhat_x)
    (W W_hat : Matrix (Fin n) (Fin n) ℝ)
    (H H_hat ψ ψ_hat : ℝ × ℝ → Fin n → ℝ)
    (hH_meas : AEStronglyMeasurable H (cylinderMeasure xMin xMax τ T))
    (hHhat_meas : AEStronglyMeasurable H_hat (cylinderMeasure xMin xMax τ T))
    (hH_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H ξ i) ^ 2) (cylinderMeasure xMin xMax τ T))
    (hHhat_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H_hat ξ i) ^ 2) (cylinderMeasure xMin xMax τ T))
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hψ_hat : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ_hat ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, t) i = ψ_hat (xMin, t) i)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, t) i = ψ_hat (xMax, t) i)
    (hic : ∀ x ∈ Icc xMin xMax, ∀ i, ψ (x, 0) i = ψ_hat (x, 0) i)
    (hM_ψ : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i, |ψ (x, t) i| ≤ M_ψ)
    (hM_ψhat_x : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i,
      |spatialDeriv ψ_hat (x, t) i| ≤ M_ψhat_x)
    (hrel : ∀ᵐ ξ ∂(cylinderMeasure xMin xMax τ T),
      H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ =
        W⁻¹ *ᵥ quotientFactor xMin xMax id (fun p i ↦ ψ p i - ψ_hat p i) ξ)
    (k : Fin (Fintype.card (Fin n))) :
    let volDτ := cylinderMeasure xMin xMax τ T
    let A := W⁻¹ * W_hat
    let C := continuumCovariance volDτ H
    let C_hat := continuumCovariance volDτ H_hat
    let hC : C.IsHermitian := continuumCovariance_isHermitian volDτ H
    let hChat : C_hat.PosSemidef :=
      continuumCovariance_posSemidef_of_sq_integrable volDτ H_hat hHhat_meas hHhat_int
    |hC.eigenvalues₀ k - hChat.isHermitian.eigenvalues₀ k| ≤
      (continuumL2Norm volDτ H + continuumL2Norm volDτ (fun ξ ↦ A *ᵥ H_hat ξ)) *
        ‖W⁻¹‖ *
        ((4 * (xMax - xMin) * parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) *
          (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
            Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat))) +
      ‖Aᵀ * A - 1‖ * ‖C_hat‖ := by
  intro volDτ A C C_hat hC hChat
  obtain ⟨hQz_meas, hQz_int, hq_bound⟩ := quotientFactor_l2_le_burgers_window hν hx hτ hτT
    hM_ψ_nn hM_ψhat_nn ψ ψ_hat hψ hψ_hat hbc_min hbc_max hic hM_ψ hM_ψhat_x
  have hweyl := abs_eigenvalues₀_sub_le_of_conj A hC hChat k
  have hcov := continuumCovariance_sub_conj_l2_opNorm_le_quotient volDτ W W_hat H H_hat
    hH_meas hHhat_meas hH_int hHhat_int hQz_meas hQz_int hrel
  have hpref_nn :
      0 ≤ (continuumL2Norm volDτ H + continuumL2Norm volDτ (fun ξ ↦ A *ᵥ H_hat ξ)) * ‖W⁻¹‖ :=
    mul_nonneg (add_nonneg (continuumL2Norm_nonneg _ _) (continuumL2Norm_nonneg _ _))
      (norm_nonneg _)
  have hprod := mul_le_mul_of_nonneg_left hq_bound hpref_nn
  linarith

/-- **Parametric-Viscosity Quantitative PCA Eigenvalue Error Bound on Positive-Time Windows**
(Appendix D, line 880 and lines 1283–1299):
Parametric-PDE extension of `eigenvalue_perturbation_bound` over a finite parameter measure space
`(Ω, μ_Ω)` with uniformly positive viscosity `0 < ν_min ≤ ν θ`, controlling `|λ_k(C) - λ_k(Ĉ)|`
on `D_τ × Ω = (xMin, xMax) × ((τ, T) × Ω)` in terms of `parabolicH1Const ν_min T M_ψ M_ψhat_x`
and the parameter-averaged residual energies `∫ ε(θ) dμ_Ω`, `∫ ε̂(θ) dμ_Ω`. -/
theorem eigenvalue_perturbation_bound_param {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ_Ω : Measure Ω) [IsFiniteMeasure μ_Ω] {ν_min xMin xMax τ T M_ψ M_ψhat_x : ℝ}
    (hν_min : 0 < ν_min) (hx : xMin < xMax) (hτ : 0 < τ) (hτT : τ < T)
    (hM_ψ_nn : 0 ≤ M_ψ) (hM_ψhat_nn : 0 ≤ M_ψhat_x)
    (ν : Ω → ℝ) (hν_ge : ∀ θ, ν_min ≤ ν θ)
    (W W_hat : Matrix (Fin n) (Fin n) ℝ)
    (H H_hat ψ ψ_hat : ℝ × (ℝ × Ω) → Fin n → ℝ)
    (hH_meas : AEStronglyMeasurable H
      ((volume.restrict (Ioo xMin xMax)).prod ((volume.restrict (Ioo τ T)).prod μ_Ω)))
    (hHhat_meas : AEStronglyMeasurable H_hat
      ((volume.restrict (Ioo xMin xMax)).prod ((volume.restrict (Ioo τ T)).prod μ_Ω)))
    (hH_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H ξ i) ^ 2)
      ((volume.restrict (Ioo xMin xMax)).prod ((volume.restrict (Ioo τ T)).prod μ_Ω)))
    (hHhat_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H_hat ξ i) ^ 2)
      ((volume.restrict (Ioo xMin xMax)).prod ((volume.restrict (Ioo τ T)).prod μ_Ω)))
    (hψ_meas : Measurable ψ) (hψhat_meas : Measurable ψ_hat)
    (hψ : ∀ θ i, ContDiffOn ℝ 2 (fun p ↦ ψ (p.1, (p.2, θ)) i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hψ_hat : ∀ θ i, ContDiffOn ℝ 2 (fun p ↦ ψ_hat (p.1, (p.2, θ)) i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hbc_min : ∀ θ, ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, (t, θ)) i = ψ_hat (xMin, (t, θ)) i)
    (hbc_max : ∀ θ, ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, (t, θ)) i = ψ_hat (xMax, (t, θ)) i)
    (hic : ∀ θ, ∀ x ∈ Icc xMin xMax, ∀ i, ψ (x, (0, θ)) i = ψ_hat (x, (0, θ)) i)
    (hM_ψ : ∀ θ, ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i, |ψ (x, (t, θ)) i| ≤ M_ψ)
    (hM_ψhat_x : ∀ θ, ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i,
      |spatialDeriv (fun p ↦ ψ_hat (p.1, (p.2, θ))) (x, t) i| ≤ M_ψhat_x)
    (hε_int : Integrable (fun θ ↦ burgersResidualEnergy (ν θ) xMin xMax 0 T
      (fun p ↦ ψ (p.1, (p.2, θ)))) μ_Ω)
    (hεhat_int : Integrable (fun θ ↦ burgersResidualEnergy (ν θ) xMin xMax 0 T
      (fun p ↦ ψ_hat (p.1, (p.2, θ)))) μ_Ω)
    (hrel : ∀ᵐ ξ ∂((volume.restrict (Ioo xMin xMax)).prod
        ((volume.restrict (Ioo τ T)).prod μ_Ω)),
      H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ =
        W⁻¹ *ᵥ quotientFactor xMin xMax Prod.fst (fun p i ↦ ψ p i - ψ_hat p i) ξ)
    (k : Fin (Fintype.card (Fin n))) :
    let volDτΩ := (volume.restrict (Ioo xMin xMax)).prod ((volume.restrict (Ioo τ T)).prod μ_Ω)
    let A := W⁻¹ * W_hat
    let C := continuumCovariance volDτΩ H
    let C_hat := continuumCovariance volDτΩ H_hat
    let hC : C.IsHermitian := continuumCovariance_isHermitian volDτΩ H
    let hChat : C_hat.PosSemidef :=
      continuumCovariance_posSemidef_of_sq_integrable volDτΩ H_hat hHhat_meas hHhat_int
    |hC.eigenvalues₀ k - hChat.isHermitian.eigenvalues₀ k| ≤
      (continuumL2Norm volDτΩ H + continuumL2Norm volDτΩ (fun ξ ↦ A *ᵥ H_hat ξ)) *
        ‖W⁻¹‖ *
        ((4 * (xMax - xMin) * parabolicH1Const ν_min T M_ψ M_ψhat_x / timeWeight τ) *
          (Real.sqrt (∫ θ, burgersResidualEnergy (ν θ) xMin xMax 0 T
              (fun p ↦ ψ (p.1, (p.2, θ))) ∂μ_Ω) +
            Real.sqrt (∫ θ, burgersResidualEnergy (ν θ) xMin xMax 0 T
              (fun p ↦ ψ_hat (p.1, (p.2, θ))) ∂μ_Ω))) +
      ‖Aᵀ * A - 1‖ * ‖C_hat‖ := by
  intro volDτΩ A C C_hat hC hChat
  obtain ⟨hQz_meas, hQz_int, hq_bound⟩ := quotientFactor_l2_le_burgers_window_param μ_Ω
    hν_min hx hτ hτT hM_ψ_nn hM_ψhat_nn ν hν_ge ψ ψ_hat hψ_meas hψhat_meas hψ hψ_hat
    hbc_min hbc_max hic hM_ψ hM_ψhat_x hε_int hεhat_int
  have hweyl := abs_eigenvalues₀_sub_le_of_conj A hC hChat k
  have hcov := continuumCovariance_sub_conj_l2_opNorm_le_quotient volDτΩ W W_hat H H_hat
    hH_meas hHhat_meas hH_int hHhat_int hQz_meas hQz_int hrel
  have hpref_nn :
      0 ≤ (continuumL2Norm volDτΩ H + continuumL2Norm volDτΩ (fun ξ ↦ A *ᵥ H_hat ξ)) * ‖W⁻¹‖ :=
    mul_nonneg (add_nonneg (continuumL2Norm_nonneg _ _) (continuumL2Norm_nonneg _ _))
      (norm_nonneg _)
  have hprod := mul_le_mul_of_nonneg_left hq_bound hpref_nn
  linarith

/-- **Full-Cylinder `[0, T]` Space-Time Hardy PCA Eigenvalue Error Bound**:
On the full cylinder `D = (xMin, xMax) × (0, T)` down to `t = 0`, combining
`quotientFactor_l2_le_full_cylinder_time_hardy` with
`continuumCovariance_sub_conj_l2_opNorm_le_quotient` and `abs_eigenvalues₀_sub_le_of_conj`
controls `|λ_k(C) - λ_k(Ĉ)|` via the mixed space-time derivative `∂_t ∂_x(ψ - ψ̂)`. -/
theorem eigenvalue_perturbation_bound_full_cylinder_time_hardy {n : ℕ} {xMin xMax T : ℝ}
    (hx : xMin < xMax) (hT : 0 < T)
    (W W_hat : Matrix (Fin n) (Fin n) ℝ)
    (H H_hat ψ ψ_hat : ℝ × ℝ → Fin n → ℝ)
    (hH_meas : AEStronglyMeasurable H (cylinderMeasure xMin xMax 0 T))
    (hHhat_meas : AEStronglyMeasurable H_hat (cylinderMeasure xMin xMax 0 T))
    (hH_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H ξ i) ^ 2) (cylinderMeasure xMin xMax 0 T))
    (hHhat_int : Integrable (fun ξ ↦ ∑ i : Fin n, (H_hat ξ i) ^ 2) (cylinderMeasure xMin xMax 0 T))
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hψ_hat : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ_hat ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, t) i = ψ_hat (xMin, t) i)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, t) i = ψ_hat (xMax, t) i)
    (hic : ∀ x ∈ Ioo xMin xMax, ∀ i, ψ (x, 0) i = ψ_hat (x, 0) i)
    (hrel : ∀ᵐ ξ ∂(cylinderMeasure xMin xMax 0 T),
      H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ =
        W⁻¹ *ᵥ quotientFactor xMin xMax id (fun p i ↦ ψ p i - ψ_hat p i) ξ)
    (k : Fin (Fintype.card (Fin n))) :
    let volD := cylinderMeasure xMin xMax 0 T
    let A := W⁻¹ * W_hat
    let C := continuumCovariance volD H
    let C_hat := continuumCovariance volD H_hat
    let hC : C.IsHermitian := continuumCovariance_isHermitian volD H
    let hChat : C_hat.PosSemidef :=
      continuumCovariance_posSemidef_of_sq_integrable volD H_hat hHhat_meas hHhat_int
    |hC.eigenvalues₀ k - hChat.isHermitian.eigenvalues₀ k| ≤
      (continuumL2Norm volD H + continuumL2Norm volD (fun ξ ↦ A *ᵥ H_hat ξ)) *
        ‖W⁻¹‖ *
        ((8 * (xMax - xMin) * T / timeWeight T) *
          continuumL2Norm volD (mixedTimeSpatialDeriv (fun p i ↦ ψ p i - ψ_hat p i))) +
      ‖Aᵀ * A - 1‖ * ‖C_hat‖ := by
  intro volD A C C_hat hC hChat
  let z : ℝ × ℝ → Fin n → ℝ := fun p i ↦ ψ p i - ψ_hat p i
  have hz : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ z ξ i) (Icc xMin xMax ×ˢ Icc 0 T) :=
    fun i ↦ (hψ i).sub (hψ_hat i)
  have hz_min : ∀ t ∈ Icc 0 T, ∀ i, z (xMin, t) i = 0 :=
    fun t ht i ↦ sub_eq_zero.mpr (hbc_min t ht i)
  have hz_max : ∀ t ∈ Icc 0 T, ∀ i, z (xMax, t) i = 0 :=
    fun t ht i ↦ sub_eq_zero.mpr (hbc_max t ht i)
  have hz_ic : ∀ x ∈ Ioo xMin xMax, ∀ i, z (x, 0) i = 0 :=
    fun x hx' i ↦ sub_eq_zero.mpr (hic x hx' i)
  obtain ⟨hQz_meas, hQz_int, hq_bound⟩ := quotientFactor_l2_le_full_cylinder_time_hardy hx hT
    z hz hz_min hz_max hz_ic
  have hweyl := abs_eigenvalues₀_sub_le_of_conj A hC hChat k
  have hcov := continuumCovariance_sub_conj_l2_opNorm_le_quotient volD W W_hat H H_hat
    hH_meas hHhat_meas hH_int hHhat_int hQz_meas hQz_int hrel
  have hpref_nn :
      0 ≤ (continuumL2Norm volD H + continuumL2Norm volD (fun ξ ↦ A *ᵥ H_hat ξ)) * ‖W⁻¹‖ :=
    mul_nonneg (add_nonneg (continuumL2Norm_nonneg _ _) (continuumL2Norm_nonneg _ _))
      (norm_nonneg _)
  have hprod := mul_le_mul_of_nonneg_left hq_bound hpref_nn
  linarith

/-! ### 5. Non-degenerate `n = 2` witness instantiating `eigenvalue_perturbation_bound` -/

/-- Genuine non-zero perturbation instantiation on `n = 2` over `D = (0, 1) × (0, 1)` and window
`D_{1/2} = (0, 1) × (1/2, 1)` at viscosity `ν = 1`, exhibiting distinct head matrices
`W ≠ W_hat` (`Aᵀ A ≠ I`), a non-zero solution difference `ψ - ψ_hat ≠ 0`, and distinct continuum
latent covariance matrices `C ≠ C_hat` while discharging all hypotheses of
`eigenvalue_perturbation_bound` and concluding its quantitative eigenvalue error inequality. -/
theorem nonvacuous_eigenvalue_perturbation_instantiation :
    ∃ (W W_hat : Matrix (Fin 2) (Fin 2) ℝ)
      (H H_hat ψ ψ_hat : ℝ × ℝ → Fin 2 → ℝ),
      let volDτ := cylinderMeasure 0 1 (1 / 2) 1
      let A := W⁻¹ * W_hat
      let C := continuumCovariance volDτ H
      let C_hat := continuumCovariance volDτ H_hat
      W ≠ W_hat ∧
      (fun ξ i ↦ ψ ξ i - ψ_hat ξ i) ≠ 0 ∧
      C ≠ C_hat ∧
      ∃ (hC : C.IsHermitian) (hChat : C_hat.PosSemidef),
        ∀ k : Fin (Fintype.card (Fin 2)),
          |hC.eigenvalues₀ k - hChat.isHermitian.eigenvalues₀ k| ≤
            (continuumL2Norm volDτ H + continuumL2Norm volDτ (fun ξ ↦ A *ᵥ H_hat ξ)) *
              ‖W⁻¹‖ *
              ((4 * (1 - 0) * parabolicH1Const 1 1 2 1 / timeWeight (1 / 2)) *
                (Real.sqrt (burgersResidualEnergy 1 0 1 0 1 ψ) +
                  Real.sqrt (burgersResidualEnergy 1 0 1 0 1 ψ_hat))) +
            ‖Aᵀ * A - 1‖ * ‖C_hat‖ := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W_hat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1)
  let H : ℝ × ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 2 else 1
  let H_hat : ℝ × ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 / 2 else 1
  let ψ : ℝ × ℝ → Fin 2 → ℝ := fun ξ i ↦
    boundaryWeight 0 1 ξ.1 * timeWeight ξ.2 * (if i = 0 then (2 : ℝ) else 1)
  let ψ_hat : ℝ × ℝ → Fin 2 → ℝ := fun ξ _ ↦
    boundaryWeight 0 1 ξ.1 * timeWeight ξ.2
  let volDτ : Measure (ℝ × ℝ) := cylinderMeasure 0 1 (1 / 2) 1
  have hW_ne : W ≠ W_hat := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    dsimp only [W, W_hat] at h00
    simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, ↓reduceIte] at h00
    norm_num at h00
  have hz_ne : (fun ξ i ↦ ψ ξ i - ψ_hat ξ i) ≠ 0 := by
    intro h
    have hpt := congrFun (congrFun h (1 / 2, 1)) 0
    dsimp only [ψ, ψ_hat, Pi.zero_apply] at hpt
    have htw1 : 0 < timeWeight 1 := timeWeight_pos zero_lt_one
    rw [timeWeight_apply] at htw1
    rw [boundaryWeight_apply] at hpt
    norm_num at hpt
    linarith
  have hmeas_volDτ : volDτ.real Set.univ = 1 / 2 := by
    dsimp only [volDτ]
    rw [cylinderMeasure_def, Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioo, Real.volume_Ioo]
    have h1 : (1 : ℝ) - 0 = 1 := by norm_num
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h2, ENNReal.ofReal_one, one_mul, ENNReal.toReal_ofReal (by norm_num)]
  have hC_ne : continuumCovariance volDτ H ≠ continuumCovariance volDτ H_hat := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [continuumCovariance_apply, continuumCovariance_apply] at h00
    dsimp only [H, H_hat] at h00
    simp only [↓reduceIte, integral_const, smul_eq_mul] at h00
    rw [hmeas_volDτ] at h00
    norm_num at h00
  have hH_meas : AEStronglyMeasurable H volDτ := aestronglyMeasurable_const
  have hHhat_meas : AEStronglyMeasurable H_hat volDτ := aestronglyMeasurable_const
  have hH_int : Integrable (fun ξ ↦ ∑ i : Fin 2, (H ξ i) ^ 2) volDτ := by
    dsimp only [H, volDτ]
    exact integrable_cylinder_of_continuousOn
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦
        ∑ i : Fin 2, (if i = (0 : Fin 2) then (2 : ℝ) else 1) ^ 2).continuousOn
  have hHhat_int : Integrable (fun ξ ↦ ∑ i : Fin 2, (H_hat ξ i) ^ 2) volDτ := by
    dsimp only [H_hat, volDτ]
    exact integrable_cylinder_of_continuousOn
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦
        ∑ i : Fin 2, (if i = (0 : Fin 2) then (1 / 2 : ℝ) else 1) ^ 2).continuousOn
  have hψ_cd : ∀ i : Fin 2, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i) := by
    intro i
    dsimp only [ψ]
    simp only [boundaryWeight_apply, timeWeight_apply]
    fun_prop
  have hψhat_cd : ∀ i : Fin 2, ContDiff ℝ 2 (fun ξ ↦ ψ_hat ξ i) := by
    intro _
    dsimp only [ψ_hat]
    simp only [boundaryWeight_apply, timeWeight_apply]
    fun_prop
  have hbc_min : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ψ (0, t) i = ψ_hat (0, t) i := by
    intro t _ i
    simp [ψ, ψ_hat, boundaryWeight_apply]
  have hbc_max : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ψ (1, t) i = ψ_hat (1, t) i := by
    intro t _ i
    simp [ψ, ψ_hat, boundaryWeight_apply]
  have hic : ∀ x ∈ Icc (0 : ℝ) 1, ∀ i, ψ (x, 0) i = ψ_hat (x, 0) i := by
    intro x _ i
    simp [ψ, ψ_hat, timeWeight_apply]
  have hM_ψ : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, |ψ (x, t) i| ≤ 2 := by
    intro x hx t ht i
    have hbw_pos : 0 ≤ boundaryWeight 0 1 x := by
      rw [boundaryWeight_apply]
      nlinarith [hx.1, hx.2]
    have hbw_le1 : boundaryWeight 0 1 x ≤ 1 := by
      rw [boundaryWeight_apply]
      nlinarith [hx.1, hx.2]
    have htw_pos : 0 < timeWeight t := timeWeight_pos ht.1
    have htw_le1 : timeWeight t ≤ 1 := by
      rw [timeWeight_apply]
      linarith [Real.exp_pos (-t)]
    have hc_le : |if i = (0 : Fin 2) then (2 : ℝ) else 1| ≤ 2 := by
      split_ifs <;> norm_num
    dsimp only [ψ]
    rw [abs_mul, abs_mul, abs_of_nonneg hbw_pos, abs_of_pos htw_pos]
    calc boundaryWeight 0 1 x * timeWeight t * |if i = 0 then (2 : ℝ) else 1|
        ≤ 1 * 1 * 2 := by gcongr
      _ = 2 := by ring
  have hM_ψhat_x :
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, |spatialDeriv ψ_hat (x, t) i| ≤ 1 := by
    intro x hx t ht i
    have hd_bw : HasDerivAt (fun y : ℝ ↦ boundaryWeight 0 1 y) (1 - 2 * x) x := by
      have hfn : (fun y : ℝ ↦ boundaryWeight 0 1 y) = fun y ↦ y * (1 - y) := by
        ext y; simp [boundaryWeight_apply]
      rw [hfn]
      have hd := (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring
    have hd_ψhat : HasDerivAt (fun y : ℝ ↦ ψ_hat (y, t) i) ((1 - 2 * x) * timeWeight t) x := by
      simpa only [ψ_hat] using hd_bw.mul_const (timeWeight t)
    rw [spatialDeriv_apply, hd_ψhat.deriv, abs_mul]
    have h1 : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have htw_pos : 0 < timeWeight t := timeWeight_pos ht.1
    have htw_le1 : timeWeight t ≤ 1 := by
      rw [timeWeight_apply]
      linarith [Real.exp_pos (-t)]
    rw [abs_of_pos htw_pos]
    calc |1 - 2 * x| * timeWeight t ≤ 1 * 1 := by gcongr
      _ = 1 := by ring
  have hrel : ∀ᵐ ξ ∂volDτ,
      H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ =
        W⁻¹ *ᵥ quotientFactor 0 1 id (fun p i ↦ ψ p i - ψ_hat p i) ξ := by
    have hrect : volDτ = volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) 1) := by
      dsimp only [volDτ]
      exact cylinderMeasure_eq_restrict 0 1 (1 / 2) 1
    rw [hrect]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    have hbw_pos : 0 < boundaryWeight 0 1 ξ.1 := by
      rw [boundaryWeight_apply]
      nlinarith [hξ.1.1, hξ.1.2]
    have htw_pos : 0 < timeWeight ξ.2 := timeWeight_pos (by linarith [hξ.2.1])
    have hWinv : W⁻¹ = 1 := inv_one
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · dsimp only [W, W_hat, H, H_hat, ψ, ψ_hat]
      rw [hWinv, Matrix.one_mul, Matrix.one_mulVec]
      simp only [Pi.sub_apply, ↓reduceIte, Matrix.mulVec_diagonal, quotientFactor_apply, id_eq]
      field_simp [hbw_pos.ne', htw_pos.ne']
    · dsimp only [W, W_hat, H, H_hat, ψ, ψ_hat]
      rw [hWinv, Matrix.one_mul, Matrix.one_mulVec]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Pi.sub_apply, h10, ↓reduceIte, Matrix.mulVec_diagonal, mul_one, sub_self,
        quotientFactor_apply, id_eq, zero_div]
  refine ⟨W, W_hat, H, H_hat, ψ, ψ_hat, hW_ne, hz_ne, hC_ne,
    continuumCovariance_isHermitian volDτ H,
    continuumCovariance_posSemidef_of_sq_integrable volDτ H_hat hHhat_meas hHhat_int, fun k ↦ ?_⟩
  exact eigenvalue_perturbation_bound zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) W W_hat H H_hat ψ ψ_hat hH_meas hHhat_meas hH_int hHhat_int
    (fun i ↦ (hψ_cd i).contDiffOn) (fun i ↦ (hψhat_cd i).contDiffOn)
    hbc_min hbc_max hic hM_ψ hM_ψhat_x hrel k

end Papers.arxiv_2607_06348
