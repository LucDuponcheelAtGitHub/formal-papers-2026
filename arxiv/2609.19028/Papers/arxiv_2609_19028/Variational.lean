module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "Fast
   inversion of the generalized Fisher transformation of correlation matrices", arXiv:2609.19028
   (v2), https://arxiv.org/abs/2609.19028v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2609_19028.Defs

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Bornology.Basic
import PaperLib.Analysis.Matrix.SchurProduct
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Variational Characterization and Bijectivity of the Generalized Fisher Transformation

Formalization of the variational characterization of the inverse generalized Fisher transformation:
for prescribed strictly lower-triangular vector $z \in \mathbb{R}^{n(n-1)/2}$, the objective
$f(x) = \mathrm{tr}(e^{A[x; z]}) - \mathbf{1}' x$ is real-analytic, strictly convex, and coercive,
with gradient $\nabla f(x) = \mathrm{diag}(e^{A[x; z]}) - \mathbf{1}$ and positive-definite
integral Hessian $H(x) = \int_0^1 e^{s A[x; z]} \circ e^{(1-s) A[x; z]} \, ds$. Consequently $f$
has a unique global minimizer $x^*(z)$ characterizing $\mathrm{diag}(e^{A[x; z]}) = \mathbf{1}$,
$z \mapsto x^*(z)$ is real-analytic, and $\gamma : \mathcal{C}_n \to \mathbb{R}^{n(n-1)/2}$ is a
bijection with real-analytic inverse $\gamma^{-1}(z) = \exp(A[x^*(z); z])$.

## Main declarations

- `contDiff_varObj`: real-analyticity ($C^\omega$) of `varObj z`.
- `hasFDerivAt_varObj`, `fderiv_varObj_apply`: Fréchet derivative and gradient of `varObj z`.
- `hessianMat_quadForm_eq_integral`, `hasFDerivAt_gradVarObj`: integral quadratic form and
  derivative of the gradient map.
- `posDef_hessianMat`, `strictConvexOn_varObj`: positive definiteness of `hessianMat z x` and
  strict convexity of `varObj z`.
- `exp_diag_ge_exp_entry`, `le_varObj_exp_sub`, `tendsto_varObj_cocompact`: spectral diagonal lower
  bound and coercivity of `varObj z`.
- `existsUnique_isMinOn_varObj`, `isMinOn_varObj_iff_exp_diag_eq_one`, `uniqueMinimizer`,
  `uniqueMinimizer_spec`, `eq_uniqueMinimizer_of_exp_diag_eq_one`, `analyticOnNhd_uniqueMinimizer`:
  existence, uniqueness, stationarity characterization, and real-analyticity of $x^*(z)$.
- `gftInv`, `gft_gftInv`, `gftInv_gft`, `bijective_gft`, `analyticOnNhd_gftInv`: bijection
  $\gamma : \mathcal{C}_n \to \mathbb{R}^{n(n-1)/2}$ and real-analyticity of $\gamma^{-1}$.

## Source correspondence

- `arXiv:2609.19028v2`, Section 2 (lines 69–115):
  - Theorem 1: `contDiff_varObj`, `hasFDerivAt_varObj`, `fderiv_varObj_apply`,
    `hessianMat_quadForm_eq_integral`, `hasFDerivAt_gradVarObj`, `posDef_hessianMat`,
    `strictConvexOn_varObj`, `exp_diag_ge_exp_entry`, `le_varObj_exp_sub`,
    `tendsto_varObj_cocompact`, `existsUnique_isMinOn_varObj`,
    `isMinOn_varObj_iff_exp_diag_eq_one`, `uniqueMinimizer`, `uniqueMinimizer_spec`,
    `eq_uniqueMinimizer_of_exp_diag_eq_one`, `analyticOnNhd_uniqueMinimizer`.
  - Corollary 1: `gftInv`, `gft_gftInv`, `gftInv_gft`, `bijective_gft`,
    `analyticOnNhd_gftInv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19028

open scoped Matrix ContDiff Topology Matrix.Norms.L2Operator

attribute [local simp] CorrMat.diag_eq_one
/-! ### Continuous Linear Maps and Smoothness Helpers -/

private def symmWithDiagCLM (n : ℕ) :
    ((Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (symmWithDiagLinearMap n).toContinuousLinearMap

private def diagCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.diagonalLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

private def traceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

private def sumCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

private def projEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ((LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.proj i : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ))).toContinuousLinearMap

private lemma continuous_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma contDiff_symmWithDiag_pair (n : ℕ) :
    ContDiff ℝ ω (fun p : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) ↦ symmWithDiag p.1 p.2) :=
  (symmWithDiagCLM n).contDiff

private lemma contDiff_matExp_symmWithDiag_pair (n : ℕ) :
    ContDiff ℝ ω
      (fun p : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) ↦ matExp (symmWithDiag p.1 p.2)) :=
  (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp (contDiff_symmWithDiag_pair n)

private lemma hasFDerivAt_symmWithDiag {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) :
    HasFDerivAt (symmWithDiag z) (diagCLM n) x := by
  have heq : symmWithDiag z = fun y ↦ symmWithDiag z 0 + diagCLM n y := by
    ext y i j
    have h0 : symmWithDiag z y = symmWithDiag z 0 + Matrix.diagonal y := by
      simpa using symmWithDiag_add_diagonal z 0 y
    exact congrFun (congrFun h0 i) j
  rw [heq]
  exact (diagCLM n).hasFDerivAt.const_add (symmWithDiag z 0)

private lemma hasFDerivAt_matExp_symmWithDiag {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) :
    HasFDerivAt (fun y ↦ matExp (symmWithDiag z y))
      ((TauCeti.expFDeriv ℝ (symmWithDiag z x)).comp (diagCLM n)) x :=
  (TauCeti.hasFDerivAt_exp (symmWithDiag z x)).comp x (hasFDerivAt_symmWithDiag z x)

/-! ### Smoothness and Real-Analyticity of the Variational Objective -/

/-- For each $z \in \mathbb{R}^{n(n-1)/2}$, the variational objective
$f(x) = \mathrm{tr}(e^{A[x; z]}) - \mathbf{1}' x$ is real-analytic ($C^\omega$) on
$\mathbb{R}^n$. -/
theorem contDiff_varObj {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    ContDiff ℝ ω (varObj z) := by
  have h1 : ContDiff ℝ ω (fun x : Fin n → ℝ ↦ matExp (symmWithDiag z x)) :=
    (contDiff_matExp_symmWithDiag_pair n).comp (contDiff_const.prodMk contDiff_id)
  have h2 : ContDiff ℝ ω (fun x : Fin n → ℝ ↦ (matExp (symmWithDiag z x)).trace) :=
    (traceCLM n).contDiff.comp h1
  have h3 : ContDiff ℝ ω (fun x : Fin n → ℝ ↦ ∑ i, x i) := by
    have heq : (fun x : Fin n → ℝ ↦ ∑ i, x i) = sumCLM n := by
      ext x; simp [sumCLM]
    rw [heq]
    exact (sumCLM n).contDiff
  exact h2.sub h3

/-! ### First Derivative and Gradient of the Variational Objective -/

private lemma trace_expFDeriv_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    (TauCeti.expFDeriv ℝ A (Matrix.diagonal u)).trace = ∑ i, (matExp A) i i * u i := by
  rw [TauCeti.expFDeriv_apply_eq_integral A (Matrix.diagonal u)]
  have hint_comm :
      (∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)).trace =
      ∫ t in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)).trace := by
    change (traceCLM n) (∫ t in (0 : ℝ)..1,
      NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)) =
      ∫ t in (0 : ℝ)..1, (traceCLM n)
        (NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A))
    exact ((traceCLM n).intervalIntegral_comp_comm
      (TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul A (Matrix.diagonal u) A)).symm
  rw [hint_comm]
  have hconst : ∀ t : ℝ,
      (NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)).trace =
      (matExp A * Matrix.diagonal u).trace := by
    intro t
    calc
      (NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)).trace
          = (NormedSpace.exp (t • A) *
              (NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = ((NormedSpace.exp (t • A) * NormedSpace.exp ((1 - t) • A)) *
              Matrix.diagonal u).trace := by
            rw [Matrix.mul_assoc]
      _ = (NormedSpace.exp ((t + (1 - t)) • A) * Matrix.diagonal u).trace := by
            rw [← NormedSpace.exp_add_smul A t (1 - t)]
      _ = (matExp A * Matrix.diagonal u).trace := by
            have ht : t + (1 - t) = 1 := by ring
            rw [ht, one_smul, matExp_def]
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Fréchet derivative of $f(x) = \mathrm{tr}(e^{A[x; z]}) - \mathbf{1}' x$ at $x$. -/
theorem hasFDerivAt_varObj {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (varObj z)
      (∑ i : Fin n, ((matExp (symmWithDiag z x)) i i - 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
      x := by
  have h1 : HasFDerivAt (varObj z)
      ((traceCLM n).comp ((TauCeti.expFDeriv ℝ (symmWithDiag z x)).comp (diagCLM n)) - sumCLM n)
      x := by
    have hf : varObj z = fun y : Fin n → ℝ ↦ (matExp (symmWithDiag z y)).trace - sumCLM n y := by
      ext y; simp [varObj_def, sumCLM]
    rw [hf]
    exact ((traceCLM n).hasFDerivAt.comp x (hasFDerivAt_matExp_symmWithDiag z x)).sub
      (sumCLM n).hasFDerivAt
  convert h1 using 1
  ext u
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, sub_apply,
    ContinuousLinearMap.comp_apply, traceCLM, diagCLM, sumCLM,
    LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply]
  change ∑ i, ((matExp (symmWithDiag z x)) i i - 1) * u i =
    (TauCeti.expFDeriv ℝ (symmWithDiag z x) (Matrix.diagonal u)).trace - ∑ i, u i
  rw [trace_expFDeriv_diagonal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Gradient evaluation $\nabla f(x) \cdot u = \sum_i ((e^{A[x; z]})_{ii} - 1) u_i$. -/
theorem fderiv_varObj_apply {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x u : Fin n → ℝ) :
    fderiv ℝ (varObj z) x u = ∑ i, ((matExp (symmWithDiag z x)) i i - 1) * u i := by
  rw [(hasFDerivAt_varObj z x).fderiv]
  simp

/-! ### Second Derivative and Integral Hessian Representation -/

private lemma continuous_matExp_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    Continuous (fun s : ℝ ↦ (matExp (s • A)) i j) := by
  have h1 : Continuous (fun s : ℝ ↦ matExp (s • A)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).continuous.comp
      (continuous_id.smul continuous_const)
  exact (projEntryCLM i j).continuous.comp h1

private lemma intervalIntegrable_hessian_entry {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    IntervalIntegrable
      (fun s : ℝ ↦ (matExp (s • symmWithDiag z x)) i j *
        (matExp ((1 - s) • symmWithDiag z x)) i j)
      MeasureTheory.volume 0 1 := by
  have h1 := continuous_matExp_smul_entry (symmWithDiag z x) i j
  have hsub : Continuous (fun s : ℝ ↦ 1 - s) := continuous_const.sub continuous_id
  have h2 : Continuous (fun s : ℝ ↦ (matExp ((1 - s) • symmWithDiag z x)) i j) := h1.comp hsub
  exact (h1.mul h2).intervalIntegrable 0 1

/-- Quadratic form of the integral Hessian:
$u' H(x) u = \int_0^1 \sum_{i,j} u_i u_j (e^{s A[x; z]})_{ij} (e^{(1-s) A[x; z]})_{ij} \, ds$. -/
theorem hessianMat_quadForm_eq_integral {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x u : Fin n → ℝ) :
    u ⬝ᵥ (hessianMat z x *ᵥ u) =
      ∫ s in (0 : ℝ)..1,
        ∑ i, ∑ j, u i * u j * (matExp (s • symmWithDiag z x)) i j *
          (matExp ((1 - s) • symmWithDiag z x)) i j := by
  have hsum_inner (i : Fin n) :
      u i * (∑ j, hessianMat z x i j * u j) =
      ∫ s in (0 : ℝ)..1,
        ∑ j, (u i * u j) * ((matExp (s • symmWithDiag z x)) i j *
          (matExp ((1 - s) • symmWithDiag z x)) i j) := by
    rw [Finset.mul_sum]
    have hterm (j : Fin n) :
        u i * (hessianMat z x i j * u j) =
        ∫ s in (0 : ℝ)..1,
          (u i * u j) * ((matExp (s • symmWithDiag z x)) i j *
            (matExp ((1 - s) • symmWithDiag z x)) i j) := by
      have hmul : u i * (hessianMat z x i j * u j) = (u i * u j) * hessianMat z x i j := by ring
      rw [hmul, hessianMat_apply, ← intervalIntegral.integral_const_mul]
    simp_rw [hterm]
    rw [← intervalIntegral.integral_finsetSum]
    intro j _
    exact (intervalIntegrable_hessian_entry z x i j).const_mul (u i * u j)
  simp only [dotProduct, Matrix.mulVec]
  simp_rw [hsum_inner]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · intro i _
    have hsum_fn : (fun s : ℝ ↦ ∑ j : Fin n, u i * u j *
        ((matExp (s • symmWithDiag z x)) i j *
          (matExp ((1 - s) • symmWithDiag z x)) i j)) =
        ∑ j : Fin n, fun s : ℝ ↦ u i * u j *
          ((matExp (s • symmWithDiag z x)) i j *
            (matExp ((1 - s) • symmWithDiag z x)) i j) := by
      ext s; simp
    rw [hsum_fn]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦
      (intervalIntegrable_hessian_entry z x i j).const_mul (u i * u j)

private lemma hessianMat_quadForm_eq_integral_hadamard {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x u : Fin n → ℝ) :
    u ⬝ᵥ (hessianMat z x *ᵥ u) =
      ∫ s in (0 : ℝ)..1,
        u ⬝ᵥ ((matExp (s • symmWithDiag z x) ⊙ matExp ((1 - s) • symmWithDiag z x)) *ᵥ u) := by
  rw [hessianMat_quadForm_eq_integral]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma expFDeriv_diagonal_diag_eq_hessian {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x u : Fin n → ℝ) (i : Fin n) :
    (TauCeti.expFDeriv ℝ (symmWithDiag z x) (Matrix.diagonal u)) i i =
      (Matrix.toLin' (hessianMat z x) u) i := by
  set A := symmWithDiag z x
  rw [TauCeti.expFDeriv_apply_eq_integral A (Matrix.diagonal u)]
  have hint_comm :
      (∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)) i i =
      ∫ t in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)) i i := by
    change (projEntryCLM i i) (∫ t in (0 : ℝ)..1,
      NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)) =
      ∫ t in (0 : ℝ)..1, (projEntryCLM i i)
        (NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A))
    exact ((projEntryCLM i i).intervalIntegral_comp_comm
      (TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul A (Matrix.diagonal u) A)).symm
  rw [hint_comm]
  have hrev :
      (∫ t in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - t) • A) * Matrix.diagonal u * NormedSpace.exp (t • A)) i i) =
      ∫ s in (0 : ℝ)..1,
        (NormedSpace.exp (s • A) * Matrix.diagonal u * NormedSpace.exp ((1 - s) • A)) i i := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ ↦
        (NormedSpace.exp (s • A) * Matrix.diagonal u * NormedSpace.exp ((1 - s) • A)) i i)
      (a := (0 : ℝ)) (b := 1) 1
    simpa only [sub_zero, sub_self, sub_sub_cancel] using hsub
  rw [hrev]
  have hentry (s : ℝ) :
      (NormedSpace.exp (s • A) * Matrix.diagonal u * NormedSpace.exp ((1 - s) • A)) i i =
      ∑ j, ((matExp (s • A)) i j * (matExp ((1 - s) • A)) i j) * u j := by
    have hsym : (matExp ((1 - s) • A)).IsSymm :=
      isSymm_matExp ((isSymm_symmWithDiag z x).smul (1 - s))
    simp only [matExp_def, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    have hji : (NormedSpace.exp ((1 - s) • A)) j i = (NormedSpace.exp ((1 - s) • A)) i j :=
      hsym.apply i j
    rw [hji]
    ring
  simp_rw [hentry]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hessianMat_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_mul_const]
  · intro j _
    exact (intervalIntegrable_hessian_entry z x i j).mul_const (u j)

private lemma sum_proj_smul_apply {n : ℕ} (c u : Fin n → ℝ) :
    (∑ i : Fin n, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) u =
    ∑ i, c i * u i := by
  simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Fréchet derivative of the gradient map $x \mapsto \mathrm{diag}(e^{A[x; z]}) - \mathbf{1}$
is the Hessian linear operator $H(x)$. -/
theorem hasFDerivAt_gradVarObj {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y i ↦ (matExp (symmWithDiag z y)) i i - 1)
      (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap x := by
  have hpi := (hasFDerivAt_pi (𝕜 := ℝ)
    (φ := fun i (y : Fin n → ℝ) ↦ (matExp (symmWithDiag z y)) i i - 1)
    (φ' := fun i ↦
      (projEntryCLM i i).comp ((TauCeti.expFDeriv ℝ (symmWithDiag z x)).comp (diagCLM n)))).mpr
    fun i ↦ ((projEntryCLM i i).hasFDerivAt.comp x
      (hasFDerivAt_matExp_symmWithDiag z x)).sub_const 1
  convert hpi using 1
  ext u i
  simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.pi_apply]
  exact (expFDeriv_diagonal_diag_eq_hessian z x u i).symm

/-! ### Positive Definiteness of the Hessian and Strict Convexity -/

/-- For every $z$ and $x$, the integral Hessian $H(x) = \int_0^1 e^{s A} \circ e^{(1-s) A} \, ds$
is strictly positive definite. -/
theorem posDef_hessianMat {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    (hessianMat z x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMat z x)) fun u hu ↦ ?_
  rw [star_trivial, hessianMat_quadForm_eq_integral_hadamard]
  have hcont : Continuous
      (fun s : ℝ ↦
        u ⬝ᵥ ((matExp (s • symmWithDiag z x) ⊙ matExp ((1 - s) • symmWithDiag z x)) *ᵥ u)) := by
    have hlin : (fun s : ℝ ↦
        u ⬝ᵥ ((matExp (s • symmWithDiag z x) ⊙ matExp ((1 - s) • symmWithDiag z x)) *ᵥ u)) =
        (fun s : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, (u i * u j) *
          ((matExp (s • symmWithDiag z x)) i j *
            (matExp ((1 - s) • symmWithDiag z x)) i j)) := by
      ext s
      simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin]
    refine continuous_sum Finset.univ fun i _ ↦ ?_
    refine continuous_sum Finset.univ fun j _ ↦ ?_
    have h1 := continuous_matExp_smul_entry (symmWithDiag z x) i j
    have hsub : Continuous (fun s : ℝ ↦ 1 - s) := continuous_const.sub continuous_id
    have h2 : Continuous (fun s : ℝ ↦ (matExp ((1 - s) • symmWithDiag z x)) i j) := h1.comp hsub
    exact continuous_const.mul (h1.mul h2)
  have hpos : ∀ s : ℝ,
      0 < u ⬝ᵥ ((matExp (s • symmWithDiag z x) ⊙ matExp ((1 - s) • symmWithDiag z x)) *ᵥ u) := by
    intro s
    have hp1 : (matExp (s • symmWithDiag z x)).PosDef :=
      posDef_matExp ((isSymm_symmWithDiag z x).smul s)
    have hp2 : (matExp ((1 - s) • symmWithDiag z x)).PosDef :=
      posDef_matExp ((isSymm_symmWithDiag z x).smul (1 - s))
    have hhad : (matExp (s • symmWithDiag z x) ⊙ matExp ((1 - s) • symmWithDiag z x)).PosDef :=
      hp1.hadamard_of_minEigenvalue_shift hp2
    simpa [star_trivial] using hhad.dotProduct_mulVec_pos hu
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun s _ ↦ le_of_lt (hpos s)) ⟨0, Set.left_mem_Icc.mpr zero_le_one, hpos 0⟩

/-- For every $z \in \mathbb{R}^{n(n-1)/2}$, the variational objective $f(x)$ is strictly convex
on $\mathbb{R}^n$. -/
theorem strictConvexOn_varObj {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    StrictConvexOn ℝ Set.univ (varObj z) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let d : Fin n → ℝ := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  let line : ℝ → (Fin n → ℝ) := fun t ↦ x + t • d
  have hline_deriv (t : ℝ) : HasDerivAt line d t := by
    simpa [line] using ((hasDerivAt_id t).smul_const d).const_add x
  let φ : ℝ → ℝ := fun t ↦ varObj z (line t)
  have hφ_deriv1 (t : ℝ) :
      HasDerivAt φ (∑ i, ((matExp (symmWithDiag z (line t))) i i - 1) * d i) t := by
    have h1 := (hasFDerivAt_varObj z (line t)).comp_hasDerivAt t (hline_deriv t)
    simpa only [Function.comp_def, sum_proj_smul_apply] using h1
  have hφ'_eq : deriv φ = fun t ↦ ∑ i, ((matExp (symmWithDiag z (line t))) i i - 1) * d i := by
    ext t
    exact (hφ_deriv1 t).deriv
  have hφ_deriv2 (t : ℝ) : HasDerivAt (deriv φ) (d ⬝ᵥ (hessianMat z (line t) *ᵥ d)) t := by
    rw [hφ'_eq]
    let dotD : (Fin n → ℝ) →L[ℝ] ℝ :=
      ∑ i : Fin n, d i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    have hcomp := (dotD.hasFDerivAt.comp (line t)
      (hasFDerivAt_gradVarObj z (line t))).comp_hasDerivAt t (hline_deriv t)
    convert hcomp using 1
    · ext s
      simp [dotD, sum_apply, smul_apply, mul_comm]
    · simp [dotD, dotProduct, sum_apply, smul_apply]
  have hφ_sconv : StrictConvexOn ℝ Set.univ φ := by
    refine strictConvexOn_univ_of_deriv2_pos
      ((contDiff_varObj z).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
      fun t ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, (hφ_deriv2 t).deriv]
    simpa [star_trivial] using (posDef_hessianMat z (line t)).dotProduct_mulVec_pos hd
  have hline_comb : line (a * 0 + b * 1) = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    simp only [line, d, mul_zero, mul_one, zero_add]
    ext i
    simp [ha']
    ring
  have h0 : φ 0 = varObj z x := by simp [φ, line]
  have h1 : φ 1 = varObj z y := by simp [φ, line, d]
  have hlt := hφ_sconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  simpa only [smul_eq_mul, hline_comb, h0, h1, φ] using hlt

/-! ### Spectral Diagonal Lower Bound and Coercivity -/

/-- Spectral diagonal inequality: for any real symmetric matrix $A$,
$(e^A)_{ii} \ge e^{A_{ii}}$. -/
theorem exp_diag_ge_exp_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (i : Fin n) :
    Real.exp (A i i) ≤ (matExp A) i i := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let lam : Fin n → ℝ := hH.eigenvalues
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr <| by
    have hdet : U.det * (star U).det = 1 := by
      rw [← Matrix.det_mul, hU_mul_star, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU_mul_star
  have hspec : A = U * Matrix.diagonal lam * star U := by
    have hs := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hs
  have hexp_spec : matExp A = U * Matrix.diagonal (fun k ↦ Real.exp (lam k)) * star U := by
    rw [matExp_def, hspec, ← hU_inv, Matrix.exp_conj U (Matrix.diagonal lam) hU_unit,
      Matrix.exp_diagonal]
    congr 2
    ext k l
    simp only [Matrix.diagonal_apply]
    split_ifs with hkl
    · subst hkl
      simp [Real.exp_eq_exp_ℝ]
    · rfl
  have hA_diag : A i i = ∑ k, (U i k) ^ 2 * lam k := by
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    ring
  have hexp_diag : (matExp A) i i = ∑ k, (U i k) ^ 2 * Real.exp (lam k) := by
    rw [hexp_spec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    ring
  have hweights_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (U i k) ^ 2 :=
    fun k _ ↦ sq_nonneg (U i k)
  have hweights_sum : ∑ k ∈ (Finset.univ : Finset (Fin n)), (U i k) ^ 2 = 1 := by
    have h1 : (U * star U) i i = (1 : Matrix (Fin n) (Fin n) ℝ) i i :=
      congrFun (congrFun hU_mul_star i) i
    simpa [Matrix.mul_apply, Matrix.star_apply, star_trivial, sq] using h1
  rw [hA_diag, hexp_diag]
  simpa [smul_eq_mul] using
    ConvexOn.map_sum_le convexOn_exp hweights_nonneg hweights_sum
      (fun k _ ↦ Set.mem_univ (lam k))

/-- Separable lower bound $f(x) \ge \sum_{i=1}^n (e^{x_i} - x_i)$. -/
theorem le_varObj_exp_sub {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    ∑ i, (Real.exp (x i) - x i) ≤ varObj z x := by
  rw [varObj_def, Matrix.trace, Finset.sum_sub_distrib]
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  simpa using exp_diag_ge_exp_entry (isSymm_symmWithDiag z x) i

private lemma abs_le_exp_sub_of_two_le {t : ℝ} (ht : 2 ≤ |t|) : |t| ≤ Real.exp t - t := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    have hquad : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have hs := Real.sum_le_exp_of_nonneg h0 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    nlinarith
  · rw [abs_of_nonpos h0] at ht ⊢
    have hexp : 0 ≤ Real.exp t := Real.exp_nonneg t
    linarith

/-- Coercivity of $f$: $f(x) \to +\infty$ as $\|x\| \to \infty$. -/
theorem tendsto_varObj_cocompact {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    Filter.Tendsto (varObj z) (Filter.cocompact (Fin n → ℝ)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : Fin n → ℝ) (max M 2), isCompact_closedBall 0 (max M 2), ?_⟩
  intro x hx
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx_le : max M 2 ≤ ‖x‖ := le_of_lt hx
  have hnot : ¬ ∀ i : Fin n, ‖x i‖ < max M 2 := by
    intro hall
    have hlt : ‖x‖ < max M 2 := (pi_norm_lt_iff (by positivity)).mpr hall
    linarith
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hi₀_ge : 2 ≤ |x i₀| := by
    rw [← Real.norm_eq_abs]
    exact le_trans (le_max_right M 2) hi₀
  have hterm_nonneg : ∀ i, 0 ≤ Real.exp (x i) - x i := fun i ↦ by
    have := Real.add_one_le_exp (x i)
    linarith
  calc
    M ≤ max M 2 := le_max_left M 2
    _ ≤ ‖x i₀‖ := hi₀
    _ = |x i₀| := Real.norm_eq_abs (x i₀)
    _ ≤ Real.exp (x i₀) - x i₀ := abs_le_exp_sub_of_two_le hi₀_ge
    _ ≤ ∑ i, (Real.exp (x i) - x i) :=
        Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀)
    _ ≤ varObj z x := le_varObj_exp_sub z x

/-! ### Unique Minimizer and Real-Analyticity -/

/-- For each $z \in \mathbb{R}^{n(n-1)/2}$, $f(x)$ admits a unique global minimizer on
$\mathbb{R}^n$. -/
theorem existsUnique_isMinOn_varObj {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    ∃! x : Fin n → ℝ, IsMinOn (varObj z) Set.univ x := by
  have hcont : Continuous (varObj z) := (contDiff_varObj z).continuous
  have hcoerc := Filter.tendsto_atTop.mp (tendsto_varObj_cocompact z) (varObj z 0 + 1)
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hcoerc
  obtain ⟨K, hK, hK_sub⟩ := hcoerc
  let K' : Set (Fin n → ℝ) := insert 0 K
  have hK' : IsCompact K' := hK.insert 0
  obtain ⟨x₀, _, hx₀_min⟩ := hK'.exists_isMinOn ⟨0, Set.mem_insert 0 K⟩ hcont.continuousOn
  have hx₀_le0 : varObj z x₀ ≤ varObj z 0 := hx₀_min (Set.mem_insert 0 K)
  have hmin : IsMinOn (varObj z) Set.univ x₀ := by
    intro y _
    by_cases hy : y ∈ K'
    · exact hx₀_min hy
    · have hyK : y ∈ Kᶜ := fun h ↦ hy (Set.mem_insert_of_mem 0 h)
      have hge : varObj z 0 + 1 ≤ varObj z y := hK_sub hyK
      exact le_trans hx₀_le0 (le_trans (by linarith) hge)
  refine ⟨x₀, hmin, fun x₁ hx₁ ↦ ?_⟩
  by_contra hne
  have hx₁_le : varObj z x₁ ≤ varObj z x₀ := hx₁ (Set.mem_univ x₀)
  have hx₀_le : varObj z x₀ ≤ varObj z x₁ := hmin (Set.mem_univ x₁)
  have heq : varObj z x₁ = varObj z x₀ := le_antisymm hx₁_le hx₀_le
  have hlt := (strictConvexOn_varObj z).2 (Set.mem_univ x₁) (Set.mem_univ x₀) hne
    (half_pos zero_lt_one) (half_pos zero_lt_one) (add_halves 1)
  have hle : varObj z x₀ ≤ varObj z ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₀) :=
    hmin (Set.mem_univ ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₀))
  simp only [smul_eq_mul, heq] at hlt
  linarith

/-- First-order optimality characterization: $x$ minimizes $f$ on $\mathbb{R}^n$ if and only if
$\mathrm{diag}(e^{A[x; z]}) = \mathbf{1}$. -/
theorem isMinOn_varObj_iff_exp_diag_eq_one {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) :
    IsMinOn (varObj z) Set.univ x ↔ ∀ i, (matExp (symmWithDiag z x)) i i = 1 := by
  constructor
  · intro hmin i
    have hloc : IsLocalMin (varObj z) x := hmin.isLocalMin Filter.univ_mem
    have hf0 : fderiv ℝ (varObj z) x = 0 := hloc.fderiv_eq_zero
    let ei : Fin n → ℝ := Pi.single i (1 : ℝ)
    have hev := congrFun (congrArg DFunLike.coe hf0) ei
    rw [fderiv_varObj_apply, zero_apply] at hev
    have hsum :
        (∑ j : Fin n, ((matExp (symmWithDiag z x)) j j - 1) * ei j) =
        (matExp (symmWithDiag z x)) i i - 1 := by
      rw [Finset.sum_eq_single i
        (fun j _ hne ↦ by simp [ei, Pi.single_eq_of_ne hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [ei]
    linarith
  · intro hdiag y _
    let d : Fin n → ℝ := y - x
    let φ : ℝ → ℝ := fun t ↦ varObj z (x + t • d)
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
      have hcomb : x + (a * t₁ + b * t₂) • d = a • (x + t₁ • d) + b • (x + t₂ • d) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          x i + (a * t₁ + b * t₂) * d i = (a + b) * x i + (a * t₁ + b * t₂) * d i := by
            rw [hab, one_mul]
          _ = a * (x i + t₁ * d i) + b * (x i + t₂ * d i) := by ring
      simpa only [φ, smul_eq_mul, hcomb] using
        (strictConvexOn_varObj z).convexOn.2
          (Set.mem_univ (x + t₁ • d)) (Set.mem_univ (x + t₂ • d)) ha hb hab
    have hφ_deriv0 : HasDerivAt φ 0 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
      have hcomp := (hasFDerivAt_varObj z (x + (0 : ℝ) • d)).comp_hasDerivAt (0 : ℝ) hline
      simpa only [Function.comp_def, sum_proj_smul_apply, zero_smul, add_zero, hdiag,
        sub_self, zero_mul, Finset.sum_const_zero, zero_apply] using hcomp
    have hlim_pos :
        Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [hasDerivAt_iff_tendsto_slope] at hφ_deriv0
      exact hφ_deriv0.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope φ 0 t ≤ slope φ 0 1 := by
      have ht0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
      have ht1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      refine (ht0.and ht1).mono fun t ⟨h0, h1⟩ ↦ ?_
      have hconv_t : φ ((1 - t) • (0 : ℝ) + t • (1 : ℝ)) ≤ (1 - t) • φ 0 + t • φ 1 :=
        hφ_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (by linarith) (le_of_lt h0) (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv_t
      simp only [slope_def_field, sub_zero, div_one]
      rw [div_le_iff₀ h0]
      linarith
    have h0_le_1 : (0 : ℝ) ≤ slope φ 0 1 := le_of_tendsto hlim_pos hev
    have hslope1 : slope φ 0 1 = varObj z y - varObj z x := by
      simp [slope_def_field, φ, d, add_sub_cancel]
    rw [hslope1] at h0_le_1
    exact sub_nonneg.mp h0_le_1

/-- Unique minimizer $x^*(z) = \arg\min_{x \in \mathbb{R}^n} f(x)$. -/
def uniqueMinimizer {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) : Fin n → ℝ :=
  Classical.choose (existsUnique_isMinOn_varObj z).exists

/-- $x^*(z)$ is a global minimizer of `varObj z`. -/
theorem isMinOn_uniqueMinimizer {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    IsMinOn (varObj z) Set.univ (uniqueMinimizer z) :=
  Classical.choose_spec (existsUnique_isMinOn_varObj z).exists

/-- At $x^*(z)$, $\mathrm{diag}(e^{A[x^*(z); z]}) = \mathbf{1}$. -/
theorem uniqueMinimizer_spec {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (i : Fin n) :
    (matExp (symmWithDiag z (uniqueMinimizer z))) i i = 1 :=
  (isMinOn_varObj_iff_exp_diag_eq_one z (uniqueMinimizer z)).mp (isMinOn_uniqueMinimizer z) i

/-- Uniqueness of solutions to $\mathrm{diag}(e^{A[x; z]}) = \mathbf{1}$. -/
theorem eq_uniqueMinimizer_of_exp_diag_eq_one {n : ℕ} {z : Fin (strictLowerDim n) → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i, (matExp (symmWithDiag z x)) i i = 1) :
    x = uniqueMinimizer z :=
  (existsUnique_isMinOn_varObj z).unique
    ((isMinOn_varObj_iff_exp_diag_eq_one z x).mpr hx) (isMinOn_uniqueMinimizer z)

/-- Real-analyticity of $z \mapsto x^*(z)$ via the implicit function theorem. -/
theorem analyticOnNhd_uniqueMinimizer {n : ℕ} :
    AnalyticOnNhd ℝ (uniqueMinimizer (n := n)) Set.univ := by
  intro z₀ _
  let x₀ := uniqueMinimizer z₀
  let u₀ : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) := (z₀, x₀)
  let F : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p i ↦ (matExp (symmWithDiag p.1 p.2)) i i - 1
  have hF_cd : ContDiff ℝ ω F := by
    rw [contDiff_pi]
    intro i
    exact ((projEntryCLM i i).contDiff.comp (contDiff_matExp_symmWithDiag_pair n)).sub
      contDiff_const
  have hF_cda : ContDiffAt ℝ ω F u₀ := hF_cd.contDiffAt
  let H := hessianMat z₀ x₀
  have hH_pd : H.PosDef := posDef_hessianMat z₀ x₀
  have hH_det_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne'
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' H).toContinuousLinearMap
  let Linv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' H⁻¹).toContinuousLinearMap
  have hL_Linv : L.comp Linv = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    ext v i
    simp [L, Linv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_det_unit]
  have hLinv_L : Linv.comp L = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    ext v i
    simp [L, Linv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH_det_unit]
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    { toLinearEquiv :=
        { toFun := L
          invFun := Linv
          left_inv := fun v ↦ congrFun (congrArg DFunLike.coe hLinv_L) v
          right_inv := fun v ↦ congrFun (congrArg DFunLike.coe hL_Linv) v
          map_add' := L.map_add
          map_smul' := L.map_smul }
      continuous_toFun := L.continuous
      continuous_invFun := Linv.continuous }
  have hpartial : fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ
      (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ) = L := by
    have hinr : HasFDerivAt (fun x : Fin n → ℝ ↦ (z₀, x))
        (ContinuousLinearMap.inr ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)) x₀ :=
      (hasFDerivAt_const z₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hcomp : HasFDerivAt (fun x ↦ F (z₀, x))
        (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ
          (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)) x₀ :=
      (hF_cda.differentiableAt (by simp)).hasFDerivAt.comp x₀ hinr
    exact hcomp.unique (hasFDerivAt_gradVarObj z₀ x₀)
  have hinv : (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ
      (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)).IsInvertible := by
    rw [hpartial]
    exact ⟨e, rfl⟩
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let ψ := hF_cda.implicitFunction hω hinv
  have hψ_cda : ContDiffAt ℝ ω ψ z₀ := hF_cda.contDiffAt_implicitFunction hω hinv
  have hψ_ev : ∀ᶠ z in 𝓝 z₀, F (z, ψ z) = F u₀ :=
    hF_cda.eventually_apply_implicitFunction hω hinv
  have hFu₀ : F u₀ = 0 := by
    ext i
    simp [F, u₀, x₀, uniqueMinimizer_spec z₀ i]
  have hψ_eq : ψ =ᶠ[𝓝 z₀] uniqueMinimizer := by
    refine hψ_ev.mono fun z hz ↦ ?_
    rw [hFu₀] at hz
    exact eq_uniqueMinimizer_of_exp_diag_eq_one fun i ↦ by
      have hi := congrFun hz i
      simp only [F, Pi.zero_apply, sub_eq_zero] at hi
      exact hi
  exact (hψ_cda.congr_of_eventuallyEq hψ_eq.symm).analyticAt

/-! ### Bijectivity and Real-Analytic Inverse of the Generalized Fisher Transformation -/

/-- Inverse generalized Fisher transformation $\gamma^{-1}(z) = \exp(A[x^*(z); z])$. -/
@[expose] def gftInv {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) : CorrMat n where
  val := matExp (symmWithDiag z (uniqueMinimizer z))
  posDef := posDef_matExp (isSymm_symmWithDiag z (uniqueMinimizer z))
  diag_eq_one := uniqueMinimizer_spec z

/-- Underlying matrix of `gftInv z`. -/
@[simp] theorem gftInv_val {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    (gftInv z).val = matExp (symmWithDiag z (uniqueMinimizer z)) :=
  rfl

/-- Right inverse property $\gamma(\gamma^{-1}(z)) = z$. -/
@[simp] theorem gft_gftInv {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    gft (gftInv z) = z := by
  rw [gft_def, gftInv_val, matLog_matExp (isSymm_symmWithDiag z (uniqueMinimizer z)),
    vecl_symmWithDiag]

/-- Left inverse property $\gamma^{-1}(\gamma(C)) = C$. -/
@[simp] theorem gftInv_gft {n : ℕ} (C : CorrMat n) :
    gftInv (gft C) = C := by
  let A := matLog C.val
  have hA_symm : A.IsSymm := isSymm_matLog C.posDef
  have hexpA : matExp A = C.val := matExp_matLog C.posDef
  have hA_decomp : symmWithDiag (gft C) A.diag = A := by
    rw [gft_def]
    exact symmWithDiag_vecl_diag hA_symm
  have hdiag_eq : A.diag = uniqueMinimizer (gft C) := by
    refine eq_uniqueMinimizer_of_exp_diag_eq_one fun i ↦ ?_
    rw [hA_decomp, hexpA, C.diag_eq_one i]
  ext i j
  rw [gftInv_val, ← hdiag_eq, hA_decomp, hexpA]

/-- The generalized Fisher transformation $\gamma : \mathcal{C}_n \to \mathbb{R}^{n(n-1)/2}$
is a bijection. -/
theorem bijective_gft {n : ℕ} : Function.Bijective (gft (n := n)) :=
  Function.bijective_iff_has_inverse.mpr ⟨gftInv, gftInv_gft, gft_gftInv⟩

/-- Real-analyticity of $z \mapsto \gamma^{-1}(z) = \exp(A[x^*(z); z])$ on
$\mathbb{R}^{n(n-1)/2}$. -/
theorem analyticOnNhd_gftInv {n : ℕ} :
    AnalyticOnNhd ℝ (fun z : Fin (strictLowerDim n) → ℝ ↦ (gftInv z).val) Set.univ := by
  intro z _
  have hpair : ContDiffAt ℝ ω (fun w ↦ (w, uniqueMinimizer w)) z :=
    contDiffAt_id.prodMk (analyticOnNhd_uniqueMinimizer z (Set.mem_univ z)).contDiffAt
  exact ((contDiff_matExp_symmWithDiag_pair n).contDiffAt.comp z hpair).analyticAt

end Papers.arxiv_2609_19028
