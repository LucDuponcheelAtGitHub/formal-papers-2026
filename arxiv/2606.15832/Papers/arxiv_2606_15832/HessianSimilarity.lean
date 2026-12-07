module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2606_15832.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hessian Characterization of Nested Similarity and Nonconvex Logistic Regression

Spectral maximum-eigenvalue characterization of symmetric operators on `ℝ^d`, stacked-operator and
Gram-operator characterizations of across-group (`δ₁`) and within-group (`δ₂`) similarity,
nonconvex-regularized binary logistic regression calculus and regularizer cancellation, and
multi-dimensional nonconvex joint witnesses for `arXiv:2606.15832v2` under standard Lean axioms.

## Main declarations

* Spectral maximum eigenvalue: `symmMaxEigenvalue`, `symmMaxEigenvalue_le_iff`,
  `symmMaxEigenvalue_eq_norm_of_psd`.
* Hessian characterization of similarity: `acrossGroupHessianOp`, `withinGroupHessianOp`,
  `acrossGroupHessianGram`, `withinGroupHessianGram`, `isAcrossGroupSimilar_iff_opNorm`,
  `isAcrossGroupSimilar_iff_maxEigenvalue`, `isWithinGroupSimilar_iff_opNorm`,
  `isWithinGroupSimilar_iff_maxEigenvalue`, `norm_acrossGroupHessianOp_sq_le`,
  `norm_withinGroupHessianOp_sq_le`.
* Nonconvex logistic regression: `logisticSigmoid`, `logisticWeight`, `logisticSampleLoss`,
  `rankOneSelfOp`, `nonconvexReg`, `logregNonconvexComp`, `designGramScaled`, gradient/Hessian
  formulas, regularizer cancellation, smoothness, and similarity bounds.
* Multi-dimensional (`d = 2`) nonconvex witnesses: `logregWitnessComp`, `logregWitness_mge_n`,
  `logregWitness_ngt_m`, `plWitnessComp`, `plWitness_mge_n`, `plWitness_ngt_m`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* `\label{sec:exp_logreg_hessian}`, `\label{eq:exp_within_group_hess_diff}`: logistic loss,
  nonconvex
  regularizer, and cancellation.
* `\label{sec:exp_estimating_deltas_theory}`,
  `\label{sec:exp_estimating_deltas}`: smoothness bound, stacked/spectral similarity equivalences,
  and operator-norm diagnostic bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15832

open Finset Filter InnerProductSpace MeasureTheory Set Topology
open scoped RealInnerProductSpace

local notation "E " d:max => EuclideanSpace ℝ (Fin d)

/-! ### Finite-dimensional symmetric spectral maximum eigenvalue -/

section
variable {d : ℕ}

/-- Spectral maximum eigenvalue `λ_max(T)` of a symmetric operator `T` on `ℝ^d` (`0 < d`). -/
def symmMaxEigenvalue (hd : 0 < d) (T : E d →L[ℝ] E d)
    (hsym : (T : E d →ₗ[ℝ] E d).IsSymmetric) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    (hsym.eigenvalues finrank_euclideanSpace_fin)

theorem symmMaxEigenvalue_def (hd : 0 < d) (T : E d →L[ℝ] E d)
    (hsym : (T : E d →ₗ[ℝ] E d).IsSymmetric) :
    symmMaxEigenvalue hd T hsym = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      (hsym.eigenvalues finrank_euclideanSpace_fin) := by rfl

/-- Variational Rayleigh-quotient characterization of `symmMaxEigenvalue`. -/
theorem symmMaxEigenvalue_le_iff (hd : 0 < d) (T : E d →L[ℝ] E d)
    (hsym : (T : E d →ₗ[ℝ] E d).IsSymmetric) {c : ℝ} :
    symmMaxEigenvalue hd T hsym ≤ c ↔ ∀ s : E d, ⟪T s, s⟫ ≤ c * ‖s‖ ^ 2 := by
  rw [symmMaxEigenvalue_def, Finset.sup'_le_iff]
  set hn : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  let ev : Fin d → ℝ := hsym.eigenvalues hn
  let b : OrthonormalBasis (Fin d) ℝ (E d) := hsym.eigenvectorBasis hn
  constructor
  · intro hle s
    have hquad : ⟪T s, s⟫ = ∑ i : Fin d, ev i * (b.repr s i) ^ 2 := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have happ : b.repr (T s) i = ev i * b.repr s i :=
        hsym.eigenvectorBasis_apply_self_apply hn s i
      rw [RCLike.inner_apply, conj_trivial, happ]; ring
    have hnorm : ‖s‖ ^ 2 = ∑ i : Fin d, (b.repr s i) ^ 2 := by
      rw [← b.repr.norm_map s, EuclideanSpace.real_norm_sq_eq]
    rw [hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hle i hi) (sq_nonneg _)
  · intro hquad i _
    have hbi := hquad (b i)
    have happ : T (b i) = ev i • b i := hsym.apply_eigenvectorBasis hn i
    rw [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at hbi
    linarith

/-- For a positive semidefinite symmetric operator on `ℝ^d` (`0 < d`), `symmMaxEigenvalue` equals
its operator norm `‖T‖`. -/
theorem symmMaxEigenvalue_eq_norm_of_psd (hd : 0 < d) (T : E d →L[ℝ] E d)
    (hsym : (T : E d →ₗ[ℝ] E d).IsSymmetric) (hpsd : ∀ s : E d, 0 ≤ ⟪T s, s⟫) :
    symmMaxEigenvalue hd T hsym = ‖T‖ := by
  apply le_antisymm
  · rw [symmMaxEigenvalue_le_iff]; intro s
    calc ⟪T s, s⟫ ≤ ‖T s‖ * ‖s‖ := real_inner_le_norm (T s) s
      _ ≤ (‖T‖ * ‖s‖) * ‖s‖ := mul_le_mul_of_nonneg_right (T.le_opNorm s) (norm_nonneg s)
      _ = ‖T‖ * ‖s‖ ^ 2 := by ring
  · set M : ℝ := symmMaxEigenvalue hd T hsym
    have hquad_M := (symmMaxEigenvalue_le_iff hd T hsym).mp le_rfl
    set hn : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
    let ev : Fin d → ℝ := hsym.eigenvalues hn
    let b : OrthonormalBasis (Fin d) ℝ (E d) := hsym.eigenvectorBasis hn
    have hev_bounds : ∀ i : Fin d, 0 ≤ ev i ∧ ev i ≤ M := fun i ↦ by
      have h1 := hpsd (b i); have h2 := hquad_M (b i)
      have happ : T (b i) = ev i • b i := hsym.apply_eigenvectorBasis hn i
      rw [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hM : 0 ≤ M := (hev_bounds ⟨0, hd⟩).1.trans (hev_bounds ⟨0, hd⟩).2
    refine T.opNorm_le_bound hM fun s ↦ le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg s))
    have hTs : ‖T s‖ ^ 2 = ∑ i : Fin d, (ev i) ^ 2 * (b.repr s i) ^ 2 := by
      rw [← b.repr.norm_map (T s), EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have happ : b.repr (T s) i = ev i * b.repr s i :=
        hsym.eigenvectorBasis_apply_self_apply hn s i
      rw [happ, mul_pow]
    have hs : ‖s‖ ^ 2 = ∑ i : Fin d, (b.repr s i) ^ 2 := by
      rw [← b.repr.norm_map s, EuclideanSpace.real_norm_sq_eq]
    rw [hTs, mul_pow, hs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hev_bounds i).1 (hev_bounds i).2 2) (sq_nonneg _)

end

/-! ### Stacked Hessian characterization of `δ₁`- and `δ₂`-similarity -/

private def stackPiLpOp {d : ℕ} {ι : Type*} (w : ℝ) (D : ι → E d →L[ℝ] E d) :
    E d →L[ℝ] PiLp 2 (fun _ : ι ↦ E d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E d)).symm.toContinuousLinearMap
    |>.comp (ContinuousLinearMap.pi fun k ↦ w • D k)

private lemma norm_stackPiLpOp_apply_sq {d : ℕ} {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (D : ι → E d →L[ℝ] E d) (s : E d) :
    ‖stackPiLpOp (Real.sqrt c)⁻¹ D s‖ ^ 2 = c⁻¹ * ∑ k : ι, ‖D k s‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖(Real.sqrt c)⁻¹ • D k s‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hc]

private lemma norm_stackPiLpOp_sq_le {d : ℕ} {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (D : ι → E d →L[ℝ] E d) :
    ‖stackPiLpOp (Real.sqrt c)⁻¹ D‖ ^ 2 ≤ c⁻¹ * ∑ k : ι, ‖D k‖ ^ 2 := by
  set R : ℝ := c⁻¹ * ∑ k : ι, ‖D k‖ ^ 2
  have hR : 0 ≤ R := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle : ‖stackPiLpOp (Real.sqrt c)⁻¹ D‖ ≤ Real.sqrt R := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg R) fun s ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg s))
    rw [norm_stackPiLpOp_apply_sq hc, mul_pow, Real.sq_sqrt hR]; simp only [R, mul_assoc]
    rw [Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((D k).le_opNorm s) 2
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hR)

/-- Stacked across-group Hessian deviation operator `𝒜₁(x) : ℝ^d → (ℝ^d)^n`. -/
def acrossGroupHessianOp {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    E d →L[ℝ] PiLp 2 (fun _ : Fin n ↦ E d) :=
  stackPiLpOp (Real.sqrt (n : ℝ))⁻¹
    (fun i ↦ TauCeti.hessianOperator (groupObj fij i) x - TauCeti.hessianOperator (avgObj fij) x)

theorem acrossGroupHessianOp_def {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    ⇑(acrossGroupHessianOp fij x) = fun s ↦ WithLp.toLp 2 fun i ↦ (Real.sqrt (n : ℝ))⁻¹ •
      ((TauCeti.hessianOperator (groupObj fij i) x -
        TauCeti.hessianOperator (avgObj fij) x) s) := by rfl

@[simp] theorem acrossGroupHessianOp_apply {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ)
    (x s : E d) :
    acrossGroupHessianOp fij x s = WithLp.toLp 2 fun i ↦ (Real.sqrt (n : ℝ))⁻¹ •
      ((TauCeti.hessianOperator (groupObj fij i) x -
        TauCeti.hessianOperator (avgObj fij) x) s) := by rfl

/-- Stacked within-group Hessian deviation operator `𝒜₂(x) : ℝ^d → (ℝ^d)^{n × m}`. -/
def withinGroupHessianOp {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    E d →L[ℝ] PiLp 2 (fun _ : Fin n × Fin m ↦ E d) :=
  stackPiLpOp (Real.sqrt ((n : ℝ) * (m : ℝ)))⁻¹
    (fun p ↦
      TauCeti.hessianOperator (fij p.1 p.2) x - TauCeti.hessianOperator (groupObj fij p.1) x)

theorem withinGroupHessianOp_def {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    ⇑(withinGroupHessianOp fij x) = fun s ↦ WithLp.toLp 2 fun p ↦
      (Real.sqrt ((n : ℝ) * (m : ℝ)))⁻¹ • ((TauCeti.hessianOperator (fij p.1 p.2) x -
        TauCeti.hessianOperator (groupObj fij p.1) x) s) := by rfl

@[simp] theorem withinGroupHessianOp_apply {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ)
    (x s : E d) :
    withinGroupHessianOp fij x s = WithLp.toLp 2 fun p ↦
      (Real.sqrt ((n : ℝ) * (m : ℝ)))⁻¹ • ((TauCeti.hessianOperator (fij p.1 p.2) x -
        TauCeti.hessianOperator (groupObj fij p.1) x) s) := by rfl

/-- Across-group Hessian Gram operator `(1 / n) • ∑ i, (∇^2 f_i - ∇^2 f)† (∇^2 f_i - ∇^2 f)`. -/
def acrossGroupHessianGram {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    E d →L[ℝ] E d :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    (TauCeti.hessianOperator (groupObj fij i) x -
      TauCeti.hessianOperator (avgObj fij) x).adjoint.comp
      (TauCeti.hessianOperator (groupObj fij i) x - TauCeti.hessianOperator (avgObj fij) x)

theorem acrossGroupHessianGram_def {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    acrossGroupHessianGram fij x = (n : ℝ)⁻¹ • ∑ i : Fin n,
      (TauCeti.hessianOperator (groupObj fij i) x -
        TauCeti.hessianOperator (avgObj fij) x).adjoint.comp
        (TauCeti.hessianOperator (groupObj fij i) x -
          TauCeti.hessianOperator (avgObj fij) x) := by rfl

@[simp] theorem acrossGroupHessianGram_apply {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ)
    (x s : E d) :
    acrossGroupHessianGram fij x s = (n : ℝ)⁻¹ • ∑ i : Fin n,
      (TauCeti.hessianOperator (groupObj fij i) x -
        TauCeti.hessianOperator (avgObj fij) x).adjoint
        ((TauCeti.hessianOperator (groupObj fij i) x -
          TauCeti.hessianOperator (avgObj fij) x) s) := by
  rw [acrossGroupHessianGram_def, smul_apply, sum_apply]; rfl

/-- Symmetry of `acrossGroupHessianGram fij x`. -/
theorem isSymmetric_acrossGroupHessianGram {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    (acrossGroupHessianGram fij x : E d →ₗ[ℝ] E d).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, acrossGroupHessianGram_apply, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right])

/-- Within-group Hessian Gram operator
`(1 / (n * m)) • ∑ i, ∑ j, (∇^2 f_{i,j} - ∇^2 f_i)† (∇^2 f_{i,j} - ∇^2 f_i)`. -/
def withinGroupHessianGram {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    E d →L[ℝ] E d :=
  ((n : ℝ) * (m : ℝ))⁻¹ • ∑ i : Fin n, ∑ j : Fin m,
    (TauCeti.hessianOperator (fij i j) x -
      TauCeti.hessianOperator (groupObj fij i) x).adjoint.comp
      (TauCeti.hessianOperator (fij i j) x - TauCeti.hessianOperator (groupObj fij i) x)

theorem withinGroupHessianGram_def {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    withinGroupHessianGram fij x = ((n : ℝ) * (m : ℝ))⁻¹ • ∑ i : Fin n, ∑ j : Fin m,
      (TauCeti.hessianOperator (fij i j) x -
        TauCeti.hessianOperator (groupObj fij i) x).adjoint.comp
        (TauCeti.hessianOperator (fij i j) x -
          TauCeti.hessianOperator (groupObj fij i) x) := by rfl

@[simp] theorem withinGroupHessianGram_apply {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ)
    (x s : E d) :
    withinGroupHessianGram fij x s = ((n : ℝ) * (m : ℝ))⁻¹ • ∑ i : Fin n, ∑ j : Fin m,
      (TauCeti.hessianOperator (fij i j) x - TauCeti.hessianOperator (groupObj fij i) x).adjoint
        ((TauCeti.hessianOperator (fij i j) x -
          TauCeti.hessianOperator (groupObj fij i) x) s) := by
  rw [withinGroupHessianGram_def, smul_apply, sum_apply]; simp only [sum_apply]; rfl

/-- Symmetry of `withinGroupHessianGram fij x`. -/
theorem isSymmetric_withinGroupHessianGram {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    (withinGroupHessianGram fij x : E d →ₗ[ℝ] E d).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, withinGroupHessianGram_apply, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

private lemma tendsto_sum_univ {ι α : Type*} [Fintype ι] {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (h : ∀ k, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun a ↦ ∑ k : ι, f k a) l (𝓝 (∑ k : ι, g k)) := by
  classical
  simpa using Finset.induction_on Finset.univ (by simp [tendsto_const_nhds])
    fun k s hk ih ↦ by simp_rw [Finset.sum_insert hk]; exact (h k).add ih

private lemma continuous_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ k, Continuous (f k)) : Continuous (fun t ↦ ∑ k : ι, f k t) := by
  classical
  simpa using Finset.induction_on Finset.univ continuous_const
    fun k s hk ih ↦ by simp_rw [Finset.sum_insert hk]; exact (h k).add ih

private lemma integral_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ k, IntervalIntegrable (f k) volume 0 1) :
    ∑ k : ι, ∫ t in (0 : ℝ)..1, f k t = ∫ t in (0 : ℝ)..1, ∑ k : ι, f k t := by
  classical
  suffices hfin : ∀ s : Finset ι,
      IntervalIntegrable (fun t ↦ ∑ k ∈ s, f k t) volume 0 1 ∧
        ∑ k ∈ s, ∫ t in (0 : ℝ)..1, f k t = ∫ t in (0 : ℝ)..1, ∑ k ∈ s, f k t from
    (hfin Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    refine ⟨(h k).add ih.1, ?_⟩
    rw [ih.2, intervalIntegral.integral_add (h k) ih.1]

private lemma sq_integral_unit_le {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ τ in (0 : ℝ)..1, g τ) ^ 2 ≤ ∫ τ in (0 : ℝ)..1, (g τ) ^ 2 := by
  set m : ℝ := ∫ τ in (0 : ℝ)..1, g τ
  have h1 : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun τ ↦ (g τ) ^ 2) volume 0 1 := (hg.pow 2).intervalIntegrable 0 1
  have hnn : 0 ≤ ∫ τ in (0 : ℝ)..1, (g τ - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun τ _ ↦ sq_nonneg _
  have hexp : (fun τ ↦ (g τ - m) ^ 2) = fun τ ↦ (g τ) ^ 2 - (2 * m) * g τ + m ^ 2 := by
    ext τ; ring
  rw [hexp, intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnn
  simp only [sub_zero, one_smul] at hnn
  nlinarith

private theorem mean_sq_diff_le_iff_stackPiLpOp {d : ℕ} {ι : Type*} [Fintype ι]
    {c δ : ℝ} (hc : 0 ≤ c) {G : ι → E d → E d} {D : ι → E d → (E d →L[ℝ] E d)}
    (hderiv : ∀ k x, HasFDerivAt (G k) (D k x) x) (hcont : ∀ k, Continuous (D k)) :
    (0 ≤ δ ∧ ∀ x y : E d, c⁻¹ * ∑ k : ι, ‖G k x - G k y‖ ^ 2 ≤ δ ^ 2 * ‖x - y‖ ^ 2) ↔
      ∀ x : E d, ‖stackPiLpOp (Real.sqrt c)⁻¹ (fun k ↦ D k x)‖ ≤ δ := by
  constructor
  · rintro ⟨hδ, hG⟩ x
    refine ContinuousLinearMap.opNorm_le_bound _ hδ fun s ↦ ?_
    have hlim : Tendsto (fun α : ℝ ↦ c⁻¹ * ∑ k : ι, ‖α⁻¹ • (G k (x + α • s) - G k x)‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (c⁻¹ * ∑ k : ι, ‖D k x s‖ ^ 2)) := by
      refine tendsto_const_nhds.mul (tendsto_sum_univ fun k ↦ ?_)
      have hγ : HasDerivAt (fun α : ℝ ↦ x + α • s) s (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const s).const_add x
      have hφ : HasDerivAt (fun α : ℝ ↦ G k (x + α • s)) (D k x s) (0 : ℝ) := by
        have hcomp : HasDerivAt ((G k) ∘ fun α : ℝ ↦ x + α • s)
            (D k (x + (0 : ℝ) • s) s) (0 : ℝ) :=
          (hderiv k (x + (0 : ℝ) • s)).comp_hasDerivAt (0 : ℝ) hγ
        simpa [Function.comp_def] using hcomp
      exact (Tendsto.norm (by simpa using hφ.tendsto_slope_zero_right)).pow (2 : ℕ)
    have hev : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        c⁻¹ * ∑ k : ι, ‖α⁻¹ • (G k (x + α • s) - G k x)‖ ^ 2 ≤ δ ^ 2 * ‖s‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hstep := hG (x + α • s) x
      rw [show x + α • s - x = α • s by abel, norm_smul, Real.norm_of_nonneg hα.le,
        mul_pow] at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (sq_nonneg α))
      have hlhs : (α ^ 2)⁻¹ * (c⁻¹ * ∑ k : ι, ‖G k (x + α • s) - G k x‖ ^ 2) =
          c⁻¹ * ∑ k : ι, ‖α⁻¹ • (G k (x + α • s) - G k x)‖ ^ 2 := by
        rw [← mul_assoc, mul_comm (α ^ 2)⁻¹, mul_assoc, Finset.mul_sum]
        exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), mul_pow, inv_pow])
      rwa [hlhs, show (α ^ 2)⁻¹ * (δ ^ 2 * (α ^ 2 * ‖s‖ ^ 2)) = δ ^ 2 * ‖s‖ ^ 2 by
        field_simp [hα.ne']] at hmul
    refine le_of_sq_le_sq ?_ (mul_nonneg hδ (norm_nonneg s))
    rw [norm_stackPiLpOp_apply_sq hc, mul_pow]
    exact le_of_tendsto hlim hev
  · intro hA
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (hA 0)
    refine ⟨hδ, fun x y ↦ ?_⟩
    set s : E d := y - x
    let γ : ℝ → E d := fun τ ↦ x + τ • s
    have hcont_k : ∀ k : ι, Continuous (fun τ : ℝ ↦ D k (γ τ) s) := fun k ↦
      ((hcont k).comp (by fun_prop)).clm_apply continuous_const
    have hk_bound : ∀ k : ι, ‖G k x - G k y‖ ^ 2 ≤ ∫ τ in (0 : ℝ)..1, ‖D k (γ τ) s‖ ^ 2 := by
      intro k
      have hftc : ∫ τ in (0 : ℝ)..1, D k (γ τ) s = G k y - G k x := by
        have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ G k (γ t)) (D k (γ τ) s) τ :=
          fun τ _ ↦ (hderiv k (γ τ)).comp_hasDerivAt τ
            (by simpa [γ] using ((hasDerivAt_id' τ).smul_const s).const_add x)
        simpa [γ, s] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((hcont_k k).intervalIntegrable 0 1)
      have hnorm_le : ‖G k x - G k y‖ ≤ ∫ τ in (0 : ℝ)..1, ‖D k (γ τ) s‖ := by
        rw [norm_sub_rev, ← hftc]
        exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
        (sq_integral_unit_le (hcont_k k).norm)
    calc c⁻¹ * ∑ k : ι, ‖G k x - G k y‖ ^ 2
        ≤ c⁻¹ * ∑ k : ι, ∫ τ in (0 : ℝ)..1, ‖D k (γ τ) s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_bound k) (by positivity)
      _ = ∫ τ in (0 : ℝ)..1, ‖stackPiLpOp (Real.sqrt c)⁻¹ (fun k ↦ D k (γ τ)) s‖ ^ 2 := by
          have hint : ∑ k : ι, ∫ τ in (0 : ℝ)..1, ‖D k (γ τ) s‖ ^ 2 =
              ∫ τ in (0 : ℝ)..1, ∑ k : ι, ‖D k (γ τ) s‖ ^ 2 :=
            integral_sum_univ (f := fun k τ ↦ ‖D k (γ τ) s‖ ^ 2)
              fun k ↦ ((hcont_k k).norm.pow 2).intervalIntegrable 0 1
          rw [hint, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun τ _ ↦
            (norm_stackPiLpOp_apply_sq hc (fun k ↦ D k (γ τ)) s).symm
      _ ≤ ∫ _τ in (0 : ℝ)..1, δ ^ 2 * ‖s‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
            fun τ _ ↦ ?_
          · have hsum_cont : Continuous (fun τ : ℝ ↦ c⁻¹ * ∑ k : ι, ‖D k (γ τ) s‖ ^ 2) :=
              continuous_const.mul (continuous_sum_univ fun k ↦ (hcont_k k).norm.pow 2)
            exact (hsum_cont.congr fun τ ↦
              (norm_stackPiLpOp_apply_sq hc _ s).symm).intervalIntegrable 0 1
          · have hop := ((stackPiLpOp (Real.sqrt c)⁻¹ (fun k ↦ D k (γ τ))).le_opNorm s).trans
              (mul_le_mul_of_nonneg_right (hA (γ τ)) (norm_nonneg s))
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = δ ^ 2 * ‖x - y‖ ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul, norm_sub_rev]

/-- **Hessian operator-norm characterization of `δ₁`-similarity (Part (i)):**
for `C^2` group objectives, `IsAcrossGroupSimilar fij δ₁` holds iff
`‖acrossGroupHessianOp fij x‖ ≤ δ₁` for all `x ∈ ℝ^d`. -/
theorem isAcrossGroupSimilar_iff_opNorm {d n m : ℕ} {fij : Fin n → Fin m → E d → ℝ} {δ₁ : ℝ}
    (hc2 : ∀ i : Fin n, ContDiff ℝ 2 (groupObj fij i)) :
    IsAcrossGroupSimilar fij δ₁ ↔ ∀ x : E d, ‖acrossGroupHessianOp fij x‖ ≤ δ₁ := by
  have havg_c2 : ContDiff ℝ 2 (avgObj fij) := by
    rw [avgObj_def]; exact contDiff_const.mul (ContDiff.sum fun i _ ↦ hc2 i)
  let G : Fin n → E d → E d := fun i x ↦ gradient (groupObj fij i) x - gradient (avgObj fij) x
  let D : Fin n → E d → (E d →L[ℝ] E d) :=
    fun i x ↦ TauCeti.hessianOperator (groupObj fij i) x - TauCeti.hessianOperator (avgObj fij) x
  have hderiv : ∀ i x, HasFDerivAt (G i) (D i x) x := fun i x ↦
    (hc2 i).contDiffAt.hasFDerivAt_gradient.sub havg_c2.contDiffAt.hasFDerivAt_gradient
  have hcont : ∀ i, Continuous (D i) := fun i ↦
    ((hc2 i).contDiff_hessianOperator (m := 0) (by simp)).continuous.sub
      (havg_c2.contDiff_hessianOperator (m := 0) (by simp)).continuous
  rw [isAcrossGroupSimilar_iff]
  simp_rw [show ∀ i (x y : E d),
    gradient (groupObj fij i) x - gradient (avgObj fij) x - gradient (groupObj fij i) y +
      gradient (avgObj fij) y = G i x - G i y from fun i x y ↦ by simp only [G]; abel]
  exact mean_sq_diff_le_iff_stackPiLpOp (Nat.cast_nonneg n) hderiv hcont

/-- **Spectral characterization of `δ₁`-similarity (Part (i)):**
for `0 < d`, `0 ≤ δ₁`, and `C^2` group objectives, `IsAcrossGroupSimilar fij δ₁` holds iff the
maximum eigenvalue of `acrossGroupHessianGram fij x` is at most `δ₁ ^ 2` everywhere. -/
theorem isAcrossGroupSimilar_iff_maxEigenvalue {d n m : ℕ} (hd : 0 < d)
    {fij : Fin n → Fin m → E d → ℝ} {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hc2 : ∀ i : Fin n, ContDiff ℝ 2 (groupObj fij i)) :
    IsAcrossGroupSimilar fij δ₁ ↔ ∀ x : E d,
      symmMaxEigenvalue hd (acrossGroupHessianGram fij x)
        (isSymmetric_acrossGroupHessianGram fij x) ≤ δ₁ ^ 2 := by
  rw [isAcrossGroupSimilar_iff_opNorm hc2]
  refine forall_congr' fun x ↦ ?_
  rw [symmMaxEigenvalue_le_iff, ContinuousLinearMap.opNorm_le_iff hδ₁]
  refine forall_congr' fun s ↦ ?_
  have hquad : ⟪acrossGroupHessianGram fij x s, s⟫ = ‖acrossGroupHessianOp fij x s‖ ^ 2 := by
    rw [acrossGroupHessianGram_apply, real_inner_smul_left, sum_inner]
    have hnorm : ‖acrossGroupHessianOp fij x s‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(TauCeti.hessianOperator (groupObj fij i) x -
          TauCeti.hessianOperator (avgObj fij) x) s‖ ^ 2 :=
      norm_stackPiLpOp_apply_sq (Nat.cast_nonneg n) _ s
    rw [hnorm]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [hquad, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg (acrossGroupHessianOp fij x s))
    (mul_nonneg hδ₁ (norm_nonneg s))).symm

/-- **Hessian operator-norm characterization of `δ₂`-similarity (Part (ii)):**
for `C^2` sample components, `IsWithinGroupSimilar fij δ₂` holds iff
`‖withinGroupHessianOp fij x‖ ≤ δ₂` for all `x ∈ ℝ^d`. -/
theorem isWithinGroupSimilar_iff_opNorm {d n m : ℕ} {fij : Fin n → Fin m → E d → ℝ} {δ₂ : ℝ}
    (hc2 : ∀ i j, ContDiff ℝ 2 (fij i j)) :
    IsWithinGroupSimilar fij δ₂ ↔ ∀ x : E d, ‖withinGroupHessianOp fij x‖ ≤ δ₂ := by
  have hgrp_c2 : ∀ i : Fin n, ContDiff ℝ 2 (groupObj fij i) := fun i ↦ by
    rw [groupObj_def]; exact contDiff_const.mul (ContDiff.sum fun j _ ↦ hc2 i j)
  let G : Fin n × Fin m → E d → E d :=
    fun p x ↦ gradient (fij p.1 p.2) x - gradient (groupObj fij p.1) x
  let D : Fin n × Fin m → E d → (E d →L[ℝ] E d) := fun p x ↦
    TauCeti.hessianOperator (fij p.1 p.2) x - TauCeti.hessianOperator (groupObj fij p.1) x
  have hderiv : ∀ p x, HasFDerivAt (G p) (D p x) x := fun p x ↦
    (hc2 p.1 p.2).contDiffAt.hasFDerivAt_gradient.sub
      (hgrp_c2 p.1).contDiffAt.hasFDerivAt_gradient
  have hcont : ∀ p, Continuous (D p) := fun p ↦
    ((hc2 p.1 p.2).contDiff_hessianOperator (m := 0) (by simp)).continuous.sub
      ((hgrp_c2 p.1).contDiff_hessianOperator (m := 0) (by simp)).continuous
  have hsum : ∀ x y : E d,
      (∑ i : Fin n, ∑ j : Fin m,
        ‖gradient (fij i j) x - gradient (groupObj fij i) x -
          gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2) =
      ∑ p : Fin n × Fin m, ‖G p x - G p y‖ ^ 2 := fun x y ↦ by
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ ↦ by congr 1; congr 1; simp only [G]; abel
  rw [isWithinGroupSimilar_iff]; simp_rw [hsum]
  exact mean_sq_diff_le_iff_stackPiLpOp
    (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) hderiv hcont

/-- **Spectral characterization of `δ₂`-similarity (Part (ii)):**
for `0 < d`, `0 ≤ δ₂`, and `C^2` sample components, `IsWithinGroupSimilar fij δ₂` holds iff the
maximum eigenvalue of `withinGroupHessianGram fij x` is at most `δ₂ ^ 2` everywhere. -/
theorem isWithinGroupSimilar_iff_maxEigenvalue {d n m : ℕ} (hd : 0 < d)
    {fij : Fin n → Fin m → E d → ℝ} {δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hc2 : ∀ i j, ContDiff ℝ 2 (fij i j)) :
    IsWithinGroupSimilar fij δ₂ ↔ ∀ x : E d,
      symmMaxEigenvalue hd (withinGroupHessianGram fij x)
        (isSymmetric_withinGroupHessianGram fij x) ≤ δ₂ ^ 2 := by
  rw [isWithinGroupSimilar_iff_opNorm hc2]
  refine forall_congr' fun x ↦ ?_
  rw [symmMaxEigenvalue_le_iff, ContinuousLinearMap.opNorm_le_iff hδ₂]
  refine forall_congr' fun s ↦ ?_
  have hquad : ⟪withinGroupHessianGram fij x s, s⟫ = ‖withinGroupHessianOp fij x s‖ ^ 2 := by
    rw [withinGroupHessianGram_apply, real_inner_smul_left, sum_inner]
    simp_rw [sum_inner]
    have hnorm : ‖withinGroupHessianOp fij x s‖ ^ 2 = ((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ p : Fin n × Fin m, ‖(TauCeti.hessianOperator (fij p.1 p.2) x -
          TauCeti.hessianOperator (groupObj fij p.1) x) s‖ ^ 2 :=
      norm_stackPiLpOp_apply_sq (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) _ s
    rw [hnorm, Fintype.sum_prod_type]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [hquad, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg (withinGroupHessianOp fij x s))
    (mul_nonneg hδ₂ (norm_nonneg s))).symm

/-- Conservative operator-norm diagnostic upper bound for `acrossGroupHessianOp`. -/
theorem norm_acrossGroupHessianOp_sq_le {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    ‖acrossGroupHessianOp fij x‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖TauCeti.hessianOperator (groupObj fij i) x - TauCeti.hessianOperator (avgObj fij) x‖ ^ 2 :=
  norm_stackPiLpOp_sq_le (Nat.cast_nonneg n) _

/-- Conservative operator-norm diagnostic upper bound for `withinGroupHessianOp`. -/
theorem norm_withinGroupHessianOp_sq_le {d n m : ℕ} (fij : Fin n → Fin m → E d → ℝ) (x : E d) :
    ‖withinGroupHessianOp fij x‖ ^ 2 ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      ‖TauCeti.hessianOperator (fij i j) x - TauCeti.hessianOperator (groupObj fij i) x‖ ^ 2 := by
  have hle : ‖withinGroupHessianOp fij x‖ ^ 2 ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
      ‖TauCeti.hessianOperator (fij p.1 p.2) x -
        TauCeti.hessianOperator (groupObj fij p.1) x‖ ^ 2 :=
    norm_stackPiLpOp_sq_le (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) _
  rwa [Fintype.sum_prod_type] at hle

/-! ### Nonconvex-regularized binary logistic regression -/

/-- Standard logistic sigmoid `σ(t) = (1 + exp(-t))⁻¹`. -/
def logisticSigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

theorem logisticSigmoid_def : logisticSigmoid = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ := by rfl

@[simp] theorem logisticSigmoid_apply (t : ℝ) :
    logisticSigmoid t = (1 + Real.exp (-t))⁻¹ := by rfl

private lemma hasDerivAt_logisticSigmoid (t : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid t * (1 - logisticSigmoid t)) t := by
  have hpos : 0 < 1 + Real.exp (-t) := by positivity
  have hinner : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp (-z)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id' t).neg.exp).const_add 1
  refine (hinner.inv hpos.ne').congr_deriv ?_
  simp only [logisticSigmoid_apply]; field_simp [hpos.ne']; ring

/-- Logistic Hessian weight `α(x; a, y) = σ(-y ⟪a, x⟫) * (1 - σ(-y ⟪a, x⟫))`. -/
def logisticWeight {d : ℕ} (a : E d) (y : ℝ) (x : E d) : ℝ :=
  logisticSigmoid (-y * ⟪a, x⟫) * (1 - logisticSigmoid (-y * ⟪a, x⟫))

theorem logisticWeight_def {d : ℕ} (a : E d) (y : ℝ) :
    logisticWeight a y =
      fun x ↦ logisticSigmoid (-y * ⟪a, x⟫) * (1 - logisticSigmoid (-y * ⟪a, x⟫)) := by rfl

@[simp] theorem logisticWeight_apply {d : ℕ} (a : E d) (y : ℝ) (x : E d) :
    logisticWeight a y x =
      logisticSigmoid (-y * ⟪a, x⟫) * (1 - logisticSigmoid (-y * ⟪a, x⟫)) := by rfl

/-- Strict positivity and `1 / 4` upper bound on `logisticWeight`. -/
theorem logisticWeight_pos_and_le_quarter {d : ℕ} (a : E d) (y : ℝ) (x : E d) :
    0 < logisticWeight a y x ∧ logisticWeight a y x ≤ 1 / 4 := by
  rw [logisticWeight_apply]; set p : ℝ := logisticSigmoid (-y * ⟪a, x⟫)
  have hden : 1 < 1 + Real.exp (-(-y * ⟪a, x⟫)) := by linarith [Real.exp_pos (-(-y * ⟪a, x⟫))]
  have hp0 : 0 < p := inv_pos.mpr (by linarith)
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ hden
  exact ⟨mul_pos hp0 (by linarith), by nlinarith [sq_nonneg (p - 1 / 2)]⟩

/-- Unregularized binary logistic sample loss `ℓ(x; a, y) = log(1 + exp(-y ⟪a, x⟫))`. -/
def logisticSampleLoss {d : ℕ} (a : E d) (y : ℝ) (x : E d) : ℝ :=
  Real.log (1 + Real.exp (-y * ⟪a, x⟫))

theorem logisticSampleLoss_def {d : ℕ} (a : E d) (y : ℝ) :
    logisticSampleLoss a y = fun x ↦ Real.log (1 + Real.exp (-y * ⟪a, x⟫)) := by rfl

@[simp] theorem logisticSampleLoss_apply {d : ℕ} (a : E d) (y : ℝ) (x : E d) :
    logisticSampleLoss a y x = Real.log (1 + Real.exp (-y * ⟪a, x⟫)) := by rfl

/-- Self-adjoint rank-one operator `a a^⊤ : v ↦ ⟪a, v⟫ • a` on `EuclideanSpace ℝ (Fin d)`. -/
def rankOneSelfOp {d : ℕ} (a : E d) : E d →L[ℝ] E d := (innerSL ℝ a).smulRight a

theorem rankOneSelfOp_def {d : ℕ} (a : E d) :
    rankOneSelfOp a = (innerSL ℝ a).smulRight a := by rfl

@[simp] theorem rankOneSelfOp_apply {d : ℕ} (a v : E d) : rankOneSelfOp a v = ⟪a, v⟫ • a := by rfl

/-- Operator norm identity `‖a a^⊤‖ = ‖a‖ ^ 2`. -/
theorem norm_rankOneSelfOp {d : ℕ} (a : E d) : ‖rankOneSelfOp a‖ = ‖a‖ ^ 2 := by
  apply le_antisymm
  · refine (rankOneSelfOp a).opNorm_le_bound (sq_nonneg ‖a‖) fun v ↦ ?_
    rw [rankOneSelfOp_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪a, v⟫| * ‖a‖ ≤ (‖a‖ * ‖v‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a v) (norm_nonneg a)
      _ = ‖a‖ ^ 2 * ‖v‖ := by ring
  · by_cases ha : a = 0
    · simp [ha]
    · have happ := (rankOneSelfOp a).le_opNorm a
      rw [rankOneSelfOp_apply, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (sq_nonneg ‖a‖)] at happ
      exact le_of_mul_le_mul_right happ (norm_pos_iff.mpr ha)

private lemma hasGradientAt_inner_const {d : ℕ} (a x : E d) :
    HasGradientAt (fun z : E d ↦ ⟪a, z⟫) a x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ a).hasFDerivAt

private lemma hasGradientAt_coord {d : ℕ} (ℓ : Fin d) (x : E d) :
    HasGradientAt (fun z : E d ↦ z ℓ) (EuclideanSpace.single ℓ (1 : ℝ)) x := by
  have heq : (fun z : E d ↦ z ℓ) = fun z ↦ ⟪EuclideanSpace.single ℓ (1 : ℝ), z⟫ := by
    ext z; simp [EuclideanSpace.inner_single_left]
  rw [heq]; exact hasGradientAt_inner_const _ x

/-- Twice continuous differentiability of `logisticSampleLoss a y`. -/
theorem contDiff_logisticSampleLoss {d : ℕ} (a : E d) (y : ℝ) :
    ContDiff ℝ 2 (logisticSampleLoss a y) := by
  let L : E d →L[ℝ] ℝ := (-y) • innerSL ℝ a
  have hφ : ContDiff ℝ 2 (fun z : ℝ ↦ Real.log (1 + Real.exp z)) :=
    (contDiff_const.add Real.contDiff_exp).log fun z ↦ by positivity
  exact (show logisticSampleLoss a y = (fun z : ℝ ↦ Real.log (1 + Real.exp z)) ∘ L by
    ext x; simp [L]) ▸ hφ.comp L.contDiff

/-- Gradient formula `∇ ℓ(x; a, y) = (-y * σ(-y ⟪a, x⟫)) • a`. -/
theorem gradient_logisticSampleLoss {d : ℕ} (a : E d) (y : ℝ) (x : E d) :
    gradient (logisticSampleLoss a y) x = (-y * logisticSigmoid (-y * ⟪a, x⟫)) • a := by
  have hφ : ∀ z : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t)) (logisticSigmoid z) z := by
    intro z; have hpos : 0 < 1 + Real.exp z := by positivity
    have hpos_neg : 0 < 1 + Real.exp (-z) := by positivity
    refine (((hasDerivAt_id' z).exp.const_add 1).log hpos.ne').congr_deriv ?_
    rw [logisticSigmoid_apply]
    have hexp : Real.exp z * (1 + Real.exp (-z)) = 1 + Real.exp z := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    field_simp [hpos.ne', hpos_neg.ne']; linarith [hexp]
  have hlin := hasGradientAt_inner_const ((-y) • a) x
  have heq : logisticSampleLoss a y =
      (fun t : ℝ ↦ Real.log (1 + Real.exp t)) ∘ (fun z ↦ ⟪(-y) • a, z⟫) := by
    ext z; simp [logisticSampleLoss_apply, real_inner_smul_left]
  rw [heq]
  have hg := HasDerivAt.comp_hasGradientAt (g := fun z ↦ ⟪(-y) • a, z⟫) (x := x)
    (hφ ⟪(-y) • a, x⟫) hlin
  rw [hg.gradient, real_inner_smul_left, smul_smul, mul_comm]

/-- Hessian operator formula `∇^2 ℓ(x; a, y) = α(x; a, y) • (a a^⊤)` for `y ∈ {1, -1}`. -/
theorem hessianOperator_logisticSampleLoss {d : ℕ} (a : E d) {y : ℝ} (hy : y = 1 ∨ y = -1)
    (x : E d) :
    TauCeti.hessianOperator (logisticSampleLoss a y) x =
      logisticWeight a y x • rankOneSelfOp a := by
  rw [← TauCeti.fderiv_gradient, funext (gradient_logisticSampleLoss a y)]
  have hy2 : y ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  let L : E d →L[ℝ] ℝ := (-y) • innerSL ℝ a
  have hsig : HasFDerivAt (fun z ↦ logisticSigmoid (L z)) (logisticWeight a y x • L) x := by
    have hc := (hasDerivAt_logisticSigmoid (L x)).comp_hasFDerivAt x L.hasFDerivAt
    have hL : L x = -y * ⟪a, x⟫ := by simp [L]
    simpa only [Function.comp_def, logisticWeight_apply, hL] using hc
  have hsc : HasFDerivAt (fun z ↦ -y * logisticSigmoid (-y * ⟪a, z⟫))
      (logisticWeight a y x • innerSL ℝ a) x := by
    have hmul : HasFDerivAt (fun z ↦ -y * logisticSigmoid (L z))
        ((-y) • (logisticWeight a y x • L)) x := hsig.const_smul (-y)
    have hfun : (fun z ↦ -y * logisticSigmoid (L z)) =
        fun z ↦ -y * logisticSigmoid (-y * ⟪a, z⟫) := by ext z; simp [L]
    rw [hfun] at hmul; refine hmul.congr_fderiv ?_
    ext v; simp only [L, smul_apply, innerSL_apply_apply, smul_eq_mul]
    calc -y * (logisticWeight a y x * (-y * ⟪a, v⟫))
        = y ^ 2 * logisticWeight a y x * ⟪a, v⟫ := by ring
      _ = logisticWeight a y x * ⟪a, v⟫ := by rw [hy2, one_mul]
  exact (hsc.smul_const a).fderiv.trans (by ext v i; simp [rankOneSelfOp_apply, mul_assoc])

/-- Smooth nonconvex regularizer `r(x) = ∑ ℓ, x_ℓ ^ 2 / (1 + x_ℓ ^ 2)` on `ℝ^d`. -/
def nonconvexReg {d : ℕ} (x : E d) : ℝ := ∑ ℓ : Fin d, (x ℓ) ^ 2 / (1 + (x ℓ) ^ 2)

theorem nonconvexReg_def {d : ℕ} :
    @nonconvexReg d = fun x : E d ↦ ∑ ℓ : Fin d, (x ℓ) ^ 2 / (1 + (x ℓ) ^ 2) := by rfl

@[simp] theorem nonconvexReg_apply {d : ℕ} (x : E d) :
    nonconvexReg x = ∑ ℓ : Fin d, (x ℓ) ^ 2 / (1 + (x ℓ) ^ 2) := by rfl

/-- Nonnegativity `0 ≤ r(x)` of `nonconvexReg`. -/
theorem nonconvexReg_nonneg {d : ℕ} (x : E d) : 0 ≤ nonconvexReg x :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)

private lemma hasDerivAt_regScalar (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2)) (2 * t / (1 + t ^ 2) ^ 2) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  refine (hnum.div (by simpa using hnum.const_add 1) hpos.ne').congr_deriv ?_
  field_simp [hpos.ne']; ring

private lemma hasDerivAt_regScalarDeriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * u / (1 + u ^ 2) ^ 2)
      (2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
  have hbase : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hden : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
    simpa [pow_one] using hbase.fun_pow 2
  refine (hnum.div hden (pow_ne_zero 2 hpos.ne')).congr_deriv ?_
  field_simp [hpos.ne']; ring

/-- Twice continuous differentiability of `nonconvexReg`. -/
theorem contDiff_nonconvexReg {d : ℕ} : ContDiff ℝ 2 (@nonconvexReg d) := by
  rw [nonconvexReg_def]; refine ContDiff.sum fun ℓ _ ↦ ?_
  have hcoord : ContDiff ℝ 2 (fun x : E d ↦ x ℓ) := (EuclideanSpace.proj (𝕜 := ℝ) ℓ).contDiff
  exact (hcoord.pow 2).div (contDiff_const.add (hcoord.pow 2)) fun x ↦ by positivity

/-- Global nonconvexity of `nonconvexReg` whenever `0 < d`. -/
theorem not_convexOn_nonconvexReg {d : ℕ} (hd : 0 < d) :
    ¬ ConvexOn ℝ Set.univ (@nonconvexReg d) := by
  intro hconv
  let e₀ : E d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have heval : ∀ t : ℝ, nonconvexReg (t • e₀) = t ^ 2 / (1 + t ^ 2) := fun t ↦ by
    rw [nonconvexReg_apply, Finset.sum_eq_single ⟨0, hd⟩]
    · simp [e₀]
    · intro ℓ _ hne; simp [e₀, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hmid := @hconv.2 ((1 : ℝ) • e₀) (mem_univ _) ((3 : ℝ) • e₀) (mem_univ _)
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • ((1 : ℝ) • e₀) + (1 / 2 : ℝ) • ((3 : ℝ) • e₀) = (2 : ℝ) • e₀ := by
    rw [smul_smul, smul_smul, ← add_smul]; norm_num
  rw [hcomb, heval 2, heval 1, heval 3] at hmid; norm_num at hmid

/-- Coordinate-wise gradient formula `(∇ r(x))_ℓ = 2 x_ℓ / (1 + x_ℓ ^ 2) ^ 2`. -/
theorem gradient_nonconvexReg {d : ℕ} (x : E d) (ℓ : Fin d) :
    gradient (@nonconvexReg d) x ℓ = 2 * x ℓ / (1 + (x ℓ) ^ 2) ^ 2 := by
  have hcomp : ∀ k : Fin d, HasGradientAt (fun z : E d ↦ (z k) ^ 2 / (1 + (z k) ^ 2))
      ((2 * x k / (1 + (x k) ^ 2) ^ 2) • EuclideanSpace.single k (1 : ℝ)) x := fun k ↦
    HasDerivAt.comp_hasGradientAt (g := fun z : E d ↦ z k) (x := x)
      (hasDerivAt_regScalar (x k)) (hasGradientAt_coord k x)
  have hsum_eq : gradient (@nonconvexReg d) x =
      ∑ k : Fin d, (2 * x k / (1 + (x k) ^ 2) ^ 2) • EuclideanSpace.single k (1 : ℝ) := by
    rw [nonconvexReg_def,
      PaperLib.Optimization.gradient_sum Finset.univ _ fun k _ ↦ (hcomp k).differentiableAt]
    exact Finset.sum_congr rfl fun k _ ↦ (hcomp k).gradient
  rw [hsum_eq]; change EuclideanSpace.proj (𝕜 := ℝ) ℓ _ = _
  rw [map_sum, Finset.sum_eq_single ℓ]
  · simp
  · intro k _ hne; simp [hne.symm]
  · intro habs; exact absurd (Finset.mem_univ ℓ) habs

/-- Diagonal Hessian action `(∇^2 r(x) v)_ℓ = (2 (1 - 3 x_ℓ ^ 2) / (1 + x_ℓ ^ 2) ^ 3) * v_ℓ`. -/
theorem hessianOperator_nonconvexReg {d : ℕ} (x v : E d) (ℓ : Fin d) :
    (TauCeti.hessianOperator (@nonconvexReg d) x v) ℓ =
      (2 * (1 - 3 * (x ℓ) ^ 2) / (1 + (x ℓ) ^ 2) ^ 3) * v ℓ := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad : gradient (@nonconvexReg d) = fun z : E d ↦
      ∑ k : Fin d, (2 * z k / (1 + (z k) ^ 2) ^ 2) • EuclideanSpace.single k (1 : ℝ) := by
    ext z k; rw [gradient_nonconvexReg]; change _ = EuclideanSpace.proj (𝕜 := ℝ) k _
    rw [map_sum, Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro habs; exact absurd (Finset.mem_univ k) habs
  rw [hgrad]
  let π : Fin d → E d →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj (𝕜 := ℝ) k
  let Dk : Fin d → E d →L[ℝ] E d := fun k ↦
    ((2 * (1 - 3 * (x k) ^ 2) / (1 + (x k) ^ 2) ^ 3) • π k).smulRight
      (EuclideanSpace.single k (1 : ℝ))
  have hterm : ∀ k : Fin d, HasFDerivAt
      (fun z : E d ↦
        (2 * π k z / (1 + (π k z) ^ 2) ^ 2) • EuclideanSpace.single k (1 : ℝ)) (Dk k) x :=
    fun k ↦ by
      have h1 : HasFDerivAt ((fun u : ℝ ↦ 2 * u / (1 + u ^ 2) ^ 2) ∘ π k)
          ((2 * (1 - 3 * (x k) ^ 2) / (1 + (x k) ^ 2) ^ 3) • π k) x :=
        (hasDerivAt_regScalarDeriv (x k)).comp_hasFDerivAt x (π k).hasFDerivAt
      exact h1.smul_const (EuclideanSpace.single k (1 : ℝ))
  have hfun_sum : (fun z : E d ↦
      ∑ k : Fin d, (2 * z k / (1 + (z k) ^ 2) ^ 2) • EuclideanSpace.single k (1 : ℝ)) =
      fun z ↦ ∑ k : Fin d,
        (2 * π k z / (1 + (π k z) ^ 2) ^ 2) • EuclideanSpace.single k (1 : ℝ) := rfl
  rw [hfun_sum, (HasFDerivAt.fun_sum fun k _ ↦ hterm k).fderiv]
  change π ℓ ((∑ k : Fin d, Dk k) v) = _
  rw [sum_apply, map_sum, Finset.sum_eq_single ℓ]
  · simp [Dk, π]
  · intro k _ hne; simp [Dk, π, hne.symm]
  · intro habs; exact absurd (Finset.mem_univ ℓ) habs

/-- Exact scalar enclosure `[-1 / 2, 2]` for the diagonal entries of `∇^2 r(x)`. -/
theorem nonconvexReg_diag_bounds (t : ℝ) :
    -1 / 2 ≤ 2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3 ∧
      2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3 ≤ 2 := by
  have hden : 0 < (1 + t ^ 2) ^ 3 := by positivity
  refine ⟨(div_le_div_iff₀ (by norm_num) hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · linarith [show (-1) * (1 + t ^ 2) ^ 3 + (t ^ 2 - 1) ^ 2 * (t ^ 2 + 5) =
      2 * (1 - 3 * t ^ 2) * 2 by ring,
      mul_nonneg (sq_nonneg (t ^ 2 - 1)) (by positivity : 0 ≤ t ^ 2 + 5)]
  · linarith [show 2 * (1 + t ^ 2) ^ 3 - 2 * (1 - 3 * t ^ 2) =
      2 * t ^ 2 * (6 + 3 * t ^ 2 + t ^ 4) by ring,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg t))
        (by positivity : 0 ≤ 6 + 3 * t ^ 2 + t ^ 4)]

/-- Uniform operator-norm bound `‖∇^2 r(x)‖ ≤ 2` on `nonconvexReg`. -/
theorem norm_hessianOperator_nonconvexReg_le {d : ℕ} (x : E d) :
    ‖TauCeti.hessianOperator (@nonconvexReg d) x‖ ≤ 2 := by
  refine (TauCeti.hessianOperator (@nonconvexReg d) x).opNorm_le_bound (by norm_num) fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg v))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [hessianOperator_nonconvexReg, mul_pow]
  obtain ⟨_, hhi⟩ := nonconvexReg_diag_bounds (x ℓ)
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq' (by linarith [(nonconvexReg_diag_bounds (x ℓ)).1]) hhi).trans_eq (by norm_num))
    (sq_nonneg (v ℓ))

/-- Nonconvex-regularized binary logistic regression sample component
`f_{i,j}(x) = ℓ(x; a_{i,j}, y_{i,j}) + λ * r(x)`. -/
def logregNonconvexComp {d n m : ℕ} (a : Fin n → Fin m → E d) (y : Fin n → Fin m → ℝ)
    (lam : ℝ) (i : Fin n) (j : Fin m) (x : E d) : ℝ :=
  logisticSampleLoss (a i j) (y i j) x + lam * nonconvexReg x

theorem logregNonconvexComp_def {d n m : ℕ} (a : Fin n → Fin m → E d) (y : Fin n → Fin m → ℝ)
    (lam : ℝ) (i : Fin n) (j : Fin m) :
    logregNonconvexComp a y lam i j =
      fun x ↦ logisticSampleLoss (a i j) (y i j) x + lam * nonconvexReg x := by rfl

@[simp] theorem logregNonconvexComp_apply {d n m : ℕ} (a : Fin n → Fin m → E d)
    (y : Fin n → Fin m → ℝ) (lam : ℝ) (i : Fin n) (j : Fin m) (x : E d) :
    logregNonconvexComp a y lam i j x =
      logisticSampleLoss (a i j) (y i j) x + lam * nonconvexReg x := by rfl

/-- Twice continuous differentiability of `logregNonconvexComp a y lam i j`. -/
theorem contDiff_logregNonconvexComp {d n m : ℕ} (a : Fin n → Fin m → E d)
    (y : Fin n → Fin m → ℝ) (lam : ℝ) (i : Fin n) (j : Fin m) :
    ContDiff ℝ 2 (logregNonconvexComp a y lam i j) :=
  (contDiff_logisticSampleLoss (a i j) (y i j)).add (contDiff_const.mul contDiff_nonconvexReg)

/-- Component gradient formula for `logregNonconvexComp`. -/
theorem gradient_logregNonconvexComp {d n m : ℕ} (a : Fin n → Fin m → E d)
    (y : Fin n → Fin m → ℝ) (lam : ℝ) (i : Fin n) (j : Fin m) (x : E d) :
    gradient (logregNonconvexComp a y lam i j) x =
      (-y i j * logisticSigmoid (-y i j * ⟪a i j, x⟫)) • a i j +
        lam • gradient (@nonconvexReg d) x := by
  have hd1 := (contDiff_logisticSampleLoss (a i j) (y i j)).differentiable (by simp) x
  have hd2 := (@contDiff_nonconvexReg d).differentiable (by simp) x
  have hg : HasGradientAt (logregNonconvexComp a y lam i j)
      (gradient (logisticSampleLoss (a i j) (y i j)) x +
        lam • gradient (@nonconvexReg d) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, toDual_gradient, toDual_gradient]
    exact hd1.hasFDerivAt.add (hd2.hasFDerivAt.const_mul lam)
  rw [hg.gradient, gradient_logisticSampleLoss]

/-- Component Hessian formula `∇^2 f_{i,j}(x) = α_{i,j}(x) • (a_{i,j} a_{i,j}^⊤) + λ • ∇^2 r(x)`
for binary labels `y_{i,j} ∈ {1, -1}`. -/
theorem hessianOperator_logregNonconvexComp {d n m : ℕ} (a : Fin n → Fin m → E d)
    {y : Fin n → Fin m → ℝ} (lam : ℝ) {i : Fin n} {j : Fin m}
    (hy : y i j = 1 ∨ y i j = -1) (x : E d) :
    TauCeti.hessianOperator (logregNonconvexComp a y lam i j) x =
      logisticWeight (a i j) (y i j) x • rankOneSelfOp (a i j) +
        lam • TauCeti.hessianOperator (@nonconvexReg d) x := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad : gradient (logregNonconvexComp a y lam i j) = fun z ↦
      gradient (logisticSampleLoss (a i j) (y i j)) z + lam • gradient (@nonconvexReg d) z := by
    ext z; rw [gradient_logregNonconvexComp, gradient_logisticSampleLoss]
  have hg1 :=
    (contDiff_logisticSampleLoss (a i j) (y i j)).contDiffAt.hasFDerivAt_gradient (x := x)
  have hg2 := (@contDiff_nonconvexReg d).contDiffAt.hasFDerivAt_gradient (x := x)
  have hsum : HasFDerivAt
      (fun z ↦ gradient (logisticSampleLoss (a i j) (y i j)) z +
        lam • gradient (@nonconvexReg d) z)
      (TauCeti.hessianOperator (logisticSampleLoss (a i j) (y i j)) x +
        lam • TauCeti.hessianOperator (@nonconvexReg d) x) x := hg1.add (hg2.const_smul lam)
  rw [hgrad, hsum.fderiv, hessianOperator_logisticSampleLoss _ hy]

private lemma hessianOperator_groupObj_logreg {d n m : ℕ} (hm : 0 < m)
    (a : Fin n → Fin m → E d) {y : Fin n → Fin m → ℝ} (lam : ℝ) (i : Fin n)
    (hy : ∀ k : Fin m, y i k = 1 ∨ y i k = -1) (x : E d) :
    TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) i) x =
      ((m : ℝ)⁻¹ • ∑ k : Fin m, logisticWeight (a i k) (y i k) x • rankOneSelfOp (a i k)) +
        lam • TauCeti.hessianOperator (@nonconvexReg d) x := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [groupObj_def, PaperLib.Optimization.hessianOperator_avg_eq (logregNonconvexComp a y lam i)
    (fun k ↦ (contDiff_logregNonconvexComp a y lam i k).differentiable (by simp))
    (fun k ↦ (contDiff_logregNonconvexComp a y lam i k).contDiffAt
      |>.hasFDerivAt_gradient.differentiableAt)]
  simp_rw [hessianOperator_logregNonconvexComp a lam (hy _) x]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm0, one_smul]

private lemma hessianOperator_avgObj_logreg {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → Fin m → E d) {y : Fin n → Fin m → ℝ} (lam : ℝ)
    (hy : ∀ r s, y r s = 1 ∨ y r s = -1) (x : E d) :
    TauCeti.hessianOperator (avgObj (logregNonconvexComp a y lam)) x =
      (((n : ℝ) * (m : ℝ))⁻¹ • ∑ r : Fin n, ∑ s : Fin m,
        logisticWeight (a r s) (y r s) x • rankOneSelfOp (a r s)) +
        lam • TauCeti.hessianOperator (@nonconvexReg d) x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hgrp_c2 : ∀ r : Fin n,
      ContDiff ℝ 2 (groupObj (logregNonconvexComp a y lam) r) := fun r ↦ by
    rw [groupObj_def]
    exact contDiff_const.mul (ContDiff.sum fun s _ ↦ contDiff_logregNonconvexComp a y lam r s)
  rw [avgObj_def,
    PaperLib.Optimization.hessianOperator_avg_eq (groupObj (logregNonconvexComp a y lam))
    (fun r ↦ (hgrp_c2 r).differentiable (by simp))
    (fun r ↦ (hgrp_c2 r).contDiffAt.hasFDerivAt_gradient.differentiableAt)]
  simp_rw [hessianOperator_groupObj_logreg hm a lam _ (hy _) x]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
    ← Finset.smul_sum, smul_smul, ← mul_inv,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-- Exact cancellation of the nonconvex regularizer in within-group Hessian differences. -/
theorem hessianOperator_logregNonconvexComp_sub_groupObj {d n m : ℕ} (hm : 0 < m)
    (a : Fin n → Fin m → E d) {y : Fin n → Fin m → ℝ} (lam : ℝ)
    {i : Fin n} (j : Fin m) (hy : ∀ k : Fin m, y i k = 1 ∨ y i k = -1) (x : E d) :
    TauCeti.hessianOperator (logregNonconvexComp a y lam i j) x -
        TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) i) x =
      logisticWeight (a i j) (y i j) x • rankOneSelfOp (a i j) -
        (m : ℝ)⁻¹ • ∑ k : Fin m, logisticWeight (a i k) (y i k) x • rankOneSelfOp (a i k) := by
  rw [hessianOperator_logregNonconvexComp a lam (hy j) x,
    hessianOperator_groupObj_logreg hm a lam i hy x]; abel

/-- Exact cancellation of the nonconvex regularizer in across-group Hessian differences. -/
theorem hessianOperator_groupObj_logregNonconvexComp_sub_avgObj {d n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (a : Fin n → Fin m → E d) {y : Fin n → Fin m → ℝ} (lam : ℝ)
    (i : Fin n) (hy : ∀ r s, y r s = 1 ∨ y r s = -1) (x : E d) :
    TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) i) x -
        TauCeti.hessianOperator (avgObj (logregNonconvexComp a y lam)) x =
      ((m : ℝ)⁻¹ • ∑ j : Fin m, logisticWeight (a i j) (y i j) x • rankOneSelfOp (a i j)) -
        ((n : ℝ) * (m : ℝ))⁻¹ • ∑ r : Fin n, ∑ s : Fin m,
          logisticWeight (a r s) (y r s) x • rankOneSelfOp (a r s) := by
  rw [hessianOperator_groupObj_logreg hm a lam i (hy i) x,
    hessianOperator_avgObj_logreg hn hm a lam hy x]; abel

/-- Scaled design Gram operator
`(1 / (4 n m)) A^⊤ A = (4 * n * m)⁻¹ • ∑ i, ∑ j, a_{i,j} a_{i,j}^⊤`. -/
def designGramScaled {d n m : ℕ} (a : Fin n → Fin m → E d) : E d →L[ℝ] E d :=
  (4 * (n : ℝ) * (m : ℝ))⁻¹ • ∑ i : Fin n, ∑ j : Fin m, rankOneSelfOp (a i j)

theorem designGramScaled_def {d n m : ℕ} (a : Fin n → Fin m → E d) :
    designGramScaled a =
      (4 * (n : ℝ) * (m : ℝ))⁻¹ • ∑ i : Fin n, ∑ j : Fin m, rankOneSelfOp (a i j) := by rfl

@[simp] theorem designGramScaled_apply {d n m : ℕ} (a : Fin n → Fin m → E d) (v : E d) :
    designGramScaled a v =
      (4 * (n : ℝ) * (m : ℝ))⁻¹ • ∑ i : Fin n, ∑ j : Fin m, ⟪a i j, v⟫ • a i j := by
  simp [designGramScaled_def]

/-- Symmetry of `designGramScaled a`. -/
theorem isSymmetric_designGramScaled {d n m : ℕ} (a : Fin n → Fin m → E d) :
    (designGramScaled a : E d →ₗ[ℝ] E d).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, designGramScaled_apply, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_comm (a i j) u, mul_comm])

/-- For `0 < d`, `symmMaxEigenvalue` of `designGramScaled a` equals `‖designGramScaled a‖`. -/
theorem symmMaxEigenvalue_designGramScaled_eq_norm {d n m : ℕ} (hd : 0 < d)
    (a : Fin n → Fin m → E d) :
    symmMaxEigenvalue hd (designGramScaled a) (isSymmetric_designGramScaled a) =
      ‖designGramScaled a‖ := by
  refine symmMaxEigenvalue_eq_norm_of_psd hd (designGramScaled a) (isSymmetric_designGramScaled a)
    fun s ↦ ?_
  rw [designGramScaled_apply, real_inner_smul_left, sum_inner]
  simp_rw [sum_inner, real_inner_smul_left]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Theoretical global Hessian operator-norm bound
`‖∇^2 f(x)‖ ≤ ‖(1 / (4 n m)) A^⊤ A‖ + 2 * lam` for nonconvex-regularized logistic regression. -/
theorem norm_hessianOperator_avgObj_logregNonconvexComp_le {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → Fin m → E d) {y : Fin n → Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hy : ∀ i j, y i j = 1 ∨ y i j = -1) (x : E d) :
    ‖TauCeti.hessianOperator (avgObj (logregNonconvexComp a y lam)) x‖ ≤
      ‖designGramScaled a‖ + 2 * lam := by
  let P : E d →L[ℝ] E d := ((n : ℝ) * (m : ℝ))⁻¹ • ∑ i : Fin n, ∑ j : Fin m,
    logisticWeight (a i j) (y i j) x • rankOneSelfOp (a i j)
  have hP_le : ‖P‖ ≤ ‖designGramScaled a‖ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hP0 : P = 0 := by ext s i; exact Fin.elim0 i
      rw [hP0, norm_zero]; exact norm_nonneg _
    · have hPsym : (P : E d →ₗ[ℝ] E d).IsSymmetric := by
        intro u v
        simp only [P, ContinuousLinearMap.coe_coe, smul_apply, sum_apply, rankOneSelfOp_apply,
          real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
        exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_comm (a i j) u]; ring)
      have hPpsd : ∀ s : E d, 0 ≤ ⟪P s, s⟫ := fun s ↦ by
        simp only [P, smul_apply, sum_apply, rankOneSelfOp_apply, real_inner_smul_left, sum_inner]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (logisticWeight_pos_and_le_quarter (a i j) (y i j) x).1.le
            (mul_self_nonneg _))
      rw [← symmMaxEigenvalue_eq_norm_of_psd hd P hPsym hPpsd, symmMaxEigenvalue_le_iff]
      intro s
      have hPQ : ⟪P s, s⟫ ≤ ⟪designGramScaled a s, s⟫ := by
        simp only [P, designGramScaled_apply, smul_apply, sum_apply, rankOneSelfOp_apply,
          real_inner_smul_left, sum_inner]
        rw [show (4 * (n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ⟪a i j, s⟫ * ⟪a i j, s⟫ =
            ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (1 / 4 : ℝ) * (⟪a i j, s⟫ * ⟪a i j, s⟫) by simp_rw [← Finset.mul_sum]; ring]
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (logisticWeight_pos_and_le_quarter (a i j) (y i j) x).2 (mul_self_nonneg _)
      exact hPQ.trans ((real_inner_le_norm _ _).trans (by
        simpa [mul_assoc, sq] using
          mul_le_mul_of_nonneg_right ((designGramScaled a).le_opNorm s) (norm_nonneg s)))
  rw [hessianOperator_avgObj_logreg hn hm a lam hy x]
  change ‖P + lam • TauCeti.hessianOperator (@nonconvexReg d) x‖ ≤ _
  have hnorm_lam : ‖lam • TauCeti.hessianOperator (@nonconvexReg d) x‖ =
      lam * ‖TauCeti.hessianOperator (@nonconvexReg d) x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hlam]
  linarith [norm_add_le P (lam • TauCeti.hessianOperator (@nonconvexReg d) x), hP_le, hnorm_lam,
    mul_le_mul_of_nonneg_left (norm_hessianOperator_nonconvexReg_le (x := x)) hlam]

/-- Theoretical `L`-smoothness of `avgObj (logregNonconvexComp a y lam)` with
`L = ‖designGramScaled a‖ + 2 * lam`. -/
theorem isAvgSmooth_logregNonconvexComp {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → Fin m → E d) {y : Fin n → Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hy : ∀ i j, y i j = 1 ∨ y i j = -1) :
    IsAvgSmooth (logregNonconvexComp a y lam) (‖designGramScaled a‖ + 2 * lam) := by
  rw [isAvgSmooth_iff_lipschitz]
  have havg_c2 : ContDiff ℝ 2 (avgObj (logregNonconvexComp a y lam)) := by
    rw [avgObj_def]; refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
    rw [groupObj_def]
    exact contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_logregNonconvexComp a y lam i j)
  refine ⟨by positivity, havg_c2.differentiable (by simp), fun x z ↦ ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ havg_c2.contDiffAt.hasFDerivAt_gradient.differentiableAt)
    (fun w _ ↦ ?_) (mem_univ z) (mem_univ x)
  rw [TauCeti.fderiv_gradient]
  exact norm_hessianOperator_avgObj_logregNonconvexComp_le hn hm a hlam hy w

/-- Global lower boundedness by `0` of `logregNonconvexComp a y lam` when `0 ≤ lam`. -/
theorem isLowerBounded_logregNonconvexComp {d n m : ℕ} (a : Fin n → Fin m → E d)
    (y : Fin n → Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLowerBounded (logregNonconvexComp a y lam) 0 := by
  rw [isLowerBounded_iff]; intro x; rw [avgObj_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [groupObj_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ add_nonneg ?_
    (mul_nonneg hlam (nonconvexReg_nonneg x)))
  exact Real.log_nonneg (by linarith [Real.exp_pos (-y i j * ⟪a i j, x⟫)])

private lemma sum_norm_sub_avg_sq_le {d k : ℕ} (v : Fin k → E d) (b : Fin k → ℝ)
    (hb : ∀ idx, ‖v idx‖ ≤ b idx) :
    ∑ idx : Fin k, ‖v idx - (k : ℝ)⁻¹ • ∑ r : Fin k, v r‖ ^ 2 ≤ ∑ idx : Fin k, (b idx) ^ 2 := by
  have hvar := PaperLib.Optimization.sum_norm_sub_avg_sq v
  have hnn : 0 ≤ (k : ℝ) * ‖(k : ℝ)⁻¹ • ∑ r : Fin k, v r‖ ^ 2 := by positivity
  have hv : ∑ idx : Fin k, ‖v idx‖ ^ 2 ≤ ∑ idx : Fin k, (b idx) ^ 2 :=
    Finset.sum_le_sum fun idx _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hb idx) 2
  linarith

private lemma norm_logisticRankOne_apply_le {d : ℕ} (a s x : E d) (y : ℝ) :
    ‖logisticWeight a y x • rankOneSelfOp a s‖ ≤ (1 / 4) * ‖a‖ ^ 2 * ‖s‖ := by
  obtain ⟨hpos, hq⟩ := logisticWeight_pos_and_le_quarter a y x
  have hop := (rankOneSelfOp a).le_opNorm s; rw [norm_rankOneSelfOp] at hop
  rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_assoc]
  exact mul_le_mul hq hop (norm_nonneg _) (by norm_num)

/-- Data-only across-group similarity bound for `logregNonconvexComp`, independent of `lam`. -/
theorem isAcrossGroupSimilar_logregNonconvexComp {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → Fin m → E d) {y : Fin n → Fin m → ℝ} (lam : ℝ)
    (hy : ∀ i j, y i j = 1 ∨ y i j = -1) :
    IsAcrossGroupSimilar (logregNonconvexComp a y lam)
      ((1 / 4) * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖a i j‖ ^ 2) ^ 2)) := by
  have hgrp_c2 : ∀ i : Fin n, ContDiff ℝ 2 (groupObj (logregNonconvexComp a y lam) i) :=
    fun i ↦ by
      rw [groupObj_def]
      exact contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_logregNonconvexComp a y lam i j)
  rw [isAcrossGroupSimilar_iff_opNorm hgrp_c2]; intro x
  set S : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖a i j‖ ^ 2) ^ 2
  have hS : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s ↦
    le_of_sq_le_sq ?_ (by positivity)
  have hnorm : ‖acrossGroupHessianOp (logregNonconvexComp a y lam) x s‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) i) x -
          TauCeti.hessianOperator (avgObj (logregNonconvexComp a y lam)) x) s‖ ^ 2 :=
    norm_stackPiLpOp_apply_sq (Nat.cast_nonneg n) _ s
  rw [hnorm]
  let w : Fin n → E d := fun i ↦
    (m : ℝ)⁻¹ • ∑ j : Fin m, logisticWeight (a i j) (y i j) x • (rankOneSelfOp (a i j) s)
  have hdiff : ∀ i : Fin n,
      (TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) i) x -
        TauCeti.hessianOperator (avgObj (logregNonconvexComp a y lam)) x) s =
      w i - (n : ℝ)⁻¹ • ∑ r : Fin n, w r := fun i ↦ by
    have hsub := congr_arg (fun T : _ →L[ℝ] _ ↦ T s)
      (hessianOperator_groupObj_logregNonconvexComp_sub_avgObj hn hm a lam i hy x)
    simp only [sub_apply, smul_apply, sum_apply] at hsub; rw [sub_apply, hsub]
    simp only [w, ← Finset.smul_sum, smul_smul, mul_inv_rev, mul_comm (n : ℝ)⁻¹]
  simp_rw [hdiff]
  have hw_le : ∀ i : Fin n, ‖w i‖ ≤ (1 / 4) * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖a i j‖ ^ 2) * ‖s‖ :=
    fun i ↦ by
      simp only [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ norm_logisticRankOne_apply_le _ _ _ _))
        (by positivity)).trans_eq ?_
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖w i - (n : ℝ)⁻¹ • ∑ r : Fin n, w r‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((1 / 4) * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖a i j‖ ^ 2) * ‖s‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sub_avg_sq_le w _ hw_le) (by positivity)
    _ = ((1 / 4) * Real.sqrt S * ‖s‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hS]; simp only [S]
        simp_rw [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Data-only within-group similarity bound for `logregNonconvexComp`, independent of `lam`. -/
theorem isWithinGroupSimilar_logregNonconvexComp {d n m : ℕ} (hm : 0 < m)
    (a : Fin n → Fin m → E d) {y : Fin n → Fin m → ℝ} (lam : ℝ)
    (hy : ∀ i j, y i j = 1 ∨ y i j = -1) :
    IsWithinGroupSimilar (logregNonconvexComp a y lam)
      ((1 / 4) * Real.sqrt (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ‖a i j‖ ^ 4)) := by
  rw [isWithinGroupSimilar_iff_opNorm (fun i j ↦ contDiff_logregNonconvexComp a y lam i j)]
  intro x
  set S : ℝ := ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ‖a i j‖ ^ 4
  have hS : 0 ≤ S := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s ↦
    le_of_sq_le_sq ?_ (by positivity)
  have hnorm : ‖withinGroupHessianOp (logregNonconvexComp a y lam) x s‖ ^ 2 =
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ p : Fin n × Fin m,
        ‖(TauCeti.hessianOperator (logregNonconvexComp a y lam p.1 p.2) x -
          TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) p.1) x) s‖ ^ 2 :=
    norm_stackPiLpOp_apply_sq (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) _ s
  rw [hnorm, Fintype.sum_prod_type]
  have hgrp_le : ∀ i : Fin n, ∑ j : Fin m,
      ‖(TauCeti.hessianOperator (logregNonconvexComp a y lam i j) x -
        TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) i) x) s‖ ^ 2 ≤
      ∑ j : Fin m, ((1 / 4) * ‖a i j‖ ^ 2 * ‖s‖) ^ 2 := fun i ↦ by
    let v : Fin m → E d :=
      fun j ↦ logisticWeight (a i j) (y i j) x • (rankOneSelfOp (a i j) s)
    have hdiff : ∀ j : Fin m, (TauCeti.hessianOperator (logregNonconvexComp a y lam i j) x -
        TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) i) x) s =
        v j - (m : ℝ)⁻¹ • ∑ k : Fin m, v k := fun j ↦ by
      simpa [v] using congr_arg (fun T : _ →L[ℝ] _ ↦ T s)
        (hessianOperator_logregNonconvexComp_sub_groupObj hm a lam j (hy i) x)
    simp_rw [hdiff]
    exact sum_norm_sub_avg_sq_le v _ fun j ↦ norm_logisticRankOne_apply_le _ _ _ _
  calc ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ‖(TauCeti.hessianOperator (logregNonconvexComp a y lam i j) x -
            TauCeti.hessianOperator (groupObj (logregNonconvexComp a y lam) i) x) s‖ ^ 2
      ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ((1 / 4) * ‖a i j‖ ^ 2 * ‖s‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hgrp_le i) (by positivity)
    _ = ((1 / 4) * Real.sqrt S * ‖s‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hS]; simp only [S]
        simp_rw [show ∀ i j, ((1 / 4 : ℝ) * ‖a i j‖ ^ 2 * ‖s‖) ^ 2 =
          (1 / 4 : ℝ) ^ 2 * ‖a i j‖ ^ 4 * ‖s‖ ^ 2 from fun _ _ ↦ by ring,
          ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-! ### Concrete multi-dimensional (`d = 2`) nonconvex joint witnesses -/

/-- Concrete `d = 2` nonconvex logistic-regression component family (`lam = 200`, `y = 1`, and
distinct feature vectors along coordinate `1`). -/
def logregWitnessComp (n m : ℕ) : Fin n → Fin m → EuclideanSpace ℝ (Fin 2) → ℝ :=
  logregNonconvexComp
    (fun i j ↦ (((i : ℝ) + 1) + ((j : ℝ) + 1)) • EuclideanSpace.single 1 (1 : ℝ))
    (fun _ _ ↦ 1) 200

theorem logregWitnessComp_def (n m : ℕ) :
    logregWitnessComp n m = logregNonconvexComp
      (fun i j ↦ (((i : ℝ) + 1) + ((j : ℝ) + 1)) • EuclideanSpace.single 1 (1 : ℝ))
      (fun _ _ ↦ 1) 200 := by rfl

private theorem logregWitnessComp_joint {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ¬ ConvexOn ℝ Set.univ (avgObj (logregWitnessComp n m)) ∧
      IsLowerBounded (logregWitnessComp n m) 0 ∧
      (∀ i j, Differentiable ℝ (logregWitnessComp n m i j)) ∧
      groupObj (logregWitnessComp n m) ⟨0, by omega⟩ ≠
        groupObj (logregWitnessComp n m) ⟨1, by omega⟩ ∧
      logregWitnessComp n m ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
        logregWitnessComp n m ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      ∃ L δ₁ δ₂ : ℝ, 0 < L ∧ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧
        IsAvgSmooth (logregWitnessComp n m) L ∧
        IsAcrossGroupSimilar (logregWitnessComp n m) δ₁ ∧
        IsWithinGroupSimilar (logregWitnessComp n m) δ₂ := by
  have hn_pos : 0 < n := by omega
  have hm_pos : 0 < m := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let a : Fin n → Fin m → EuclideanSpace ℝ (Fin 2) :=
    fun i j ↦ (((i : ℝ) + 1) + ((j : ℝ) + 1)) • EuclideanSpace.single 1 (1 : ℝ)
  let y : Fin n → Fin m → ℝ := fun _ _ ↦ 1
  have hy : ∀ i j, y i j = 1 ∨ y i j = -1 := fun _ _ ↦ Or.inl rfl
  refine ⟨?_, isLowerBounded_logregNonconvexComp a y (by norm_num),
    fun i j ↦ (contDiff_logregNonconvexComp a y 200 i j).differentiable (by simp), ?_, ?_, ?_⟩
  · intro hconv
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have havg_e0 : ∀ t : ℝ, avgObj (logregWitnessComp n m) (t • e₀) =
        Real.log 2 + 200 * (t ^ 2 / (1 + t ^ 2)) := fun t ↦ by
      rw [avgObj_eq_double_sum]
      have horth : ∀ i j, ⟪a i j, t • e₀⟫ = 0 := fun i j ↦ by
        simp [a, e₀, real_inner_smul_left, real_inner_smul_right,
          EuclideanSpace.inner_single_left]
      have hreg : nonconvexReg (t • e₀) = t ^ 2 / (1 + t ^ 2) := by
        rw [nonconvexReg_apply, Fin.sum_univ_two]; simp [e₀]
      have hcomp_t : ∀ i j, logregWitnessComp n m i j (t • e₀) =
          Real.log 2 + 200 * (t ^ 2 / (1 + t ^ 2)) := fun i j ↦ by
        rw [logregWitnessComp_def, logregNonconvexComp_apply, logisticSampleLoss_apply,
          horth i j, hreg]; norm_num
      simp_rw [hcomp_t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn0, hm0]
    have hmid := @hconv.2 ((1 : ℝ) • e₀) (mem_univ _) ((3 : ℝ) • e₀) (mem_univ _)
      (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • ((1 : ℝ) • e₀) + (1 / 2 : ℝ) • ((3 : ℝ) • e₀) = (2 : ℝ) • e₀ := by
      rw [smul_smul, smul_smul, ← add_smul]; norm_num
    rw [hcomb, havg_e0 2, havg_e0 1, havg_e0 3] at hmid
    simp only [smul_eq_mul] at hmid; linarith
  · intro heq
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hval := congr_fun heq e₁; rw [groupObj_apply, groupObj_apply] at hval
    have hlt : ∑ j : Fin m, logregWitnessComp n m ⟨1, by omega⟩ j e₁ <
        ∑ j : Fin m, logregWitnessComp n m ⟨0, by omega⟩ j e₁ := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun j _ ↦ ?_
      simp only [logregWitnessComp_def, logregNonconvexComp_apply, logisticSampleLoss_apply,
        add_lt_add_iff_right]
      refine Real.log_lt_log (by positivity) (add_lt_add_right (Real.exp_lt_exp.mpr ?_) 1)
      simp [e₁, real_inner_smul_left]; linarith
    linarith [mul_lt_mul_of_pos_left hlt (inv_pos.mpr (Nat.cast_pos.mpr hm_pos))]
  · intro heq
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hval := congr_fun heq e₁
    simp only [logregWitnessComp_def, logregNonconvexComp_apply, logisticSampleLoss_apply] at hval
    have hlt : Real.log (1 + Real.exp (-1 * ⟪a ⟨0, hn_pos⟩ ⟨1, by omega⟩, e₁⟫)) <
        Real.log (1 + Real.exp (-1 * ⟪a ⟨0, hn_pos⟩ ⟨0, hm_pos⟩, e₁⟫)) := by
      refine Real.log_lt_log (by positivity) (add_lt_add_right (Real.exp_lt_exp.mpr ?_) 1)
      simp [a, e₁, real_inner_smul_left]
    linarith
  · have h1 := isAcrossGroupSimilar_logregNonconvexComp hn_pos hm_pos a 200 hy
    have h2 := isWithinGroupSimilar_logregNonconvexComp hm_pos a 200 hy
    exact ⟨‖designGramScaled a‖ + 2 * 200, _, _, by linarith [norm_nonneg (designGramScaled a)],
      (isAcrossGroupSimilar_iff.mp h1).1, (isWithinGroupSimilar_iff.mp h2).1,
      isAvgSmooth_logregNonconvexComp hn_pos hm_pos a (by norm_num) hy, h1, h2⟩

/-- Multi-dimensional (`d = 2`) nonconvex logistic-regression witness for `m ≥ n` (`(2, 3)`). -/
theorem logregWitness_mge_n :
    ¬ ConvexOn ℝ Set.univ (avgObj (logregWitnessComp 2 3)) ∧
      IsLowerBounded (logregWitnessComp 2 3) 0 ∧
      (∀ i j, Differentiable ℝ (logregWitnessComp 2 3 i j)) ∧
      groupObj (logregWitnessComp 2 3) 0 ≠ groupObj (logregWitnessComp 2 3) 1 ∧
      logregWitnessComp 2 3 0 0 ≠ logregWitnessComp 2 3 0 1 ∧
      ∃ L δ₁ δ₂ : ℝ, 0 < L ∧ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ IsAvgSmooth (logregWitnessComp 2 3) L ∧
        IsAcrossGroupSimilar (logregWitnessComp 2 3) δ₁ ∧
        IsWithinGroupSimilar (logregWitnessComp 2 3) δ₂ :=
  logregWitnessComp_joint (by decide) (by decide)

/-- Multi-dimensional (`d = 2`) nonconvex logistic-regression witness for `n > m` (`(3, 2)`). -/
theorem logregWitness_ngt_m :
    ¬ ConvexOn ℝ Set.univ (avgObj (logregWitnessComp 3 2)) ∧
      IsLowerBounded (logregWitnessComp 3 2) 0 ∧
      (∀ i j, Differentiable ℝ (logregWitnessComp 3 2 i j)) ∧
      groupObj (logregWitnessComp 3 2) 0 ≠ groupObj (logregWitnessComp 3 2) 1 ∧
      logregWitnessComp 3 2 0 0 ≠ logregWitnessComp 3 2 0 1 ∧
      ∃ L δ₁ δ₂ : ℝ, 0 < L ∧ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ IsAvgSmooth (logregWitnessComp 3 2) L ∧
        IsAcrossGroupSimilar (logregWitnessComp 3 2) δ₁ ∧
        IsWithinGroupSimilar (logregWitnessComp 3 2) δ₂ :=
  logregWitnessComp_joint (by decide) (by decide)

/-- Zero-sum alternating-sign coefficient vector `(1, -1, 0, …, 0)` on `Fin k`. -/
def altSignCoeff {k : ℕ} (idx : Fin k) : ℝ :=
  if (idx : ℕ) = 0 then 1 else if (idx : ℕ) = 1 then -1 else 0

theorem altSignCoeff_def {k : ℕ} (idx : Fin k) :
    altSignCoeff idx = if (idx : ℕ) = 0 then 1 else if (idx : ℕ) = 1 then -1 else 0 := by rfl

@[simp] theorem altSignCoeff_apply {k : ℕ} (idx : Fin k) :
    altSignCoeff idx = if (idx : ℕ) = 0 then 1 else if (idx : ℕ) = 1 then -1 else 0 := by rfl

private lemma abs_sin_sub_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ Real.differentiableAt_sin)
    (fun t _ ↦ by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
    (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_cos_sub_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ Real.differentiableAt_cos)
    (fun t _ ↦ by rw [Real.deriv_cos', Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one t)
    (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- Concrete `d = 2` nonconvex Polyak–Łojasiewicz nested finite-sum component family whose uniform
average equals `TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2` when `n, m ∈ {2, 3}`. -/
def plWitnessComp (n m : ℕ) (i : Fin n) (j : Fin m) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2 +
    altSignCoeff i * x 1 + altSignCoeff j * Real.sin (x 1)

theorem plWitnessComp_def (n m : ℕ) (i : Fin n) (j : Fin m) (x : EuclideanSpace ℝ (Fin 2)) :
    plWitnessComp n m i j x = TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2 +
      altSignCoeff i * x 1 + altSignCoeff j * Real.sin (x 1) := by rfl

private lemma hasGradientAt_plWitnessComp {n m : ℕ} (i : Fin n) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (plWitnessComp n m i j)
      ((2 * x 0 + 3 * Real.sin (2 * x 0)) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * x 1 + altSignCoeff i + altSignCoeff j * Real.cos (x 1)) •
          EuclideanSpace.single 1 (1 : ℝ)) x := by
  have h0 := HasDerivAt.comp_hasGradientAt (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (x := x)
    (TauCeti.hasDerivAt_plNonconvexWitness (x 0)) (hasGradientAt_coord 0 x)
  have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + altSignCoeff i * u + altSignCoeff j * Real.sin u)
      (2 * x 1 + altSignCoeff i + altSignCoeff j * Real.cos (x 1)) (x 1) := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x 1) (x 1) := by simpa using hasDerivAt_pow 2 _
    exact (((hsq.add ((hasDerivAt_id' (x 1)).const_mul _)).add
      ((Real.hasDerivAt_sin (x 1)).const_mul _))).congr_deriv (by ring)
  have h1 := HasDerivAt.comp_hasGradientAt (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (x := x)
    hd1 (hasGradientAt_coord 1 x)
  have heq : plWitnessComp n m i j = fun z : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.plNonconvexWitness (z 0) +
        ((z 1) ^ 2 + altSignCoeff i * z 1 + altSignCoeff j * Real.sin (z 1)) := by
    ext z; rw [plWitnessComp_def]; ring
  rw [heq, hasGradientAt_iff_hasFDerivAt, map_add]
  exact h0.hasFDerivAt.add h1.hasFDerivAt

private theorem plWitnessComp_joint {n m : ℕ} (hn : n = 2 ∨ n = 3) (hm : m = 2 ∨ m = 3) :
    ¬ ConvexOn ℝ Set.univ (avgObj (plWitnessComp n m)) ∧
      IsLowerBounded (plWitnessComp n m) 0 ∧ IsAvgSmooth (plWitnessComp n m) 8 ∧
      IsAcrossGroupSimilar (plWitnessComp n m) 0 ∧ IsWithinGroupSimilar (plWitnessComp n m) 1 ∧
      IsAvgPL (plWitnessComp n m) (1 / 32) ∧ (∀ i j, Differentiable ℝ (plWitnessComp n m i j)) ∧
      groupObj (plWitnessComp n m) ⟨0, by omega⟩ ≠ groupObj (plWitnessComp n m) ⟨1, by omega⟩ ∧
      plWitnessComp n m ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
        plWitnessComp n m ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have hn0 : (n : ℝ) ≠ 0 := by rcases hn with rfl | rfl <;> norm_num
  have hm0 : (m : ℝ) ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
  have hsum_n : ∑ i : Fin n, altSignCoeff i = 0 := by
    rcases hn with rfl | rfl <;> simp [Fin.sum_univ_two, Fin.sum_univ_three]
  have hsum_m : ∑ j : Fin m, altSignCoeff j = 0 := by
    rcases hm with rfl | rfl <;> simp [Fin.sum_univ_two, Fin.sum_univ_three]
  have hdiff : ∀ i j, Differentiable ℝ (plWitnessComp n m i j) :=
    fun i j x ↦ (hasGradientAt_plWitnessComp i j x).differentiableAt
  have hgrp_eq : ∀ i x, groupObj (plWitnessComp n m) i x =
      TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2 + altSignCoeff i * x 1 := fun i x ↦ by
    rw [groupObj_apply]; simp_rw [plWitnessComp_def]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, hsum_m, zero_mul, add_zero, ← mul_assoc,
      inv_mul_cancel₀ hm0, one_mul]
  have havg_eq : ∀ x, avgObj (plWitnessComp n m) x =
      TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2 := fun x ↦ by
    rw [avgObj_apply]; simp_rw [hgrp_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, hsum_n, zero_mul, add_zero, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul]
  have hgrad_grp : ∀ i x, gradient (groupObj (plWitnessComp n m) i) x =
      (2 * x 0 + 3 * Real.sin (2 * x 0)) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * x 1 + altSignCoeff i) • EuclideanSpace.single 1 (1 : ℝ) := fun i x ↦ by
    rw [gradient_groupObj hdiff i x]; simp_rw [(hasGradientAt_plWitnessComp i _ x).gradient]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hm0, one_smul]
    congr 1; rw [← Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hsum_m, zero_mul, add_zero,
      smul_smul, inv_mul_cancel_left₀ hm0]
  have hgrad_avg : ∀ x, gradient (avgObj (plWitnessComp n m)) x =
      (2 * x 0 + 3 * Real.sin (2 * x 0)) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * x 1) • EuclideanSpace.single 1 (1 : ℝ) := fun x ↦ by
    rw [gradient_avgObj hdiff x]; simp_rw [hgrad_grp _ x]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    congr 1; rw [← Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_n, add_zero, smul_smul, inv_mul_cancel_left₀ hn0]
  have hlow : ∀ x, 0 ≤ avgObj (plWitnessComp n m) x := fun x ↦ by
    rw [havg_eq]; exact add_nonneg (TauCeti.plNonconvexWitness_nonneg _) (sq_nonneg _)
  refine ⟨?_, isLowerBounded_iff.mpr hlow, ?_, ?_, ?_, ?_, hdiff, ?_, ?_⟩
  · intro hconv; refine TauCeti.not_convexOn_plNonconvexWitness ?_
    let L₀ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single 0 (1 : ℝ))
    have hcomp := hconv.comp_linearMap L₀
    have heq : avgObj (plWitnessComp n m) ∘ L₀ = TauCeti.plNonconvexWitness := by
      ext t
      simp only [Function.comp_apply, L₀, LinearMap.toSpanSingleton_apply]
      rw [havg_eq]; simp
    rwa [Set.preimage_univ, heq] at hcomp
  · rw [isAvgSmooth_iff_lipschitz]
    refine ⟨by norm_num, differentiable_avgObj hdiff, fun x y ↦ le_of_sq_le_sq ?_ (by positivity)⟩
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hc0 : (gradient (avgObj (plWitnessComp n m)) x -
        gradient (avgObj (plWitnessComp n m)) y) 0 =
        (2 * x 0 + 3 * Real.sin (2 * x 0)) - (2 * y 0 + 3 * Real.sin (2 * y 0)) := by
      simp [hgrad_avg]
    have hc1 : (gradient (avgObj (plWitnessComp n m)) x -
        gradient (avgObj (plWitnessComp n m)) y) 1 = 2 * x 1 - 2 * y 1 := by simp [hgrad_avg]
    rw [hc0, hc1]
    have hsin_lip := abs_sin_sub_le (2 * x 0) (2 * y 0)
    have h2a : |2 * x 0 - 2 * y 0| = 2 * |x 0 - y 0| := by
      rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul, abs_of_pos (by norm_num)]
    rw [h2a] at hsin_lip
    have habs0 : |(2 * x 0 + 3 * Real.sin (2 * x 0)) - (2 * y 0 + 3 * Real.sin (2 * y 0))| ≤
        8 * |x 0 - y 0| := by
      have htri := abs_add_le (2 * x 0 - 2 * y 0) (3 * (Real.sin (2 * x 0) - Real.sin (2 * y 0)))
      rw [h2a, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
      rw [show (2 * x 0 + 3 * Real.sin (2 * x 0)) - (2 * y 0 + 3 * Real.sin (2 * y 0)) =
        (2 * x 0 - 2 * y 0) + 3 * (Real.sin (2 * x 0) - Real.sin (2 * y 0)) by ring]
      linarith
    have hsq0 : ((2 * x 0 + 3 * Real.sin (2 * x 0)) -
        (2 * y 0 + 3 * Real.sin (2 * y 0))) ^ 2 ≤ 64 * (x 0 - y 0) ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) habs0 2
      rw [sq_abs, mul_pow, sq_abs] at hpow; linarith
    have hsq1 : (2 * x 1 - 2 * y 1) ^ 2 ≤ 64 * (x 1 - y 1) ^ 2 := by
      nlinarith [sq_nonneg (x 1 - y 1)]
    have hx0 : (x - y) 0 = x 0 - y 0 := rfl
    have hx1 : (x - y) 1 = x 1 - y 1 := rfl
    rw [hx0, hx1]; norm_num; linarith
  · rw [isAcrossGroupSimilar_iff]; refine ⟨le_rfl, fun x y ↦ ?_⟩
    have hzero : ∀ i : Fin n, gradient (groupObj (plWitnessComp n m) i) x -
        gradient (avgObj (plWitnessComp n m)) x - gradient (groupObj (plWitnessComp n m) i) y +
        gradient (avgObj (plWitnessComp n m)) y = 0 := fun i ↦ by
      ext k; fin_cases k <;> simp [hgrad_grp, hgrad_avg]
    simp [hzero]
  · rw [isWithinGroupSimilar_iff]; refine ⟨by norm_num, fun x y ↦ ?_⟩
    have hterm : ∀ i : Fin n, ∀ j : Fin m,
        ‖gradient (plWitnessComp n m i j) x - gradient (groupObj (plWitnessComp n m) i) x -
          gradient (plWitnessComp n m i j) y +
          gradient (groupObj (plWitnessComp n m) i) y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := fun i j ↦ by
      have hsub : gradient (plWitnessComp n m i j) x -
          gradient (groupObj (plWitnessComp n m) i) x -
          gradient (plWitnessComp n m i j) y + gradient (groupObj (plWitnessComp n m) i) y =
          (altSignCoeff j * (Real.cos (x 1) - Real.cos (y 1))) •
            EuclideanSpace.single 1 (1 : ℝ) := by
        rw [(hasGradientAt_plWitnessComp i j x).gradient,
          (hasGradientAt_plWitnessComp i j y).gradient, hgrad_grp i x, hgrad_grp i y]
        simp only [add_smul, sub_smul, mul_sub]; abel
      rw [hsub, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.zero_ne_one,
        ↓reduceIte, mul_zero, mul_one, zero_pow two_ne_zero, zero_add]
      have habs_j : |altSignCoeff j| ≤ 1 := by rw [altSignCoeff_apply]; split_ifs <;> norm_num
      have h1 : |altSignCoeff j * (Real.cos (x 1) - Real.cos (y 1))| ≤ |x 1 - y 1| := by
        rw [abs_mul]; exact (mul_le_mul habs_j (abs_cos_sub_le _ _) (abs_nonneg _)
          (by norm_num)).trans_eq (one_mul _)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, sq_abs] at h2
      have hx1 : (x - y) 1 = x 1 - y 1 := rfl
      rw [hx1]; linarith [sq_nonneg ((x - y) 0)]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      hterm i j) (by positivity)).trans_eq ?_
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0, hm0]
  · rw [isAvgPL_iff]
    have hbdd : BddBelow (Set.range (avgObj (plWitnessComp n m))) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact hlow x⟩
    have hinf : (⨅ y, avgObj (plWitnessComp n m) y) = 0 :=
      le_antisymm
        ((ciInf_le hbdd 0).trans_eq (by rw [havg_eq]; simp [TauCeti.plNonconvexWitness_zero]))
        (le_ciInf hlow)
    refine ⟨hbdd, by norm_num, fun x ↦ ?_⟩
    rw [hinf, sub_zero, havg_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hc0 : gradient (avgObj (plWitnessComp n m)) x 0 =
        2 * x 0 + 3 * Real.sin (2 * x 0) := by simp [hgrad_avg]
    have hc1 : gradient (avgObj (plWitnessComp n m)) x 1 = 2 * x 1 := by simp [hgrad_avg]
    have hpl0 := TauCeti.isPolyakLojasiewicz_plNonconvexWitness.two_mul_sub_le_norm_sq (x 0)
    rw [sub_zero, Real.norm_eq_abs, sq_abs] at hpl0; rw [hc0, hc1]; nlinarith [sq_nonneg (x 1)]
  · intro heq; have hval := congr_fun heq (EuclideanSpace.single 1 (1 : ℝ))
    rw [hgrp_eq, hgrp_eq] at hval; simp [TauCeti.plNonconvexWitness_zero] at hval
  · intro heq; have hval := congr_fun heq ((Real.pi / 2) • EuclideanSpace.single 1 (1 : ℝ))
    rw [plWitnessComp_def, plWitnessComp_def] at hval; simp at hval; norm_num at hval

/-- Multi-dimensional (`d = 2`) nonconvex Polyak–Łojasiewicz witness for `m ≥ n` (`(2, 3)`). -/
theorem plWitness_mge_n :
    ¬ ConvexOn ℝ Set.univ (avgObj (plWitnessComp 2 3)) ∧
      IsLowerBounded (plWitnessComp 2 3) 0 ∧ IsAvgSmooth (plWitnessComp 2 3) 8 ∧
      IsAcrossGroupSimilar (plWitnessComp 2 3) 0 ∧ IsWithinGroupSimilar (plWitnessComp 2 3) 1 ∧
      IsAvgPL (plWitnessComp 2 3) (1 / 32) ∧ (∀ i j, Differentiable ℝ (plWitnessComp 2 3 i j)) ∧
      groupObj (plWitnessComp 2 3) 0 ≠ groupObj (plWitnessComp 2 3) 1 ∧
      plWitnessComp 2 3 0 0 ≠ plWitnessComp 2 3 0 1 :=
  plWitnessComp_joint (Or.inl rfl) (Or.inr rfl)

/-- Multi-dimensional (`d = 2`) nonconvex Polyak–Łojasiewicz witness for `n > m` (`(3, 2)`). -/
theorem plWitness_ngt_m :
    ¬ ConvexOn ℝ Set.univ (avgObj (plWitnessComp 3 2)) ∧
      IsLowerBounded (plWitnessComp 3 2) 0 ∧ IsAvgSmooth (plWitnessComp 3 2) 8 ∧
      IsAcrossGroupSimilar (plWitnessComp 3 2) 0 ∧ IsWithinGroupSimilar (plWitnessComp 3 2) 1 ∧
      IsAvgPL (plWitnessComp 3 2) (1 / 32) ∧ (∀ i j, Differentiable ℝ (plWitnessComp 3 2 i j)) ∧
      groupObj (plWitnessComp 3 2) 0 ≠ groupObj (plWitnessComp 3 2) 1 ∧
      plWitnessComp 3 2 0 0 ≠ plWitnessComp 3 2 0 1 :=
  plWitnessComp_joint (Or.inr rfl) (Or.inl rfl)

end Papers.arxiv_2606_15832
