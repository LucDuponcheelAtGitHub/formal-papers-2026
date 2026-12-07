module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multinomial Covariance Bounds and Generalized Gauss--Newton Decomposition

Formalization of the multinomial softmax covariance matrix, Fréchet Jacobian and canonical
`Optimization.hessianMatrix` operator-norm/linearity properties on `EuclideanSpace ℝ ι`, and the
generalized Gauss--Newton (GGN) Hessian decomposition for confident cross-entropy in *Beyond
Quadratic Loss: The Stability Phase Diagram of Adam* (`arXiv:2609.18314v2`), proved under standard
Lean axioms:

1. **Multinomial covariance and simplex `L¹` bounds**: on canonical `Finset.softmax` weights and
   one-hot targets `Pi.single c (1 : ℝ)`, `softmaxCovariance`, `posSemidef_softmaxCovariance`,
   `l2_opNorm_le_trace_of_posSemidef`, `trace_softmaxCovariance_le`,
   `l2_opNorm_softmaxCovariance_le`, and `l1_sub_piSingle_eq`.
2. **Fréchet Jacobian and `Optimization.hessianMatrix` properties on `EuclideanSpace ℝ ι`**:
   `jacobianMatrix`, `l2_opNorm_hessianMatrix_eq`, `hessianMatrix_sum`, and `hessianMatrix_smul`
   under genuine pointwise twice Fréchet differentiability.
3. **GGN decomposition and per-sample curvature bound**: `crossEntropySample` (built on canonical
   `Finset.logSumExp` and bridged to `-log (Finset.softmax)`), `empiricalCrossEntropy`,
   `ggnMatrix`, `hessianMatrix_crossEntropySample_eq`, `l2_opNorm_ggn_le`, and
   `l2_opNorm_hessianMatrix_crossEntropySample_le`.

## Main declarations

- `Papers.arxiv_2609_18314.softmaxCovariance`,
  `Papers.arxiv_2609_18314.posSemidef_softmaxCovariance`,
  `Papers.arxiv_2609_18314.l2_opNorm_le_trace_of_posSemidef`,
  `Papers.arxiv_2609_18314.l2_opNorm_softmaxCovariance_le`,
  `Papers.arxiv_2609_18314.l1_sub_piSingle_eq`.
- `Papers.arxiv_2609_18314.jacobianMatrix`,
  `Papers.arxiv_2609_18314.l2_opNorm_hessianMatrix_eq`,
  `Papers.arxiv_2609_18314.hessianMatrix_sum`,
  `Papers.arxiv_2609_18314.hessianMatrix_smul`.
- `Papers.arxiv_2609_18314.crossEntropySample`,
  `Papers.arxiv_2609_18314.empiricalCrossEntropy`, `Papers.arxiv_2609_18314.ggnMatrix`,
  `Papers.arxiv_2609_18314.hessianMatrix_crossEntropySample_eq`,
  `Papers.arxiv_2609_18314.l2_opNorm_hessianMatrix_crossEntropySample_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{lem:hessian-collapse}` & `\label{proof:hessian-collapse}`:
  `hessianMatrix_crossEntropySample_eq`, `l2_opNorm_softmaxCovariance_le`, `l1_sub_piSingle_eq`,
  `l2_opNorm_ggn_le`, and `l2_opNorm_hessianMatrix_crossEntropySample_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open Filter Optimization Topology
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

private lemma eventually_all_finset {α β : Type*} {l : Filter α} (s : Finset β)
    (P : β → α → Prop) (h : ∀ b ∈ s, ∀ᶠ a in l, P b a) :
    ∀ᶠ a in l, ∀ b ∈ s, P b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hb ↦ absurd hb (Finset.notMem_empty _)
  | insert b s hbs ih =>
    rw [Finset.forall_mem_insert] at h
    filter_upwards [h.1, ih h.2] with a ha1 ha2 b' hb'
    rcases Finset.mem_insert.mp hb' with rfl | hb's
    · exact ha1
    · exact ha2 b' hb's

/-! ### Multinomial covariance matrix, trace, operator norm, and `L¹` bounds -/

/-- Multinomial covariance matrix `C(p) = diag(p) - p pᵀ` associated with a probability vector
`p : K → ℝ`. -/
noncomputable def softmaxCovariance {K : Type*} [DecidableEq K] (p : K → ℝ) :
    Matrix K K ℝ :=
  Matrix.diagonal p - Matrix.of fun k l ↦ p k * p l

/-- Definitional unfolding of `Papers.arxiv_2609_18314.softmaxCovariance`. -/
theorem softmaxCovariance_def {K : Type*} [DecidableEq K] (p : K → ℝ) :
    softmaxCovariance p = Matrix.diagonal p - Matrix.of fun k l ↦ p k * p l := by rfl

/-- Entrywise formula `(softmaxCovariance p) k l = (if k = l then p k else 0) - p k * p l`. -/
@[simp, grind =]
theorem softmaxCovariance_apply {K : Type*} [DecidableEq K] (p : K → ℝ) (k l : K) :
    softmaxCovariance p k l = (if k = l then p k else 0) - p k * p l := by
  simp [softmaxCovariance_def, Matrix.diagonal_apply]

/-- Symmetry of `softmaxCovariance p` for any real vector `p : K → ℝ`. -/
theorem isHermitian_softmaxCovariance {K : Type*} [DecidableEq K] (p : K → ℝ) :
    (softmaxCovariance p).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, star_trivial, softmaxCovariance_apply]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl, Ne.symm hkl, mul_comm]

/-- Positive semidefiniteness of `C(p) = diag(p) - p pᵀ` whenever `p` has nonnegative entries
summing to at most `1` (in particular for any probability vector on `K`). -/
theorem posSemidef_softmaxCovariance {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (hp_nn : ∀ k : K, 0 ≤ p k) (hp_sum : ∑ k : K, p k ≤ 1) :
    (softmaxCovariance p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_softmaxCovariance p, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (softmaxCovariance p *ᵥ x) =
      ∑ k : K, p k * x k ^ 2 - (∑ k : K, p k * x k) ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, softmaxCovariance_apply, sub_mul,
      ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_sub]
    have hcross : ∑ k : K, x k * ∑ l : K, p k * p l * x l = (∑ k : K, p k * x k) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hcross]
    refine congrArg (· - _) (Finset.sum_congr rfl fun k _ ↦ ?_)
    ring
  rw [hquad, sub_nonneg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset K)
    (fun k ↦ Real.sqrt (p k)) (fun k ↦ Real.sqrt (p k) * x k)
  have h1 : ∑ k : K, Real.sqrt (p k) * (Real.sqrt (p k) * x k) = ∑ k : K, p k * x k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp_nn k)]
  have h2 : ∑ k : K, Real.sqrt (p k) ^ 2 = ∑ k : K, p k :=
    Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hp_nn k)
  have h3 : ∑ k : K, (Real.sqrt (p k) * x k) ^ 2 = ∑ k : K, p k * x k ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hp_nn k)]
  rw [h1, h2, h3] at hcs
  have hsum_sq_nn : 0 ≤ ∑ k : K, p k * x k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg (x k))
  calc (∑ k : K, p k * x k) ^ 2
      ≤ (∑ k : K, p k) * ∑ k : K, p k * x k ^ 2 := hcs
    _ ≤ 1 * ∑ k : K, p k * x k ^ 2 := mul_le_mul_of_nonneg_right hp_sum hsum_sq_nn
    _ = ∑ k : K, p k * x k ^ 2 := one_mul _

/-- For any positive semidefinite real matrix `B`, its Euclidean operator norm is bounded above by
its trace: `‖B‖ ≤ Matrix.trace B`. -/
theorem l2_opNorm_le_trace_of_posSemidef {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℝ} (hB : B.PosSemidef) :
    ‖B‖ ≤ Matrix.trace B := by
  by_cases hne : Nonempty K
  · have hop := hB.l2_opNorm_eq_eigenvalues₀_zero
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card K))
    have heig : hB.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) = ‖B‖ := by
      rw [hop]
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [hB.isHermitian.trace_eq_sum_eigenvalues, ← heig]
    exact Finset.single_le_sum (fun i _ ↦ hB.eigenvalues_nonneg i) (Finset.mem_univ _)
  · have hemp : IsEmpty K := not_nonempty_iff.mp hne
    have hB0 : B = 0 := Subsingleton.elim B 0
    simp [hB0]

/-- Exact trace and upper bound for `softmaxCovariance p`:
`Matrix.trace (softmaxCovariance p) = 1 - ∑ k, p_k^2 ≤ 2 * (1 - p_c)` for any class `c : K`. -/
theorem trace_softmaxCovariance_le {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (hp_sum : ∑ k : K, p k = 1) (c : K) :
    Matrix.trace (softmaxCovariance p) = 1 - ∑ k : K, p k ^ 2 ∧
      Matrix.trace (softmaxCovariance p) ≤ 2 * (1 - p c) := by
  have htr : Matrix.trace (softmaxCovariance p) = 1 - ∑ k : K, p k ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, softmaxCovariance_apply, ↓reduceIte,
      Finset.sum_sub_distrib, hp_sum]
    refine congrArg (1 - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    ring
  refine ⟨htr, ?_⟩
  rw [htr]
  have hpc_sq : p c ^ 2 ≤ ∑ k : K, p k ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (p k)) (Finset.mem_univ c)
  have h1m : 1 - p c ^ 2 ≤ 2 * (1 - p c) := by
    nlinarith [sq_nonneg (1 - p c)]
  linarith

/-- Spectral norm bound `‖C(p)‖ ≤ 2 * (1 - p_c)` for `C(p) = diag(p) - p pᵀ`. -/
theorem l2_opNorm_softmaxCovariance_le {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (hp_nn : ∀ k : K, 0 ≤ p k) (hp_sum : ∑ k : K, p k = 1) (c : K) :
    ‖softmaxCovariance p‖ ≤ 2 * (1 - p c) :=
  (l2_opNorm_le_trace_of_posSemidef (posSemidef_softmaxCovariance p hp_nn hp_sum.le)).trans
    (trace_softmaxCovariance_le p hp_sum c).2

/-- Exact `L¹` distance from a probability vector `p` to the one-hot vector `Pi.single c (1 : ℝ)`:
`∑ k : K, |p k - Pi.single c (1 : ℝ) k| = 2 * (1 - p c)`. -/
theorem l1_sub_piSingle_eq {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (hp_nn : ∀ k : K, 0 ≤ p k) (hp_sum : ∑ k : K, p k = 1) (c : K) :
    ∑ k : K, |p k - (Pi.single c (1 : ℝ) : K → ℝ) k| = 2 * (1 - p c) := by
  have hpc_le : p c ≤ 1 := by
    rw [← hp_sum]
    exact Finset.single_le_sum (fun k _ ↦ hp_nn k) (Finset.mem_univ c)
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |p k - (Pi.single c (1 : ℝ) : K → ℝ) k|)
    (Finset.mem_univ c)]
  have hc_term : |p c - (Pi.single c (1 : ℝ) : K → ℝ) c| = 1 - p c := by
    rw [Pi.single_eq_same, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpc_le)]
  have hrest_eq : ∑ k ∈ Finset.univ.erase c, |p k - (Pi.single c (1 : ℝ) : K → ℝ) k| =
      ∑ k ∈ Finset.univ.erase c, p k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), sub_zero, abs_of_nonneg (hp_nn k)]
  have hrest_sum : ∑ k ∈ Finset.univ.erase c, p k = 1 - p c := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ c), hp_sum]
  rw [hc_term, hrest_eq, hrest_sum]
  ring

/-! ### Fréchet Jacobian and `Optimization.hessianMatrix` properties on `EuclideanSpace ℝ ι` -/

/-- Jacobian matrix `J(θ)_{k, i} = (Dz_k(θ))(e_i)` for a logit map
`z : EuclideanSpace ℝ ι → (K → ℝ)`. -/
noncomputable def jacobianMatrix {ι K : Type*} [DecidableEq ι]
    (z : EuclideanSpace ℝ ι → K → ℝ) (θ : EuclideanSpace ℝ ι) : Matrix K ι ℝ :=
  Matrix.of fun k i ↦ (fderiv ℝ (fun θ' ↦ z θ' k) θ) (EuclideanSpace.single i 1)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.jacobianMatrix`. -/
theorem jacobianMatrix_def {ι K : Type*} [DecidableEq ι]
    (z : EuclideanSpace ℝ ι → K → ℝ) (θ : EuclideanSpace ℝ ι) :
    jacobianMatrix z θ =
      Matrix.of fun k i ↦ (fderiv ℝ (fun θ' ↦ z θ' k) θ) (EuclideanSpace.single i 1) := by rfl

/-- Entrywise formula `(jacobianMatrix z θ) k i = (Dz_k(θ))(e_i)`. -/
@[simp, grind =]
theorem jacobianMatrix_apply {ι K : Type*} [DecidableEq ι]
    (z : EuclideanSpace ℝ ι → K → ℝ) (θ : EuclideanSpace ℝ ι) (k : K) (i : ι) :
    jacobianMatrix z θ k i = (fderiv ℝ (fun θ' ↦ z θ' k) θ) (EuclideanSpace.single i 1) := by rfl

private noncomputable def matrixEuclideanOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

private lemma l2_opNorm_eq_matrixEuclideanOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ‖A‖ = ‖matrixEuclideanOp A‖ :=
  Matrix.l2_opNorm_def A

private lemma inner_matrixEuclideanOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, matrixEuclideanOp A y⟫ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  have h1 : matrixEuclideanOp A y = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y := by rfl
  rw [h1, Matrix.inner_toEuclideanCLM]

/-- The Euclidean operator norm of `Optimization.hessianMatrix f θ` agrees with the operator norm
of the second Fréchet derivative `fderiv ℝ (fderiv ℝ f) θ`. -/
theorem l2_opNorm_hessianMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    ‖hessianMatrix f θ‖ = ‖fderiv ℝ (fderiv ℝ f) θ‖ := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    matrixEuclideanOp (hessianMatrix f θ)
  let B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ f) θ
  have hinner : ∀ u v : EuclideanSpace ℝ ι, ⟪u, T v⟫ = B u v := fun u v ↦ by
    rw [inner_matrixEuclideanOp]
    exact (Optimization.fderiv_fderiv_eq_dotProduct_mulVec f θ u v).symm
  rw [l2_opNorm_eq_matrixEuclideanOp]
  change ‖T‖ = ‖B‖
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (norm_nonneg B) fun v ↦ ?_
    by_cases hv0 : T v = 0
    · rw [hv0, norm_zero]
      exact mul_nonneg (norm_nonneg B) (norm_nonneg v)
    · have hsq : ‖T v‖ ^ 2 ≤ (‖B‖ * ‖v‖) * ‖T v‖ := by
        calc ‖T v‖ ^ 2 = ⟪T v, T v⟫ := (real_inner_self_eq_norm_sq (T v)).symm
          _ = B (T v) v := hinner (T v) v
          _ ≤ |(B (T v)) v| := le_abs_self _
          _ ≤ ‖B (T v)‖ * ‖v‖ := (B (T v)).le_opNorm v
          _ ≤ (‖B‖ * ‖T v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (B.le_opNorm (T v)) (norm_nonneg v)
          _ = (‖B‖ * ‖v‖) * ‖T v‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (norm_pos_iff.mpr hv0)
  · refine B.opNorm_le_bound (norm_nonneg T) fun u ↦ ?_
    refine (B u).opNorm_le_bound (mul_nonneg (norm_nonneg T) (norm_nonneg u)) fun v ↦ ?_
    rw [Real.norm_eq_abs, ← hinner u v]
    calc |⟪u, T v⟫| ≤ ‖u‖ * ‖T v‖ := abs_real_inner_le_norm u (T v)
      _ ≤ ‖u‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg u)
      _ = ‖T‖ * ‖u‖ * ‖v‖ := by ring

/-- Linearity of `Optimization.hessianMatrix` under finite sums of functions that are
differentiable near `θ` and twice Fréchet differentiable at `θ`. -/
theorem hessianMatrix_sum {ι α : Type*} [Finite ι] [DecidableEq ι] (s : Finset α)
    (f : α → EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι)
    (hf₁ : ∀ a ∈ s, ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (f a) θ')
    (hf₂ : ∀ a ∈ s, DifferentiableAt ℝ (fderiv ℝ (f a)) θ) :
    hessianMatrix (fun θ' ↦ ∑ a ∈ s, f a θ') θ = ∑ a ∈ s, hessianMatrix (f a) θ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum_ev : fderiv ℝ (fun θ'' ↦ ∑ a ∈ s, f a θ'') =ᶠ[𝓝 θ]
      fun θ' ↦ ∑ a ∈ s, fderiv ℝ (f a) θ' := by
    have hall : ∀ᶠ θ' in 𝓝 θ, ∀ a ∈ s, HasFDerivAt (f a) (fderiv ℝ (f a) θ') θ' :=
      eventually_all_finset s (fun a θ' ↦ HasFDerivAt (f a) (fderiv ℝ (f a) θ') θ')
        fun a ha ↦ (hf₁ a ha).mono fun _ h ↦ h.hasFDerivAt
    filter_upwards [hall] with θ' hθ'
    exact (HasFDerivAt.fun_sum fun a ha ↦ hθ' a ha).fderiv
  have hd2_sum : fderiv ℝ (fderiv ℝ (fun θ'' ↦ ∑ a ∈ s, f a θ'')) θ =
      ∑ a ∈ s, fderiv ℝ (fderiv ℝ (f a)) θ :=
    ((HasFDerivAt.fun_sum fun a ha ↦ (hf₂ a ha).hasFDerivAt).congr_of_eventuallyEq
      hsum_ev).fderiv
  ext i j
  simp [hessianMatrix_apply, Matrix.sum_apply, hd2_sum]

/-- Linearity of `Optimization.hessianMatrix` under scalar multiplication for any function
differentiable near `θ` and twice Fréchet differentiable at `θ`. -/
theorem hessianMatrix_smul {ι : Type*} [Finite ι] [DecidableEq ι]
    (c : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι)
    (hf₁ : ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ f θ')
    (hf₂ : DifferentiableAt ℝ (fderiv ℝ f) θ) :
    hessianMatrix (fun θ' ↦ c * f θ') θ = c • hessianMatrix f θ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hev : fderiv ℝ (fun θ'' ↦ c * f θ'') =ᶠ[𝓝 θ] fun θ' ↦ c • fderiv ℝ f θ' := by
    filter_upwards [hf₁] with θ' hθ'
    exact (hθ'.hasFDerivAt.const_smul c).fderiv
  have hd2 : fderiv ℝ (fderiv ℝ (fun θ'' ↦ c * f θ'')) θ = c • fderiv ℝ (fderiv ℝ f) θ :=
    ((hf₂.hasFDerivAt.const_smul c).congr_of_eventuallyEq hev).fderiv
  ext i j
  simp [hessianMatrix_apply, hd2, smul_eq_mul]

/-! ### Generalized Gauss--Newton decomposition and per-sample norm bounds -/

/-- Unregularized softmax cross-entropy loss `-log p_c(z(θ)) = logSumExp(z(θ)) - z_c(θ)` for a
single sample with logits `z : EuclideanSpace ℝ ι → K → ℝ` and correct class `c : K`. -/
noncomputable def crossEntropySample {ι K : Type*} [Fintype K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (c : K) (θ : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.logSumExp (z θ) - z θ c

/-- Definitional unfolding of `Papers.arxiv_2609_18314.crossEntropySample`. -/
theorem crossEntropySample_def {ι K : Type*} [Fintype K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (c : K) (θ : EuclideanSpace ℝ ι) :
    crossEntropySample z c θ = Finset.univ.logSumExp (z θ) - z θ c := by rfl

/-- Explicit sum-of-exponentials expansion
`crossEntropySample z c θ = Real.log (∑ k : K, Real.exp (z θ k)) - z θ c`. -/
theorem crossEntropySample_eq_log_sum_exp {ι K : Type*} [Fintype K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (c : K) (θ : EuclideanSpace ℝ ι) :
    crossEntropySample z c θ = Real.log (∑ k : K, Real.exp (z θ k)) - z θ c := by
  rw [crossEntropySample_def, Finset.logSumExp_def]

/-- Negative log-probability identity
`crossEntropySample z c θ = -Real.log (Finset.univ.softmax (z θ) c)` on any nonempty class set
`K`. -/
theorem crossEntropySample_eq_neg_log_softmax {ι K : Type*} [Fintype K] [Nonempty K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (c : K) (θ : EuclideanSpace ℝ ι) :
    crossEntropySample z c θ = -Real.log (Finset.univ.softmax (z θ) c) := by
  rw [crossEntropySample_def, Finset.log_softmax Finset.univ_nonempty (z θ) c, neg_sub]

/-- Empirical average cross-entropy loss `N⁻¹ ∑_i ℓ_i(θ)` over a finite sample index set
`ιData`. -/
noncomputable def empiricalCrossEntropy {ι K ιData : Type*} [Fintype K] [Fintype ιData]
    (z : ιData → EuclideanSpace ℝ ι → K → ℝ) (c : ιData → K) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ((Fintype.card ιData : ℝ)⁻¹) * ∑ i : ιData, crossEntropySample (z i) (c i) θ

/-- Definitional unfolding of `Papers.arxiv_2609_18314.empiricalCrossEntropy`. -/
theorem empiricalCrossEntropy_def {ι K ιData : Type*} [Fintype K] [Fintype ιData]
    (z : ιData → EuclideanSpace ℝ ι → K → ℝ) (c : ιData → K) (θ : EuclideanSpace ℝ ι) :
    empiricalCrossEntropy z c θ =
      ((Fintype.card ιData : ℝ)⁻¹) * ∑ i : ιData, crossEntropySample (z i) (c i) θ := by rfl

/-- Generalized Gauss--Newton (GGN) first-order curvature matrix
`J(θ)ᵀ * C(Finset.univ.softmax (z θ)) * J(θ)`. -/
noncomputable def ggnMatrix {ι K : Type*} [DecidableEq ι] [Fintype K] [DecidableEq K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (jacobianMatrix z θ)ᵀ * softmaxCovariance (Finset.univ.softmax (z θ)) * jacobianMatrix z θ

/-- Definitional unfolding of `Papers.arxiv_2609_18314.ggnMatrix`. -/
theorem ggnMatrix_def {ι K : Type*} [DecidableEq ι] [Fintype K] [DecidableEq K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (θ : EuclideanSpace ℝ ι) :
    ggnMatrix z θ =
      (jacobianMatrix z θ)ᵀ * softmaxCovariance (Finset.univ.softmax (z θ)) *
        jacobianMatrix z θ := by rfl

private lemma hasFDerivAt_crossEntropySample {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (z : E → K → ℝ) (c : K) (θ : E) (Dz : K → E →L[ℝ] ℝ)
    (hz : ∀ k : K, HasFDerivAt (fun θ' ↦ z θ' k) (Dz k) θ) :
    HasFDerivAt (fun θ' ↦ Real.log (∑ k : K, Real.exp (z θ' k)) - z θ' c)
      (∑ k : K, (Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k) θ := by
  have hS_pos : 0 < ∑ k : K, Real.exp (z θ k) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos (z θ k)) Finset.univ_nonempty
  have hS_deriv : HasFDerivAt (fun θ' : E ↦ ∑ k : K, Real.exp (z θ' k))
      (∑ k : K, Real.exp (z θ k) • Dz k) θ :=
    HasFDerivAt.fun_sum (u := Finset.univ) (A := fun k θ' ↦ Real.exp (z θ' k))
      (A' := fun k ↦ Real.exp (z θ k) • Dz k) fun k _ ↦ (hz k).exp
  have hlog_deriv : HasFDerivAt (fun θ' ↦ Real.log (∑ k : K, Real.exp (z θ' k)))
      ((∑ k : K, Real.exp (z θ k))⁻¹ • ∑ k : K, Real.exp (z θ k) • Dz k) θ :=
    hS_deriv.log hS_pos.ne'
  have hce_deriv : HasFDerivAt (fun θ' ↦ Real.log (∑ k : K, Real.exp (z θ' k)) - z θ' c)
      (((∑ k : K, Real.exp (z θ k))⁻¹ • ∑ k : K, Real.exp (z θ k) • Dz k) - Dz c) θ :=
    hlog_deriv.sub (hz c)
  have hsimp : ((∑ k : K, Real.exp (z θ k))⁻¹ • ∑ k : K, Real.exp (z θ k) • Dz k) - Dz c =
      ∑ k : K, (Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k := by
    rw [Finset.smul_sum]
    have hsmul : ∀ k : K, (∑ j : K, Real.exp (z θ j))⁻¹ • (Real.exp (z θ k) • Dz k) =
        Finset.univ.softmax (z θ) k • Dz k := fun k ↦ by
      rw [smul_smul, inv_mul_eq_div, Finset.softmax_apply]
    simp_rw [hsmul, sub_smul, Finset.sum_sub_distrib]
    refine congrArg (_ - ·) ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  rwa [hsimp] at hce_deriv

private lemma hasFDerivAt_softmax {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K]
    (z : E → K → ℝ) (θ : E) (Dz : K → E →L[ℝ] ℝ)
    (hz : ∀ k : K, HasFDerivAt (fun θ' ↦ z θ' k) (Dz k) θ) (k : K) :
    HasFDerivAt (fun θ' ↦ Finset.univ.softmax (z θ') k)
      (Finset.univ.softmax (z θ) k •
        (Dz k - ∑ l : K, Finset.univ.softmax (z θ) l • Dz l)) θ := by
  have hS_pos : ∀ θ', 0 < ∑ l : K, Real.exp (z θ' l) :=
    fun θ' ↦ Finset.sum_pos (fun l _ ↦ Real.exp_pos (z θ' l)) Finset.univ_nonempty
  have hS_deriv : HasFDerivAt (fun θ' : E ↦ ∑ l : K, Real.exp (z θ' l))
      (∑ l : K, Real.exp (z θ l) • Dz l) θ :=
    HasFDerivAt.fun_sum (u := Finset.univ) (A := fun l θ' ↦ Real.exp (z θ' l))
      (A' := fun l ↦ Real.exp (z θ l) • Dz l) fun l _ ↦ (hz l).exp
  have hlog_deriv : HasFDerivAt (fun θ' ↦ Real.log (∑ l : K, Real.exp (z θ' l)))
      (∑ l : K, Finset.univ.softmax (z θ) l • Dz l) θ := by
    have h := hS_deriv.log (hS_pos θ).ne'
    have hsmul : (∑ l : K, Real.exp (z θ l))⁻¹ • ∑ l : K, Real.exp (z θ l) • Dz l =
        ∑ l : K, Finset.univ.softmax (z θ) l • Dz l := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, inv_mul_eq_div, Finset.softmax_apply]
    rwa [hsmul] at h
  have hexp_sub :
      HasFDerivAt (fun θ' ↦ Real.exp (z θ' k - Real.log (∑ l : K, Real.exp (z θ' l))))
        (Real.exp (z θ k - Real.log (∑ l : K, Real.exp (z θ l))) •
          (Dz k - ∑ l : K, Finset.univ.softmax (z θ) l • Dz l)) θ :=
    ((hz k).sub hlog_deriv).exp
  have hfun_eq : (fun θ' ↦ Finset.univ.softmax (z θ') k) =
      fun θ' ↦ Real.exp (z θ' k - Real.log (∑ l : K, Real.exp (z θ' l))) := by
    ext θ'
    rw [Real.exp_sub, Real.exp_log (hS_pos θ'), Finset.softmax_apply]
  have hval_eq : Real.exp (z θ k - Real.log (∑ l : K, Real.exp (z θ l))) =
      Finset.univ.softmax (z θ) k := by
    rw [Real.exp_sub, Real.exp_log (hS_pos θ), Finset.softmax_apply]
  rw [hfun_eq]
  rwa [hval_eq] at hexp_sub

/-- Twice Fréchet differentiability of `crossEntropySample z c` at `θ` whenever each class logit
`θ' ↦ z θ' k` is differentiable on a neighborhood of `θ` and twice Fréchet differentiable at `θ`. -/
theorem differentiableAt_fderiv_crossEntropySample {ι K : Type*} [Finite ι]
    [Fintype K] [Nonempty K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (c : K) (θ : EuclideanSpace ℝ ι)
    (hz₁ : ∀ k : K, ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ'' ↦ z θ'' k) θ')
    (hz₂ : ∀ k : K, DifferentiableAt ℝ (fderiv ℝ (fun θ'' ↦ z θ'' k)) θ) :
    (∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (crossEntropySample z c) θ') ∧
      DifferentiableAt ℝ (fderiv ℝ (crossEntropySample z c)) θ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let Dz : K → EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    fun k ↦ fderiv ℝ (fun θ'' ↦ z θ'' k)
  have hDz_all : ∀ᶠ θ' in 𝓝 θ, ∀ k ∈ Finset.univ,
      HasFDerivAt (fun θ'' ↦ z θ'' k) (Dz k θ') θ' :=
    eventually_all_finset Finset.univ (fun k θ' ↦ HasFDerivAt (fun θ'' ↦ z θ'' k) (Dz k θ') θ')
      fun k _ ↦ (hz₁ k).mono fun _ h ↦ h.hasFDerivAt
  have hce_fn : crossEntropySample z c =
      fun θ'' ↦ Real.log (∑ k : K, Real.exp (z θ'' k)) - z θ'' c :=
    funext (crossEntropySample_eq_log_sum_exp z c)
  have hce_has_ev : ∀ᶠ θ' in 𝓝 θ,
      HasFDerivAt (crossEntropySample z c)
        (∑ k : K, (Finset.univ.softmax (z θ') k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k θ')
        θ' := by
    filter_upwards [hDz_all] with θ' hθ'
    rw [hce_fn]
    exact hasFDerivAt_crossEntropySample z c θ' (fun k ↦ Dz k θ')
      (fun k ↦ hθ' k (Finset.mem_univ k))
  have hfderiv_ce_ev :
      fderiv ℝ (crossEntropySample z c) =ᶠ[𝓝 θ]
        fun θ' ↦ ∑ k : K,
          (Finset.univ.softmax (z θ') k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k θ' :=
    hce_has_ev.mono fun _ h ↦ h.fderiv
  have hz_at : ∀ k : K, HasFDerivAt (fun θ' ↦ z θ' k) (Dz k θ) θ :=
    fun k ↦ (hz₁ k).self_of_nhds.hasFDerivAt
  have hterm : ∀ k : K,
      HasFDerivAt
        (fun θ' ↦ (Finset.univ.softmax (z θ') k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k θ')
        ((Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k) • fderiv ℝ (Dz k) θ +
          (Finset.univ.softmax (z θ) k •
            (Dz k θ - ∑ l : K, Finset.univ.softmax (z θ) l • Dz l θ)).smulRight (Dz k θ)) θ :=
    fun k ↦ ((hasFDerivAt_softmax z θ (fun l ↦ Dz l θ) hz_at k).sub_const
      ((Pi.single c (1 : ℝ) : K → ℝ) k)).smul (hz₂ k).hasFDerivAt
  have hsum_diff :
      DifferentiableAt ℝ
        (fun θ' ↦ ∑ k ∈ Finset.univ,
          (Finset.univ.softmax (z θ') k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k θ') θ :=
    (HasFDerivAt.fun_sum fun k _ ↦ hterm k).differentiableAt
  exact ⟨hce_has_ev.mono fun _ h ↦ h.differentiableAt,
    hsum_diff.congr_of_eventuallyEq hfderiv_ce_ev⟩

/-- **Generalized Gauss--Newton (GGN) Hessian Decomposition**:
for any logit map `z : EuclideanSpace ℝ ι → K → ℝ` (`[Nonempty K]`) whose coordinates are
differentiable near `θ` and twice Fréchet differentiable at `θ`,
`hessianMatrix (crossEntropySample z c) θ =
  J(θ)ᵀ * C(p(θ)) * J(θ) + ∑_k (p_k(θ) - y_k) ∇²z_k(θ)` with `p(θ) = Finset.univ.softmax (z θ)`
and `y = Pi.single c (1 : ℝ)`. -/
theorem hessianMatrix_crossEntropySample_eq {ι K : Type*} [Finite ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (c : K) (θ : EuclideanSpace ℝ ι)
    (hz₁ : ∀ k : K, ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ'' ↦ z θ'' k) θ')
    (hz₂ : ∀ k : K, DifferentiableAt ℝ (fderiv ℝ (fun θ'' ↦ z θ'' k)) θ) :
    hessianMatrix (crossEntropySample z c) θ =
      ggnMatrix z θ +
        ∑ k : K, (Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k) •
          hessianMatrix (fun θ' ↦ z θ' k) θ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let Dz : K → EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    fun k ↦ fderiv ℝ (fun θ'' ↦ z θ'' k)
  have hDz_all : ∀ᶠ θ' in 𝓝 θ, ∀ k ∈ Finset.univ,
      HasFDerivAt (fun θ'' ↦ z θ'' k) (Dz k θ') θ' :=
    eventually_all_finset Finset.univ (fun k θ' ↦ HasFDerivAt (fun θ'' ↦ z θ'' k) (Dz k θ') θ')
      fun k _ ↦ (hz₁ k).mono fun _ h ↦ h.hasFDerivAt
  have hz_at : ∀ k : K, HasFDerivAt (fun θ' ↦ z θ' k) (Dz k θ) θ :=
    fun k ↦ (hz₁ k).self_of_nhds.hasFDerivAt
  have hce_fn : crossEntropySample z c =
      fun θ'' ↦ Real.log (∑ k : K, Real.exp (z θ'' k)) - z θ'' c :=
    funext (crossEntropySample_eq_log_sum_exp z c)
  have hfderiv_ce_ev :
      fderiv ℝ (crossEntropySample z c) =ᶠ[𝓝 θ]
        fun θ' ↦ ∑ k : K,
          (Finset.univ.softmax (z θ') k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k θ' := by
    filter_upwards [hDz_all] with θ' hθ'
    rw [hce_fn]
    exact (hasFDerivAt_crossEntropySample z c θ' (fun k ↦ Dz k θ')
      (fun k ↦ hθ' k (Finset.mem_univ k))).fderiv
  have hterm_deriv : ∀ k : K,
      HasFDerivAt
        (fun θ' ↦ (Finset.univ.softmax (z θ') k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k θ')
        ((Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k) • fderiv ℝ (Dz k) θ +
          (Finset.univ.softmax (z θ) k •
            (Dz k θ - ∑ l : K, Finset.univ.softmax (z θ) l • Dz l θ)).smulRight (Dz k θ)) θ := by
    intro k
    have hcoeff :
        HasFDerivAt (fun θ' ↦ Finset.univ.softmax (z θ') k - (Pi.single c (1 : ℝ) : K → ℝ) k)
          (Finset.univ.softmax (z θ) k •
            (Dz k θ - ∑ l : K, Finset.univ.softmax (z θ) l • Dz l θ)) θ :=
      (hasFDerivAt_softmax z θ (fun l ↦ Dz l θ) hz_at k).sub_const
        ((Pi.single c (1 : ℝ) : K → ℝ) k)
    exact hcoeff.smul (hz₂ k).hasFDerivAt
  have hsum_deriv :
      HasFDerivAt
        (fun θ' ↦ ∑ k ∈ Finset.univ,
          (Finset.univ.softmax (z θ') k - (Pi.single c (1 : ℝ) : K → ℝ) k) • Dz k θ')
        (∑ k ∈ Finset.univ,
          ((Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k) • fderiv ℝ (Dz k) θ +
            (Finset.univ.softmax (z θ) k •
              (Dz k θ - ∑ l : K, Finset.univ.softmax (z θ) l • Dz l θ)).smulRight (Dz k θ))) θ :=
    HasFDerivAt.fun_sum fun k _ ↦ hterm_deriv k
  have hd2_ce := (hsum_deriv.congr_of_eventuallyEq hfderiv_ce_ev).fderiv
  have hjac_eq : ∀ k : K, ∀ i : ι, jacobianMatrix z θ k i = Dz k θ (EuclideanSpace.single i 1) :=
    fun k i ↦ rfl
  ext i j
  rw [hessianMatrix_apply, hd2_ce, Matrix.add_apply, Matrix.sum_apply, ggnMatrix_def]
  simp only [FunLike.coe_sum, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, Finset.sum_apply, smul_eq_mul, Matrix.smul_apply, hessianMatrix_apply, Dz]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, softmaxCovariance_apply, hjac_eq]
  have hinner : ∀ l : K,
      (∑ k : K, Dz k θ (EuclideanSpace.single i 1) *
        ((if k = l then Finset.univ.softmax (z θ) k else 0) -
          Finset.univ.softmax (z θ) k * Finset.univ.softmax (z θ) l)) =
      Finset.univ.softmax (z θ) l * Dz l θ (EuclideanSpace.single i 1) -
        ∑ k : K, Finset.univ.softmax (z θ) k * Finset.univ.softmax (z θ) l *
          Dz k θ (EuclideanSpace.single i 1) := by
    intro l
    have hterm : ∀ k : K,
        Dz k θ (EuclideanSpace.single i 1) *
          ((if k = l then Finset.univ.softmax (z θ) k else 0) -
            Finset.univ.softmax (z θ) k * Finset.univ.softmax (z θ) l) =
        (if k = l then Finset.univ.softmax (z θ) k * Dz k θ (EuclideanSpace.single i 1) else 0) -
          Finset.univ.softmax (z θ) k * Finset.univ.softmax (z θ) l *
            Dz k θ (EuclideanSpace.single i 1) := fun k ↦ by
      by_cases hkl : k = l <;> simp [hkl] <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner, mul_sub, sub_mul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Spectral norm bound on the GGN curvature matrix:
`‖ggnMatrix z θ‖ ≤ 2 * (1 - Finset.univ.softmax (z θ) c) * ‖jacobianMatrix z θ‖ ^ 2`. -/
theorem l2_opNorm_ggn_le {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (c : K) (θ : EuclideanSpace ℝ ι) :
    ‖ggnMatrix z θ‖ ≤ 2 * (1 - Finset.univ.softmax (z θ) c) * ‖jacobianMatrix z θ‖ ^ 2 := by
  let J := jacobianMatrix z θ
  let C := softmaxCovariance (Finset.univ.softmax (z θ))
  have hC : ‖C‖ ≤ 2 * (1 - Finset.univ.softmax (z θ) c) :=
    l2_opNorm_softmaxCovariance_le (Finset.univ.softmax (z θ))
      (Finset.softmax_nonneg Finset.univ (z θ))
      (Finset.sum_softmax Finset.univ_nonempty (z θ)) c
  have hJT : ‖Jᵀ‖ = ‖J‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose J
  calc ‖ggnMatrix z θ‖
      = ‖Jᵀ * C * J‖ := by rw [ggnMatrix_def]
    _ ≤ ‖Jᵀ * C‖ * ‖J‖ := Matrix.l2_opNorm_mul (Jᵀ * C) J
    _ ≤ (‖Jᵀ‖ * ‖C‖) * ‖J‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Jᵀ C) (norm_nonneg J)
    _ = ‖C‖ * ‖J‖ ^ 2 := by rw [hJT]; ring
    _ ≤ (2 * (1 - Finset.univ.softmax (z θ) c)) * ‖J‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC (sq_nonneg ‖J‖)

/-- Per-sample Hessian operator norm bound: if each class logit is differentiable near `θ` and
twice Fréchet differentiable at `θ` with `‖hessianMatrix (fun θ' ↦ z θ' k) θ‖ ≤ B₂`, then
`‖hessianMatrix (crossEntropySample z c) θ‖ ≤
  2 * (1 - Finset.univ.softmax (z θ) c) * (‖J(θ)‖² + B₂)`. -/
theorem l2_opNorm_hessianMatrix_crossEntropySample_le {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [Nonempty K]
    (z : EuclideanSpace ℝ ι → K → ℝ) (c : K) (θ : EuclideanSpace ℝ ι)
    (hz₁ : ∀ k : K, ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ'' ↦ z θ'' k) θ')
    (hz₂ : ∀ k : K, DifferentiableAt ℝ (fderiv ℝ (fun θ'' ↦ z θ'' k)) θ)
    {B₂ : ℝ} (hB₂ : ∀ k : K, ‖hessianMatrix (fun θ' ↦ z θ' k) θ‖ ≤ B₂) :
    ‖hessianMatrix (crossEntropySample z c) θ‖ ≤
      2 * (1 - Finset.univ.softmax (z θ) c) * (‖jacobianMatrix z θ‖ ^ 2 + B₂) := by
  classical
  rw [hessianMatrix_crossEntropySample_eq z c θ hz₁ hz₂]
  have hG := l2_opNorm_ggn_le z c θ
  let rem := ∑ k : K, (Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k) •
    hessianMatrix (fun θ' ↦ z θ' k) θ
  have hR : ‖rem‖ ≤ 2 * (1 - Finset.univ.softmax (z θ) c) * B₂ := by
    calc ‖rem‖ ≤ ∑ k : K, ‖(Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k) •
            hessianMatrix (fun θ' ↦ z θ' k) θ‖ := norm_sum_le _ _
      _ = ∑ k : K, |Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k| *
            ‖hessianMatrix (fun θ' ↦ z θ' k) θ‖ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k : K, |Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k| * B₂ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hB₂ k) (abs_nonneg _)
      _ = (∑ k : K, |Finset.univ.softmax (z θ) k - (Pi.single c (1 : ℝ) : K → ℝ) k|) * B₂ :=
          (Finset.sum_mul _ _ _).symm
      _ = 2 * (1 - Finset.univ.softmax (z θ) c) * B₂ := by
          rw [l1_sub_piSingle_eq (Finset.univ.softmax (z θ))
            (Finset.softmax_nonneg Finset.univ (z θ))
            (Finset.sum_softmax Finset.univ_nonempty (z θ)) c]
  calc ‖ggnMatrix z θ + rem‖ ≤ ‖ggnMatrix z θ‖ + ‖rem‖ := norm_add_le _ _
    _ ≤ 2 * (1 - Finset.univ.softmax (z θ) c) * ‖jacobianMatrix z θ‖ ^ 2 +
          2 * (1 - Finset.univ.softmax (z θ) c) * B₂ := add_le_add hG hR
    _ = 2 * (1 - Finset.univ.softmax (z θ) c) * (‖jacobianMatrix z θ‖ ^ 2 + B₂) := by ring

end Papers.arxiv_2609_18314
