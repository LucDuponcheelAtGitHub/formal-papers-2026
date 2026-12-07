module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Wiratama, Kenneth Duru, Yunho Kim, "A
   space-time dual-pairing summation-by-parts framework for forward and adjoint wave equations",
   arXiv:2603.17014, https://arxiv.org/abs/2603.17014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.DualPairing
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.SquareRootGronwall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Discrete DP-SBP Forward and Adjoint Wave Problems

Formalization of Section 3 (DP-SBP assumptions (A.1)–(A.4) and Remark 1, built on the canonical
`NumericalAnalysis.SummationByParts.IsDPSBPOperator` carrier) and Section 3.1 (semi-discrete
forward and adjoint wave equations, energy estimates, and Lagrangian first variation) of
Wiratama–Duru–Kim, *A space-time dual-pairing summation-by-parts framework for forward and
adjoint wave equations* (`arXiv:2603.17014v2`). All theorems are proved under standard Lean axioms.

## Main declarations

- `weightedInner_add_left`, `weightedInner_add_right`, `weightedInner_sub_left`,
  `weightedInner_sub_right`, `weightedInner_neg_left`, `weightedInner_neg_right`,
  `weightedInner_smul_left`, `weightedInner_smul_right`
- `polySubspace`, `polySubspace_one_eq_span`, `remark1_traditional_sbp_isDPSBP`,
  `remark1_dpAverage_isFSBP`
- `stdBasisFirst`, `stdBasisLast`, `projFirst`, `projLast`, `diagSq`, `diagInv`, `diagInvSq`,
  `semiDiscreteDxx`, `semiDiscreteB`, `semiDiscreteTildeS`, `semiDiscreteRHS`,
  `IsSemiDiscreteForwardSol`, `IsSemiDiscreteCompactSol`, `semiDiscreteForward_iff_compact`
- `semiDiscreteEnergy`, `semiDiscreteBT`, `semiDiscrete_energy_deriv_eq`,
  `semiDiscrete_energy_conservation`, `semiDiscrete_energy_damped_bound`,
  `semiDiscrete_sqrt_energy_bound_of_rate`, `semiDiscrete_sqrt_energy_bound`
- `semiDiscreteDxx_selfAdjoint`, `semiDiscreteLagrangian`, `semiDiscrete_first_variation_ibp`,
  `semiDiscrete_lagrangian_first_variation`, `IsSemiDiscreteAdjointSol`,
  `semiDiscreteAdjointEnergy`, `semiDiscreteAdjointBT`,
  `semiDiscrete_adjoint_energy_damped_bound`, `semiDiscrete_adjoint_sqrt_energy_bound`
- `trapezoidal_constant_mode_witness`

## Source correspondence

- Section 3 (`(A.1)`–`(A.4)`, Eqs. (19)–(21), Remark 1): `polySubspace`,
  `NumericalAnalysis.SummationByParts.IsDPSBPOperator`, `remark1_traditional_sbp_isDPSBP`,
  `remark1_dpAverage_isFSBP`.
- Section 3.1.1, Eqs. (22)–(31), Theorems 5–6, Corollary 2: `semiDiscreteRHS`,
  `IsSemiDiscreteForwardSol`, `semiDiscreteEnergy`, `semiDiscreteBT`,
  `semiDiscrete_energy_deriv_eq`, `semiDiscrete_energy_conservation`,
  `semiDiscrete_energy_damped_bound`, `semiDiscrete_sqrt_energy_bound_of_rate`,
  `semiDiscrete_sqrt_energy_bound`, `semiDiscreteDxx`, `semiDiscreteB`, `semiDiscreteTildeS`,
  `IsSemiDiscreteCompactSol`, `semiDiscreteForward_iff_compact`.
- Section 3.1.2, Lemma 1, Eqs. (32)–(37), Theorems 7–8: `semiDiscreteDxx_selfAdjoint`,
  `semiDiscreteLagrangian`, `semiDiscrete_first_variation_ibp`,
  `semiDiscrete_lagrangian_first_variation`, `IsSemiDiscreteAdjointSol`,
  `semiDiscreteAdjointEnergy`, `semiDiscreteAdjointBT`,
  `semiDiscrete_adjoint_energy_damped_bound`, `semiDiscrete_adjoint_sqrt_energy_bound`.
-/

public section

namespace Papers.arxiv_2603_17014

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Section 0: Weighted Inner Product and Calculus Helpers -/

section WeightedInnerHelpers

theorem weightedInner_add_left {N : ℕ} (w u₁ u₂ v : Fin N → ℝ) :
    weightedInner w (u₁ + u₂) v = weightedInner w u₁ v + weightedInner w u₂ v := by
  simp only [weightedInner_def, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
theorem weightedInner_add_right {N : ℕ} (w u v₁ v₂ : Fin N → ℝ) :
    weightedInner w u (v₁ + v₂) = weightedInner w u v₁ + weightedInner w u v₂ := by
  simp only [weightedInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem weightedInner_sub_left {N : ℕ} (w u₁ u₂ v : Fin N → ℝ) :
    weightedInner w (u₁ - u₂) v = weightedInner w u₁ v - weightedInner w u₂ v := by
  simp only [weightedInner_def, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
theorem weightedInner_sub_right {N : ℕ} (w u v₁ v₂ : Fin N → ℝ) :
    weightedInner w u (v₁ - v₂) = weightedInner w u v₁ - weightedInner w u v₂ := by
  simp only [weightedInner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem weightedInner_neg_left {N : ℕ} (w u v : Fin N → ℝ) :
    weightedInner w (-u) v = -weightedInner w u v := by
  simp only [weightedInner_def, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
theorem weightedInner_neg_right {N : ℕ} (w u v : Fin N → ℝ) :
    weightedInner w u (-v) = -weightedInner w u v := by
  simp only [weightedInner_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
theorem weightedInner_smul_left {N : ℕ} (w : Fin N → ℝ) (a : ℝ) (u v : Fin N → ℝ) :
    weightedInner w (a • u) v = a * weightedInner w u v := by
  simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; ring
theorem weightedInner_smul_right {N : ℕ} (w : Fin N → ℝ) (a : ℝ) (u v : Fin N → ℝ) :
    weightedInner w u (a • v) = a * weightedInner w u v := by
  simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; ring

/-- Cauchy-Schwarz inequality for the discrete $H_x$-weighted inner product. -/
theorem abs_weightedInner_le {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (u v : Fin N → ℝ) :
    |weightedInner w u v| ≤ weightedNorm w u * weightedNorm w v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ Real.sqrt (w i) * u i) (fun i ↦ Real.sqrt (w i) * v i)
  have h1 : ∑ i : Fin N, (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i) =
      weightedInner w u v := by
    rw [weightedInner_def]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show Real.sqrt (w i) * u i * (Real.sqrt (w i) * v i) =
        (Real.sqrt (w i) * Real.sqrt (w i)) * (u i * v i) by ring, Real.mul_self_sqrt (hw i)]
  have h2 : ∀ z : Fin N → ℝ, ∑ i : Fin N, (Real.sqrt (w i) * z i) ^ 2 = weightedNormSq w z :=
    fun z ↦ by
      rw [weightedNormSq_def, weightedInner_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw i)]; ring
  rw [h1, h2 u, h2 v] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (weightedNormSq_nonneg hw u)] at hsqrt
theorem weightedInner_le_mul {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (u v : Fin N → ℝ) :
    weightedInner w u v ≤ weightedNorm w u * weightedNorm w v :=
  (le_abs_self _).trans (abs_weightedInner_le hw u v)
theorem hasDerivAt_weightedInner {N : ℕ} (w : Fin N → ℝ) {f g : ℝ → Fin N → ℝ}
    {f' g' : Fin N → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ weightedInner w (f s) (g s))
      (weightedInner w f' (g t) + weightedInner w (f t) g') t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, w i * (f s i * g s i))
      (∑ i : Fin N, w i * (f' i * g t i + f t i * g' i)) t := HasDerivAt.fun_sum fun i _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      hf).mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivAt t hg)).const_mul (w i)
  refine hsum.congr_deriv ?_; simp only [weightedInner_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem hasDerivAt_weightedNormSq {N : ℕ} (w : Fin N → ℝ) {f : ℝ → Fin N → ℝ}
    {f' : Fin N → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ weightedNormSq w (f s)) (2 * weightedInner w (f t) f') t := by
  refine (hasDerivAt_weightedInner w hf hf).congr_deriv ?_; rw [weightedInner_symm w f' (f t)]; ring
private theorem continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {N : ℕ}
    (F : Fin N → α → ℝ) {s : Set α} (hF : ∀ i, ContinuousOn (F i) s) :
    ContinuousOn (fun t ↦ ∑ i : Fin N, F i t) s := by
  have hgen : ∀ A : Finset (Fin N), ContinuousOn (fun t ↦ ∑ i ∈ A, F i t) s := fun A ↦ by
    induction A using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert j A hj ih => simpa only [Finset.sum_insert hj] using ((hF j).fun_add ih)
  exact hgen Finset.univ
theorem continuousOn_weightedInner {N : ℕ} (w : Fin N → ℝ) {f g : ℝ → Fin N → ℝ}
    {s : Set ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ weightedInner w (f t) (g t)) s := by
  simp only [weightedInner_def]; exact continuousOn_sum_fin _ fun i ↦ continuousOn_const.mul
    (((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg))
theorem continuousOn_weightedNormSq {N : ℕ} (w : Fin N → ℝ) {f : ℝ → Fin N → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (fun t ↦ weightedNormSq w (f t)) s :=
  continuousOn_weightedInner w hf hf
theorem continuousOn_weightedNorm {N : ℕ} (w : Fin N → ℝ) {f : ℝ → Fin N → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (fun t ↦ weightedNorm w (f t)) s :=
  (continuousOn_weightedNormSq w hf).sqrt
theorem continuousOn_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {f : ℝ → Fin N → ℝ}
    {s : Set ℝ} (hf : ContinuousOn f s) : ContinuousOn (fun t ↦ A *ᵥ f t) s := by
  rw [continuousOn_pi]; exact fun i ↦ continuousOn_sum_fin _ fun j ↦
    continuousOn_const.mul ((continuous_apply j).comp_continuousOn hf)
theorem hasDerivAt_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {f : ℝ → Fin N → ℝ}
    {f' : Fin N → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ A *ᵥ f s) (A *ᵥ f') t := by
  refine hasDerivAt_pi.2 fun i ↦ ?_; simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.1 hf j).const_mul (A i j)
end WeightedInnerHelpers

/-! ### Section 1: Polynomial Subspace and DP-SBP Operators -/

section DPSBPOperator
/-- Subspace of univariate polynomials of degree at most $p$ in $\mathbb{R} \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def polySubspace (p : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin (p + 1) ↦ fun t : ℝ ↦ t ^ k.1)
theorem polySubspace_def (p : ℕ) : polySubspace p =
    Submodule.span ℝ (Set.range fun k : Fin (p + 1) ↦ fun t : ℝ ↦ t ^ k.1) := rfl
theorem mem_polySubspace_iff (p : ℕ) (u : ℝ → ℝ) : u ∈ polySubspace p ↔
    u ∈ Submodule.span ℝ (Set.range fun k : Fin (p + 1) ↦ fun t : ℝ ↦ t ^ k.1) := Iff.rfl
theorem pow_mem_polySubspace (p : ℕ) (k : Fin (p + 1)) :
    (fun t : ℝ ↦ t ^ k.1) ∈ polySubspace p := Submodule.subset_span ⟨k, rfl⟩
theorem one_mem_polySubspace (p : ℕ) : (fun _ : ℝ ↦ (1 : ℝ)) ∈ polySubspace p := by
  simpa using pow_mem_polySubspace p 0
theorem id_mem_polySubspace {p : ℕ} (hp : 1 ≤ p) : (fun t : ℝ ↦ t) ∈ polySubspace p := by
  simpa using pow_mem_polySubspace p ⟨1, by omega⟩
theorem polySubspace_one_eq_span :
    polySubspace 1 = Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} := by
  rw [polySubspace_def]; congr 1; ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨k, rfl⟩; fin_cases k <;> [exact Or.inl (by ext t; simp); exact Or.inr (by ext t; simp)]
  · rintro (rfl | rfl) <;> [exact ⟨0, by ext t; simp⟩; exact ⟨1, by ext t; simp⟩]
/-- Every traditional diagonal-norm polynomial-exact FSBP operator forms a DP-SBP operator
with $D_x^+ = D_x^- = D_x$. -/
theorem remark1_traditional_sbp_isDPSBP {N p : ℕ} {x w : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (h : IsFSBPOperator (polySubspace p) x w D) :
    IsDPSBPOperator (polySubspace p) x w D D :=
  h.isDPSBPOperator

/-- Averaging the forward and backward operators of a polynomial-exact DP-SBP pair yields a
centered-difference FSBP operator $D_x = \frac{1}{2}(D_x^+ + D_x^-)$. -/
theorem remark1_dpAverage_isFSBP {N p : ℕ} {x w : Fin N → ℝ}
    {Dp Dm : Matrix (Fin N) (Fin N) ℝ} (h : IsDPSBPOperator (polySubspace p) x w Dp Dm) :
    IsFSBPOperator (polySubspace p) x w (dpAverage Dp Dm) :=
  h.isFSBPOperator_dpAverage

end DPSBPOperator

/-! ### Section 2: Grid Vectors, Diagonal Matrices, and Semi-Discrete Operators -/

section SemiDiscreteOperators
/-- First standard basis vector $e_1 = [1, 0, \dots, 0]^\top \in \mathbb{R}^N$. -/
@[expose, nolint defsWithUnderscore]
def stdBasisFirst (N : ℕ) : Fin N → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
theorem stdBasisFirst_def (N : ℕ) : stdBasisFirst N = fun i ↦ if i.1 = 0 then 1 else 0 := rfl
@[simp, grind =] theorem stdBasisFirst_apply (N : ℕ) (i : Fin N) :
    stdBasisFirst N i = if i.1 = 0 then 1 else 0 := rfl
/-- Last standard basis vector $e_N = [0, \dots, 0, 1]^\top \in \mathbb{R}^N$. -/
@[expose, nolint defsWithUnderscore]
def stdBasisLast (N : ℕ) : Fin N → ℝ := fun i ↦ if i.1 = N - 1 then 1 else 0
theorem stdBasisLast_def (N : ℕ) : stdBasisLast N = fun i ↦ if i.1 = N - 1 then 1 else 0 := rfl
@[simp, grind =] theorem stdBasisLast_apply (N : ℕ) (i : Fin N) :
    stdBasisLast N i = if i.1 = N - 1 then 1 else 0 := rfl
theorem stdBasisFirst_dotProduct {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    stdBasisFirst N ⬝ᵥ v = v ⟨0, hN⟩ := by
  simp only [dotProduct, stdBasisFirst_apply]; rw [Finset.sum_eq_single ⟨0, hN⟩
    (fun i _ hi ↦ by simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
theorem dotProduct_stdBasisFirst {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    v ⬝ᵥ stdBasisFirst N = v ⟨0, hN⟩ := by rw [dotProduct_comm, stdBasisFirst_dotProduct hN]
theorem stdBasisLast_dotProduct {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    stdBasisLast N ⬝ᵥ v = v ⟨N - 1, by omega⟩ := by
  simp only [dotProduct, stdBasisLast_apply]
  have hs : ∀ i ∈ Finset.univ, i ≠ (⟨N - 1, by omega⟩ : Fin N) →
      (if i.1 = N - 1 then (1 : ℝ) else 0) * v i = 0 := fun i _ hi ↦ by
    simp [show i.1 ≠ N - 1 from fun h ↦ hi (Fin.ext h)]
  rw [Finset.sum_eq_single ⟨N - 1, by omega⟩ hs (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
theorem dotProduct_stdBasisLast {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    v ⬝ᵥ stdBasisLast N = v ⟨N - 1, by omega⟩ := by rw [dotProduct_comm, stdBasisLast_dotProduct hN]
/-- Rank-1 boundary projector $e_1 e_1^\top \in \mathbb{R}^{N \times N}$. -/
@[expose, nolint defsWithUnderscore]
def projFirst (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.vecMulVec (stdBasisFirst N) (stdBasisFirst N)
theorem projFirst_def (N : ℕ) :
    projFirst N = Matrix.vecMulVec (stdBasisFirst N) (stdBasisFirst N) := rfl
@[simp, grind =] theorem projFirst_apply (N : ℕ) (i j : Fin N) :
    projFirst N i j = (if i.1 = 0 then 1 else 0) * (if j.1 = 0 then 1 else 0) := rfl
/-- Rank-1 boundary projector $e_N e_N^\top \in \mathbb{R}^{N \times N}$. -/
@[expose, nolint defsWithUnderscore]
def projLast (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.vecMulVec (stdBasisLast N) (stdBasisLast N)
theorem projLast_def (N : ℕ) :
    projLast N = Matrix.vecMulVec (stdBasisLast N) (stdBasisLast N) := rfl
@[simp, grind =] theorem projLast_apply (N : ℕ) (i j : Fin N) :
    projLast N i j = (if i.1 = N - 1 then 1 else 0) * (if j.1 = N - 1 then 1 else 0) := rfl
theorem projFirst_mulVec {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    projFirst N *ᵥ v = v ⟨0, hN⟩ • stdBasisFirst N := by
  ext i; simp only [projFirst_def, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ j : Fin N, stdBasisFirst N j * v j) = stdBasisFirst N ⬝ᵥ v from rfl,
    stdBasisFirst_dotProduct hN v, mul_comm]
theorem projLast_mulVec {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    projLast N *ᵥ v = v ⟨N - 1, by omega⟩ • stdBasisLast N := by
  ext i; simp only [projLast_def, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ j : Fin N, stdBasisLast N j * v j) = stdBasisLast N ⬝ᵥ v from rfl,
    stdBasisLast_dotProduct hN v, mul_comm]
theorem sbpBoundaryOp_eq_projLast_sub_projFirst {N : ℕ} (hN : 2 ≤ N) :
    sbpBoundaryOp N = projLast N - projFirst N := by
  ext i j; rw [sbpBoundaryOp_apply_of_two_le hN, Matrix.sub_apply, projLast_apply, projFirst_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi0 : i.1 = 0
    · simp [hi0, show (0 : ℕ) ≠ N - 1 by omega]
    · by_cases hiN : i.1 = N - 1 <;> simp [hi0, hiN, show N - 1 ≠ 0 by omega]
  · have hpL : (if i.1 = N - 1 then (1 : ℝ) else 0) * (if j.1 = N - 1 then 1 else 0) = 0 := by
      split_ifs <;>
        first | exact absurd (Fin.ext (by omega)) hij | exact mul_zero _ | exact zero_mul _
    have hpF : (if i.1 = 0 then (1 : ℝ) else 0) * (if j.1 = 0 then 1 else 0) = 0 := by
      split_ifs <;>
        first | exact absurd (Fin.ext (by omega)) hij | exact mul_zero _ | exact zero_mul _
    simp [hij, hpL, hpF]
/-- Diagonal matrix of entrywise squares $\mathrm{diag}(v_0^2, \dots, v_{N-1}^2)$. -/
@[expose, nolint defsWithUnderscore]
def diagSq {N : ℕ} (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ v i ^ 2
theorem diagSq_def {N : ℕ} (v : Fin N → ℝ) : diagSq v = Matrix.diagonal (fun i ↦ v i ^ 2) := rfl
@[simp, grind =] theorem diagSq_apply {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) :
    diagSq v i j = if i = j then v i ^ 2 else 0 := by simp [diagSq, Matrix.diagonal_apply]
theorem diagSq_mulVec {N : ℕ} (v u : Fin N → ℝ) :
    diagSq v *ᵥ u = fun i ↦ v i ^ 2 * u i := by ext i; rw [diagSq_def, Matrix.mulVec_diagonal]
/-- Diagonal matrix of entrywise reciprocals $\mathrm{diag}(v_0^{-1}, \dots, v_{N-1}^{-1})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def diagInv {N : ℕ} (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ (v i)⁻¹
theorem diagInv_def {N : ℕ} (v : Fin N → ℝ) : diagInv v = Matrix.diagonal (fun i ↦ (v i)⁻¹) := rfl
@[simp, grind =] theorem diagInv_apply {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) :
    diagInv v i j = if i = j then (v i)⁻¹ else 0 := by simp [diagInv, Matrix.diagonal_apply]
theorem diagInv_mulVec {N : ℕ} (v u : Fin N → ℝ) :
    diagInv v *ᵥ u = fun i ↦ (v i)⁻¹ * u i := by ext i; rw [diagInv_def, Matrix.mulVec_diagonal]
/-- Diagonal matrix of entrywise inverse squares $\mathrm{diag}(v_0^{-2}, \dots, v_{N-1}^{-2})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def diagInvSq {N : ℕ} (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ (v i ^ 2)⁻¹
theorem diagInvSq_def {N : ℕ} (v : Fin N → ℝ) :
    diagInvSq v = Matrix.diagonal (fun i ↦ (v i ^ 2)⁻¹) := rfl
@[simp, grind =] theorem diagInvSq_apply {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) :
    diagInvSq v i j = if i = j then (v i ^ 2)⁻¹ else 0 := by simp [diagInvSq, Matrix.diagonal_apply]
theorem diagInvSq_mulVec {N : ℕ} (v u : Fin N → ℝ) :
    diagInvSq v *ᵥ u = fun i ↦ (v i ^ 2)⁻¹ * u i := by
  ext i; rw [diagInvSq_def, Matrix.mulVec_diagonal]
theorem diagInv_mulVec_diagSq {N : ℕ} {c : Fin N → ℝ} (hc : ∀ i, c i ≠ 0) (v : Fin N → ℝ) :
    diagInv c *ᵥ (diagSq c *ᵥ v) = Matrix.diagonal c *ᵥ v := by
  ext i; rw [diagInv_mulVec, diagSq_mulVec, Matrix.mulVec_diagonal]; field_simp [hc i]
theorem diagInvSq_mulVec_diagSq {N : ℕ} {c : Fin N → ℝ} (hc : ∀ i, c i ≠ 0) (v : Fin N → ℝ) :
    diagInvSq c *ᵥ (diagSq c *ᵥ v) = v := by
  ext i; rw [diagInvSq_mulVec, diagSq_mulVec]; field_simp [hc i]
theorem diagSq_mulVec_diagInvSq {N : ℕ} {c : Fin N → ℝ} (hc : ∀ i, c i ≠ 0) (v : Fin N → ℝ) :
    diagSq c *ᵥ (diagInvSq c *ᵥ v) = v := by
  ext i; rw [diagSq_mulVec, diagInvSq_mulVec]; field_simp [hc i]
theorem diagInv_mul_diagonal {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, w i ≠ 0) :
    diagInv w * Matrix.diagonal w = 1 := by
  ext i j; rw [diagInv_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij, hw]
theorem diagonal_mul_diagInv {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal w * diagInv w = 1 := by
  ext i j; rw [diagInv_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij, hw]
/-- Symmetric semi-discrete second spatial derivative operator
$\widetilde{D}_{xx} = -H_x^{-1} (D_x^-)^\top H_x D_x^-$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteDxx {N : ℕ} (w : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(diagInv w * Dmᵀ * Matrix.diagonal w * Dm)
theorem semiDiscreteDxx_def {N : ℕ} (w : Fin N → ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ) :
    semiDiscreteDxx w Dm = -(diagInv w * Dmᵀ * Matrix.diagonal w * Dm) := rfl
@[simp, grind =] theorem semiDiscreteDxx_apply {N : ℕ} (w : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    semiDiscreteDxx w Dm i j = -((diagInv w * Dmᵀ * Matrix.diagonal w * Dm) i j) := rfl
theorem semiDiscreteDxx_mulVec {N : ℕ} (w : Fin N → ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) : semiDiscreteDxx w Dm *ᵥ v =
      -(diagInv w *ᵥ (Dmᵀ *ᵥ (Matrix.diagonal w *ᵥ (Dm *ᵥ v)))) := by
  rw [semiDiscreteDxx_def, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
/-- Boundary damping matrix
$B = H_x^{-1}\mathbf{c}^2\left(\frac{\beta_R}{\alpha_R} e_N e_N^\top -
\frac{\beta_L}{\alpha_L} e_1 e_1^\top\right)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteB {N : ℕ} (w c : Fin N → ℝ) (αL βL αR βR : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  diagInv w * diagSq c * ((βR / αR) • projLast N - (βL / αL) • projFirst N)
theorem semiDiscreteB_def {N : ℕ} (w c : Fin N → ℝ) (αL βL αR βR : ℝ) :
    semiDiscreteB w c αL βL αR βR =
      diagInv w * diagSq c * ((βR / αR) • projLast N - (βL / αL) • projFirst N) := rfl
@[simp, grind =] theorem semiDiscreteB_apply {N : ℕ} (w c : Fin N → ℝ) (αL βL αR βR : ℝ)
    (i j : Fin N) : semiDiscreteB w c αL βL αR βR i j =
      (diagInv w * diagSq c * ((βR / αR) • projLast N - (βL / αL) • projFirst N)) i j := rfl
/-- Effective source vector in the compact semi-discrete wave system:
$\widetilde{\mathbf{S}}(t) = \mathbf{S}(t) - H_x^{-1}\mathbf{c}^2
(\alpha_L^{-1} b_L(t) e_1 - \alpha_R^{-1} b_R(t) e_N)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteTildeS {N : ℕ} (w c : Fin N → ℝ) (αL αR : ℝ)
    (S : ℝ → Fin N → ℝ) (bL bR : ℝ → ℝ) (t : ℝ) : Fin N → ℝ :=
  S t - diagInv w *ᵥ (diagSq c *ᵥ
    ((αL⁻¹ * bL t) • stdBasisFirst N - (αR⁻¹ * bR t) • stdBasisLast N))
theorem semiDiscreteTildeS_def {N : ℕ} (w c : Fin N → ℝ) (αL αR : ℝ) (S : ℝ → Fin N → ℝ)
    (bL bR : ℝ → ℝ) (t : ℝ) : semiDiscreteTildeS w c αL αR S bL bR t = S t - diagInv w *ᵥ
      (diagSq c *ᵥ ((αL⁻¹ * bL t) • stdBasisFirst N - (αR⁻¹ * bR t) • stdBasisLast N)) := rfl
@[simp, grind =] theorem semiDiscreteTildeS_apply {N : ℕ} (w c : Fin N → ℝ) (αL αR : ℝ)
    (S : ℝ → Fin N → ℝ) (bL bR : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    semiDiscreteTildeS w c αL αR S bL bR t i = S t i - (diagInv w *ᵥ (diagSq c *ᵥ
      ((αL⁻¹ * bL t) • stdBasisFirst N - (αR⁻¹ * bR t) • stdBasisLast N))) i := rfl
theorem semiDiscreteTildeS_homog {N : ℕ} (w c : Fin N → ℝ) (αL αR : ℝ) (S : ℝ → Fin N → ℝ)
    (t : ℝ) : semiDiscreteTildeS w c αL αR S (fun _ ↦ 0) (fun _ ↦ 0) t = S t := by
  simp [semiDiscreteTildeS_def]
/-- Right-hand side of the semi-discrete forward wave equation with SAT boundary penalties. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteRHS {N : ℕ} (w c : Fin N → ℝ) (Dm Dp : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR τL τR : ℝ) (S : ℝ → Fin N → ℝ) (bL bR : ℝ → ℝ) (u : ℝ → Fin N → ℝ) (t : ℝ) :
    Fin N → ℝ :=
  diagSq c *ᵥ (Dp *ᵥ (Dm *ᵥ u t)) + S t + τL • (diagSq c *ᵥ (diagInv w *ᵥ (projFirst N *ᵥ
      (Dm *ᵥ u t + (βL / αL) • deriv u t - (αL⁻¹ * bL t) • stdBasisFirst N)))) +
    τR • (diagSq c *ᵥ (diagInv w *ᵥ (projLast N *ᵥ
      (Dm *ᵥ u t + (βR / αR) • deriv u t - (αR⁻¹ * bR t) • stdBasisLast N))))
theorem semiDiscreteRHS_def {N : ℕ} (w c : Fin N → ℝ) (Dm Dp : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR τL τR : ℝ) (S : ℝ → Fin N → ℝ) (bL bR : ℝ → ℝ) (u : ℝ → Fin N → ℝ) (t : ℝ) :
    semiDiscreteRHS w c Dm Dp αL βL αR βR τL τR S bL bR u t =
      diagSq c *ᵥ (Dp *ᵥ (Dm *ᵥ u t)) + S t + τL • (diagSq c *ᵥ (diagInv w *ᵥ (projFirst N *ᵥ
        (Dm *ᵥ u t + (βL / αL) • deriv u t - (αL⁻¹ * bL t) • stdBasisFirst N)))) +
      τR • (diagSq c *ᵥ (diagInv w *ᵥ (projLast N *ᵥ
        (Dm *ᵥ u t + (βR / αR) • deriv u t - (αR⁻¹ * bR t) • stdBasisLast N)))) := rfl
@[simp, grind =] theorem semiDiscreteRHS_apply {N : ℕ} (w c : Fin N → ℝ)
    (Dm Dp : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR τL τR : ℝ) (S : ℝ → Fin N → ℝ)
    (bL bR : ℝ → ℝ) (u : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    semiDiscreteRHS w c Dm Dp αL βL αR βR τL τR S bL bR u t i =
      (diagSq c *ᵥ (Dp *ᵥ (Dm *ᵥ u t)) + S t + τL • (diagSq c *ᵥ (diagInv w *ᵥ (projFirst N *ᵥ
        (Dm *ᵥ u t + (βL / αL) • deriv u t - (αL⁻¹ * bL t) • stdBasisFirst N)))) +
      τR • (diagSq c *ᵥ (diagInv w *ᵥ (projLast N *ᵥ
        (Dm *ᵥ u t + (βR / αR) • deriv u t - (αR⁻¹ * bR t) • stdBasisLast N))))) i := rfl
/-- Solution predicate for the semi-discrete forward wave system with SAT boundary penalties and
initial data $u(0) = f$, $u'(0) = g$ on $[0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsSemiDiscreteForwardSol {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ) (Dm Dp : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR τL τR : ℝ) (S : ℝ → Fin N → ℝ) (bL bR : ℝ → ℝ) (f g : Fin N → ℝ)
    (u : ℝ → Fin N → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) ∧
  (∀ t ∈ Set.Icc 0 T, deriv (deriv u) t + diagSq σ *ᵥ deriv u t =
    semiDiscreteRHS w c Dm Dp αL βL αR βR τL τR S bL bR u t) ∧ u 0 = f ∧ deriv u 0 = g
theorem isSemiDiscreteForwardSol_def {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ)
    (Dm Dp : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR τL τR : ℝ) (S : ℝ → Fin N → ℝ) (bL bR : ℝ → ℝ)
    (f g : Fin N → ℝ) (u : ℝ → Fin N → ℝ) :
    IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR τL τR S bL bR f g u =
      ((∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) ∧
      (∀ t ∈ Set.Icc 0 T, deriv (deriv u) t + diagSq σ *ᵥ deriv u t =
        semiDiscreteRHS w c Dm Dp αL βL αR βR τL τR S bL bR u t) ∧ u 0 = f ∧ deriv u 0 = g) := rfl
@[simp, grind =] theorem isSemiDiscreteForwardSol_iff {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ)
    (Dm Dp : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR τL τR : ℝ) (S : ℝ → Fin N → ℝ) (bL bR : ℝ → ℝ)
    (f g : Fin N → ℝ) (u : ℝ → Fin N → ℝ) :
    IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR τL τR S bL bR f g u ↔
      ((∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) ∧
      (∀ t ∈ Set.Icc 0 T, deriv (deriv u) t + diagSq σ *ᵥ deriv u t =
        semiDiscreteRHS w c Dm Dp αL βL αR βR τL τR S bL bR u t) ∧
      u 0 = f ∧ deriv u 0 = g) := Iff.rfl
/-- Solution predicate for the compact semi-discrete wave system
$u'' + (\sigma^2 + B)u' = c^2 \widetilde{D}_{xx} u + \widetilde{S}(t)$ on $[0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsSemiDiscreteCompactSol {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (tildeS : ℝ → Fin N → ℝ) (f g : Fin N → ℝ) (u : ℝ → Fin N → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) ∧
  (∀ t ∈ Set.Icc 0 T, deriv (deriv u) t + (diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ deriv u t =
    diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ u t) + tildeS t) ∧ u 0 = f ∧ deriv u 0 = g
theorem isSemiDiscreteCompactSol_def {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR : ℝ) (tildeS : ℝ → Fin N → ℝ)
    (f g : Fin N → ℝ) (u : ℝ → Fin N → ℝ) :
    IsSemiDiscreteCompactSol T w c σ Dm αL βL αR βR tildeS f g u =
      ((∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) ∧
      (∀ t ∈ Set.Icc 0 T, deriv (deriv u) t +
          (diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ deriv u t =
        diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ u t) + tildeS t) ∧ u 0 = f ∧ deriv u 0 = g) := rfl
@[simp, grind =] theorem isSemiDiscreteCompactSol_iff {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR : ℝ) (tildeS : ℝ → Fin N → ℝ)
    (f g : Fin N → ℝ) (u : ℝ → Fin N → ℝ) :
    IsSemiDiscreteCompactSol T w c σ Dm αL βL αR βR tildeS f g u ↔
      ((∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) ∧
      (∀ t ∈ Set.Icc 0 T, deriv (deriv u) t +
          (diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ deriv u t =
        diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ u t) + tildeS t) ∧
      u 0 = f ∧ deriv u 0 = g) := Iff.rfl
private theorem diagSq_mul_diagInv_comm {N : ℕ} (c w : Fin N → ℝ) :
    diagSq c * diagInv w = diagInv w * diagSq c := by
  ext i j; rw [diagSq_def, diagInv_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j <;> simp [hij, mul_comm]
private theorem diagSq_mulVec_diagInv {N : ℕ} (c w v : Fin N → ℝ) :
    diagSq c *ᵥ (diagInv w *ᵥ v) = diagInv w *ᵥ (diagSq c *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, diagSq_mul_diagInv_comm, ← Matrix.mulVec_mulVec]
private theorem semiDiscreteRHS_add_B_eq {N p : ℕ} (hN : 2 ≤ N) {x w : Fin N → ℝ} (c : Fin N → ℝ)
    {Dm Dp : Matrix (Fin N) (Fin N) ℝ} (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm)
    (αL βL αR βR : ℝ) (S : ℝ → Fin N → ℝ) (bL bR : ℝ → ℝ) (u : ℝ → Fin N → ℝ) (t : ℝ) :
    semiDiscreteRHS w c Dm Dp αL βL αR βR 1 (-1) S bL bR u t +
        semiDiscreteB w c αL βL αR βR *ᵥ deriv u t =
      diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ u t) + semiDiscreteTildeS w c αL αR S bL bR t := by
  have hpos : 0 < N := by omega
  have hw : ∀ i, w i ≠ 0 := fun i ↦ (hdp.weight_pos i).ne'
  have hsbp : Dp + diagInv w * projFirst N - diagInv w * projLast N =
      -(diagInv w * Dmᵀ * Matrix.diagonal w) := by
    have hmat := hdp.sbp_eq
    rw [stiffnessMatrix_def, stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
      sbpBoundaryOp_eq_projLast_sub_projFirst hN] at hmat
    have hmul := congrArg (diagInv w * ·) hmat
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, diagInv_mul_diagonal hw, Matrix.one_mul,
      Matrix.mul_sub] at hmul
    rw [show Dp = diagInv w * projLast N - diagInv w * projFirst N -
      diagInv w * Dmᵀ * Matrix.diagonal w from by rw [← hmul]; abel]; abel
  have h1 : diagSq c *ᵥ (Dp *ᵥ (Dm *ᵥ u t)) +
        diagSq c *ᵥ (diagInv w *ᵥ (projFirst N *ᵥ (Dm *ᵥ u t))) -
        diagSq c *ᵥ (diagInv w *ᵥ (projLast N *ᵥ (Dm *ᵥ u t))) =
      diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ u t) := by
    have hv := congrArg (fun M ↦ diagSq c *ᵥ (M *ᵥ (Dm *ᵥ u t))) hsbp
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.mulVec_neg] at hv
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at hv
    rw [semiDiscreteDxx_def]
    simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact hv
  have h2 : diagSq c *ᵥ (diagInv w *ᵥ (projFirst N *ᵥ ((βL / αL) • deriv u t))) -
        diagSq c *ᵥ (diagInv w *ᵥ (projLast N *ᵥ ((βR / αR) • deriv u t))) +
        semiDiscreteB w c αL βL αR βR *ᵥ deriv u t = 0 := by
    rw [semiDiscreteB_def, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, diagSq_mulVec_diagInv, diagSq_mulVec_diagInv]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
  have h3 : -(diagSq c *ᵥ (diagInv w *ᵥ (projFirst N *ᵥ ((αL⁻¹ * bL t) • stdBasisFirst N)))) -
        (-(diagSq c *ᵥ (diagInv w *ᵥ (projLast N *ᵥ ((αR⁻¹ * bR t) • stdBasisLast N))))) =
      -(diagInv w *ᵥ (diagSq c *ᵥ
        ((αL⁻¹ * bL t) • stdBasisFirst N - (αR⁻¹ * bR t) • stdBasisLast N))) := by
    have hp1 : projFirst N *ᵥ ((αL⁻¹ * bL t) • stdBasisFirst N) =
        (αL⁻¹ * bL t) • stdBasisFirst N := by
      rw [Matrix.mulVec_smul, projFirst_mulVec hpos]; simp [stdBasisFirst_apply]
    have hp2 : projLast N *ᵥ ((αR⁻¹ * bR t) • stdBasisLast N) =
        (αR⁻¹ * bR t) • stdBasisLast N := by
      rw [Matrix.mulVec_smul, projLast_mulVec hpos]; simp [stdBasisLast_apply]
    rw [hp1, hp2, diagSq_mulVec_diagInv, diagSq_mulVec_diagInv, Matrix.mulVec_sub,
      Matrix.mulVec_sub]; abel
  rw [semiDiscreteRHS_def, semiDiscreteTildeS_def]
  simp only [one_smul, neg_smul, Matrix.mulVec_add, Matrix.mulVec_sub]
  have hre : ∀ a1 a2 a3 b1 b2 c1 c2 S0 Bd : Fin N → ℝ,
      a1 + S0 + (a2 + b1 - c1) + -(a3 + b2 - c2) + Bd =
        (a1 + a2 - a3) + (b1 - b2 + Bd) + (S0 + (-c1 - -c2)) := fun _ _ _ _ _ _ _ _ _ ↦ by abel
  rw [hre, h1, h2, h3, Matrix.mulVec_sub (diagSq c), Matrix.mulVec_sub (diagInv w)]; abel

/-- Equivalence between the penalty form of the semi-discrete forward problem with
$\tau_L = 1, \tau_R = -1$ and the compact form with effective forcing `semiDiscreteTildeS`. -/
theorem semiDiscreteForward_iff_compact {N p : ℕ} {T : ℝ} (hN : 2 ≤ N) {x w c σ : Fin N → ℝ}
    {Dm Dp : Matrix (Fin N) (Fin N) ℝ} (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm)
    {αL βL αR βR : ℝ} (_hαL : αL ≠ 0) (_hαR : αR ≠ 0) {S : ℝ → Fin N → ℝ} {bL bR : ℝ → ℝ}
    {f g : Fin N → ℝ} {u : ℝ → Fin N → ℝ} :
    IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR 1 (-1) S bL bR f g u ↔
      IsSemiDiscreteCompactSol T w c σ Dm αL βL αR βR
        (semiDiscreteTildeS w c αL αR S bL bR) f g u := by
  simp only [isSemiDiscreteForwardSol_iff, isSemiDiscreteCompactSol_iff]
  refine and_congr_right fun _ ↦ and_congr (forall₂_congr fun t _ ↦ ?_) Iff.rfl
  have heq := semiDiscreteRHS_add_B_eq hN c hdp αL βL αR βR S bL bR u t; rw [Matrix.add_mulVec]
  constructor <;> intro h
  · rw [← heq, ← h]; abel
  · exact add_right_cancel (by rw [heq, ← h]; abel)
end SemiDiscreteOperators

/-! ### Section 3: Semi-Discrete Forward Energy Estimates -/

section ForwardEnergy

/-- Semi-discrete wave energy
$\mathcal{E}(t) = \frac{1}{2}(\|\mathbf{c}^{-1} \mathbf{u}'(t)\|_{H_x}^2 +
\|D_x^- \mathbf{u}(t)\|_{H_x}^2)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteEnergy {N : ℕ} (w c : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (u : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (weightedNormSq w (diagInv c *ᵥ deriv u t) + weightedNormSq w (Dm *ᵥ u t))
theorem semiDiscreteEnergy_def {N : ℕ} (w c : Fin N → ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → Fin N → ℝ) (t : ℝ) : semiDiscreteEnergy w c Dm u t = (1 / 2 : ℝ) *
      (weightedNormSq w (diagInv c *ᵥ deriv u t) + weightedNormSq w (Dm *ᵥ u t)) := rfl
@[simp, grind =] theorem semiDiscreteEnergy_apply {N : ℕ} (w c : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (u : ℝ → Fin N → ℝ) (t : ℝ) :
    semiDiscreteEnergy w c Dm u t = (1 / 2 : ℝ) *
      (weightedNormSq w (diagInv c *ᵥ deriv u t) + weightedNormSq w (Dm *ᵥ u t)) := rfl
theorem semiDiscreteEnergy_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (c : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (u : ℝ → Fin N → ℝ) (t : ℝ) :
    0 ≤ semiDiscreteEnergy w c Dm u t :=
  mul_nonneg (by positivity) (add_nonneg (weightedNormSq_nonneg hw _) (weightedNormSq_nonneg hw _))
theorem semiDiscreteEnergy_continuousOn {N : ℕ} {T : ℝ} (w c : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) {u : ℝ → Fin N → ℝ}
    (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) :
    ContinuousOn (semiDiscreteEnergy w c Dm u) (Set.Icc 0 T) := by
  have hcu : ContinuousOn u (Set.Icc 0 T) := fun t h ↦ (hdiff t h).1.continuousAt.continuousWithinAt
  have hcv : ContinuousOn (deriv u) (Set.Icc 0 T) :=
    fun t h ↦ (hdiff t h).2.continuousAt.continuousWithinAt
  change ContinuousOn (fun t ↦ (1 / 2 : ℝ) *
    (weightedNormSq w (diagInv c *ᵥ deriv u t) + weightedNormSq w (Dm *ᵥ u t))) (Set.Icc 0 T)
  exact continuousOn_const.mul ((continuousOn_weightedNormSq w
    (continuousOn_mulVec (diagInv c) hcv)).add
    (continuousOn_weightedNormSq w (continuousOn_mulVec Dm hcu)))
/-- Semi-discrete boundary energy flux term $\mathrm{BT}_h(t)$ for $N > 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteBT (N : ℕ) (αL βL αR βR : ℝ)
    (u : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  if hN : 0 < N then
    (βR / αR) * (deriv u t ⟨N - 1, by omega⟩) ^ 2 - (βL / αL) * (deriv u t ⟨0, hN⟩) ^ 2
  else 0
theorem semiDiscreteBT_def (N : ℕ) (αL βL αR βR : ℝ) (u : ℝ → Fin N → ℝ) (t : ℝ) :
    semiDiscreteBT N αL βL αR βR u t = if hN : 0 < N then
      (βR / αR) * (deriv u t ⟨N - 1, by omega⟩) ^ 2 - (βL / αL) * (deriv u t ⟨0, hN⟩) ^ 2
    else 0 := rfl
@[simp, grind =] theorem semiDiscreteBT_of_pos {N : ℕ} (hN : 0 < N) (αL βL αR βR : ℝ)
    (u : ℝ → Fin N → ℝ) (t : ℝ) : semiDiscreteBT N αL βL αR βR u t =
      (βR / αR) * (deriv u t ⟨N - 1, by omega⟩) ^ 2 - (βL / αL) * (deriv u t ⟨0, hN⟩) ^ 2 := by
  simp [semiDiscreteBT, hN]
theorem semiDiscreteBT_nonneg {N : ℕ} (hN : 0 < N) {αL βL αR βR : ℝ}
    (hαL : αL ≠ 0) (hαR : αR ≠ 0) (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR)
    (u : ℝ → Fin N → ℝ) (t : ℝ) : 0 ≤ semiDiscreteBT N αL βL αR βR u t := by
  rw [semiDiscreteBT_of_pos hN]
  have h1 : 0 ≤ βR / αR := by
    rw [show βR / αR = (αR * βR) / αR ^ 2 by field_simp]; exact div_nonneg hR (sq_nonneg _)
  have h2 : βL / αL ≤ 0 := by
    rw [show βL / αL = (αL * βL) / αL ^ 2 by field_simp]
    exact div_nonpos_of_nonpos_of_nonneg hL (sq_nonneg _)
  nlinarith [sq_nonneg (deriv u t ⟨N - 1, by omega⟩), sq_nonneg (deriv u t ⟨0, hN⟩)]
theorem semiDiscreteBT_continuousOn {N : ℕ} {T : ℝ} (hN : 0 < N) (αL βL αR βR : ℝ)
    {u : ℝ → Fin N → ℝ} (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (deriv u) t) :
    ContinuousOn (semiDiscreteBT N αL βL αR βR u) (Set.Icc 0 T) := by
  have hcv : ContinuousOn (deriv u) (Set.Icc 0 T) :=
    fun t h ↦ (hdiff t h).continuousAt.continuousWithinAt
  have h0 : ContinuousOn (fun t ↦ deriv u t ⟨0, hN⟩) (Set.Icc 0 T) := by
    simpa [Function.comp_def] using (continuous_apply ⟨0, hN⟩).comp_continuousOn hcv
  have h1 : ContinuousOn (fun t ↦ deriv u t ⟨N - 1, by omega⟩) (Set.Icc 0 T) := by
    simpa [Function.comp_def] using (continuous_apply ⟨N - 1, by omega⟩).comp_continuousOn hcv
  exact ((continuousOn_const.mul (h1.pow 2)).sub (continuousOn_const.mul (h0.pow 2))).congr
    fun t _ ↦ semiDiscreteBT_of_pos hN αL βL αR βR u t
private theorem weightedInner_diagInvSq_right {N : ℕ} (w c a b : Fin N → ℝ) :
    weightedInner w a (diagInvSq c *ᵥ b) = weightedInner w (diagInv c *ᵥ a) (diagInv c *ᵥ b) := by
  simp only [weightedInner_def, diagInvSq_mulVec, diagInv_mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Exact time derivative identity for `semiDiscreteEnergy` along a solution of the
semi-discrete forward system with penalty parameters $\tau_L = 1, \tau_R = -1$. -/
theorem semiDiscrete_energy_deriv_eq {N p : ℕ} (hN : 2 ≤ N) {x w c σ : Fin N → ℝ}
    {Dm Dp : Matrix (Fin N) (Fin N) ℝ} (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm)
    (hc : ∀ i, c i ≠ 0) {αL βL αR βR : ℝ} (_hαL : αL ≠ 0) (_hαR : αR ≠ 0) {S : ℝ → Fin N → ℝ}
    {bL bR : ℝ → ℝ} {u : ℝ → Fin N → ℝ} {t : ℝ} (hdu : DifferentiableAt ℝ u t)
    (hddu : DifferentiableAt ℝ (deriv u) t)
    (hode : deriv (deriv u) t + diagSq σ *ᵥ deriv u t =
      semiDiscreteRHS w c Dm Dp αL βL αR βR 1 (-1) S bL bR u t) :
    HasDerivAt (semiDiscreteEnergy w c Dm u)
      (-(weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u t)) +
          semiDiscreteBT N αL βL αR βR u t) - αL⁻¹ * deriv u t ⟨0, by omega⟩ * bL t +
        αR⁻¹ * deriv u t ⟨N - 1, by omega⟩ * bR t +
        weightedInner w (S t) (diagInvSq c *ᵥ deriv u t)) t := by
  have hpos : 0 < N := by omega
  have hw : ∀ i, w i ≠ 0 := fun i ↦ (hdp.weight_pos i).ne'
  have hdE : HasDerivAt (semiDiscreteEnergy w c Dm u) (weightedInner w (diagInv c *ᵥ deriv u t)
      (diagInv c *ᵥ deriv (deriv u) t) + weightedInner w (Dm *ᵥ u t) (Dm *ᵥ deriv u t)) t :=
    (((hasDerivAt_weightedNormSq w (hasDerivAt_mulVec (diagInv c) hddu.hasDerivAt)).add
      (hasDerivAt_weightedNormSq w (hasDerivAt_mulVec Dm hdu.hasDerivAt))).const_mul
        (1 / 2 : ℝ)).congr_deriv (by ring)
  have hinv : ∀ a b : Fin N → ℝ,
      weightedInner w (diagInv c *ᵥ a) (diagInv c *ᵥ b) = weightedInner w (diagInvSq c *ᵥ a) b :=
    fun a b ↦ by rw [weightedInner_symm, ← weightedInner_diagInvSq_right, weightedInner_symm]
  have hddu_eq : deriv (deriv u) t = -(diagSq σ *ᵥ deriv u t) +
      semiDiscreteRHS w c Dm Dp αL βL αR βR 1 (-1) S bL bR u t := by rw [← hode]; abel
  have hterm_sigma : weightedInner w (diagInvSq c *ᵥ deriv u t) (-(diagSq σ *ᵥ deriv u t)) =
      -weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u t)) := by
    rw [weightedInner_neg_right, weightedNormSq_def]; congr 1
    simp only [weightedInner_def, diagInvSq_mulVec, diagSq_mulVec, diagInv_mulVec,
      Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_dp : weightedInner w (diagInvSq c *ᵥ deriv u t) (diagSq c *ᵥ (Dp *ᵥ (Dm *ᵥ u t))) =
      weightedInner w (Dp *ᵥ (Dm *ᵥ u t)) (deriv u t) := by
    rw [weightedInner_symm]; simp only [weightedInner_def, diagInvSq_mulVec, diagSq_mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hc i]
  have hpen : ∀ v : Fin N → ℝ,
      weightedInner w (diagInvSq c *ᵥ deriv u t) (diagSq c *ᵥ (diagInv w *ᵥ v)) =
        deriv u t ⬝ᵥ v := fun v ↦ by
    simp only [weightedInner_def, dotProduct, diagInvSq_mulVec, diagSq_mulVec, diagInv_mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hc i, hw i]
  have hvL : deriv u t ⬝ᵥ (projFirst N *ᵥ (Dm *ᵥ u t + (βL / αL) • deriv u t -
      (αL⁻¹ * bL t) • stdBasisFirst N)) = deriv u t ⟨0, hpos⟩ * ((Dm *ᵥ u t) ⟨0, hpos⟩ +
      (βL / αL) * deriv u t ⟨0, hpos⟩ - αL⁻¹ * bL t) := by
    rw [projFirst_mulVec hpos, dotProduct_smul, dotProduct_stdBasisFirst hpos]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisFirst_apply,
      ↓reduceIte, mul_one]; ring
  have hvR : deriv u t ⬝ᵥ (projLast N *ᵥ (Dm *ᵥ u t + (βR / αR) • deriv u t -
      (αR⁻¹ * bR t) • stdBasisLast N)) = deriv u t ⟨N - 1, by omega⟩ *
      ((Dm *ᵥ u t) ⟨N - 1, by omega⟩ + (βR / αR) * deriv u t ⟨N - 1, by omega⟩ -
        αR⁻¹ * bR t) := by
    rw [projLast_mulVec hpos, dotProduct_smul, dotProduct_stdBasisLast hpos]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisLast_apply,
      ↓reduceIte, mul_one]; ring
  have hibp := hdp.discrete_ibp_endpoints hpos (Dm *ᵥ u t) (deriv u t)
  refine hdE.congr_deriv ?_; rw [hinv, hddu_eq, semiDiscreteRHS_def]
  simp only [one_smul, neg_smul, weightedInner_add_right, weightedInner_neg_right, hterm_sigma,
    hterm_dp, weightedInner_symm w (diagInvSq c *ᵥ deriv u t) (S t), hpen, hvL, hvR,
    semiDiscreteBT_of_pos hpos]; linarith
private theorem semiDiscrete_homog_energy_deriv {N p : ℕ} {T : ℝ} (hN : 2 ≤ N)
    {x w c σ : Fin N → ℝ} {Dm Dp : Matrix (Fin N) (Fin N) ℝ}
    (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm) (hc : ∀ i, c i ≠ 0)
    {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0) {S : ℝ → Fin N → ℝ} {f g : Fin N → ℝ}
    {u : ℝ → Fin N → ℝ}
    (hsol : IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR 1 (-1)
      S (fun _ ↦ 0) (fun _ ↦ 0) f g u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (semiDiscreteEnergy w c Dm u)
      (-(weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u t)) +
          semiDiscreteBT N αL βL αR βR u t) +
        weightedInner w (S t) (diagInvSq c *ᵥ deriv u t)) t := by
  simpa only [mul_zero, sub_zero, add_zero] using
    semiDiscrete_energy_deriv_eq hN hdp hc hαL hαR (hsol.1 t ht).1 (hsol.1 t ht).2
      (hsol.2.1 t ht)
private theorem continuousOn_homog_energy_deriv {N : ℕ} {T : ℝ} (hN : 0 < N)
    {w c σ : Fin N → ℝ} (αL βL αR βR : ℝ)
    {S : ℝ → Fin N → ℝ} (hS : ContinuousOn S (Set.Icc 0 T)) {u : ℝ → Fin N → ℝ}
    (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t) :
    ContinuousOn (fun s ↦ -(weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
        semiDiscreteBT N αL βL αR βR u s) +
        weightedInner w (S s) (diagInvSq c *ᵥ deriv u s)) (Set.Icc 0 T) := by
  have hcv : ContinuousOn (deriv u) (Set.Icc 0 T) :=
    fun s hs ↦ (hdiff s hs).2.continuousAt.continuousWithinAt
  exact (((continuousOn_weightedNormSq w (continuousOn_mulVec (diagInv c)
    (continuousOn_mulVec (Matrix.diagonal σ) hcv))).add
    (semiDiscreteBT_continuousOn hN αL βL αR βR fun s hs ↦ (hdiff s hs).2)).neg).add
    (continuousOn_weightedInner w hS (continuousOn_mulVec (diagInvSq c) hcv))
/-- Energy conservation / dissipation equality and stability bound for the homogeneous
semi-discrete forward wave equation with penalty parameters $\tau_L = 1, \tau_R = -1$. -/
theorem semiDiscrete_energy_conservation {N p : ℕ} {T : ℝ} (hN : 2 ≤ N) {x w c σ : Fin N → ℝ}
    {Dm Dp : Matrix (Fin N) (Fin N) ℝ} (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm)
    (hc : ∀ i, c i ≠ 0) {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0) (hL : αL * βL ≤ 0)
    (hR : 0 ≤ αR * βR) {f g : Fin N → ℝ} {u : ℝ → Fin N → ℝ}
    (hsol : IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR 1 (-1)
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) f g u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    semiDiscreteEnergy w c Dm u t + ∫ s in (0 : ℝ)..t,
        (weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
          semiDiscreteBT N αL βL αR βR u s) = semiDiscreteEnergy w c Dm u 0 ∧
      semiDiscreteEnergy w c Dm u t ≤ semiDiscreteEnergy w c Dm u 0 := by
  have hpos : 0 < N := by omega
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hdp.weight_pos i).le
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (semiDiscreteEnergy w c Dm u)
      (-(weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
        semiDiscreteBT N αL βL αR βR u s)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.1] at hs
    have hd := semiDiscrete_homog_energy_deriv hN hdp hc hαL hαR hsol (hsub hs)
    rwa [show (fun _ : Fin N ↦ (0 : ℝ)) = 0 from rfl, weightedInner_zero_left, add_zero] at hd
  have hcont' : ContinuousOn (fun s ↦ -(weightedNormSq w (diagInv c *ᵥ
      (Matrix.diagonal σ *ᵥ deriv u s)) + semiDiscreteBT N αL βL αR βR u s)) (Set.Icc 0 t) := by
    simpa only [show (fun _ : Fin N ↦ (0 : ℝ)) = 0 from rfl, weightedInner_zero_left, add_zero]
      using (continuousOn_homog_energy_deriv (w := w) (c := c) (σ := σ) hpos αL βL αR βR
      (S := fun _ _ ↦ 0) continuousOn_const hsol.1).mono hsub
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hcont'.integrableOn_Icc)
  rw [intervalIntegral.integral_neg] at hint
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (weightedNormSq w (diagInv c *ᵥ
      (Matrix.diagonal σ *ᵥ deriv u s)) + semiDiscreteBT N αL βL αR βR u s) :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ add_nonneg (weightedNormSq_nonneg hw0 _)
      (semiDiscreteBT_nonneg hpos hαL hαR hL hR u s)
  exact ⟨by linarith, by linarith⟩
/-- Energy bound for the damped semi-discrete forward wave equation ($\sigma_i \neq 0$ for all $i$)
with homogeneous boundary data and source term $\mathbf{S}(t)$. -/
theorem semiDiscrete_energy_damped_bound {N p : ℕ} {T : ℝ} (hN : 2 ≤ N) {x w c σ : Fin N → ℝ}
    {Dm Dp : Matrix (Fin N) (Fin N) ℝ} (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm)
    (hc : ∀ i, c i ≠ 0) (hσ : ∀ i, σ i ≠ 0) {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0)
    (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR) {S : ℝ → Fin N → ℝ} (hS : ContinuousOn S (Set.Icc 0 T))
    {f g : Fin N → ℝ} {u : ℝ → Fin N → ℝ}
    (hsol : IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR 1 (-1)
      S (fun _ ↦ 0) (fun _ ↦ 0) f g u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    semiDiscreteEnergy w c Dm u t + ∫ s in (0 : ℝ)..t, semiDiscreteBT N αL βL αR βR u s ≤
      semiDiscreteEnergy w c Dm u 0 + (2 * sInf (Set.range fun i ↦ σ i ^ 2))⁻¹ *
        ∫ s in (0 : ℝ)..t, weightedNormSq w (diagInv c *ᵥ S s) ∧
    semiDiscreteEnergy w c Dm u t ≤ semiDiscreteEnergy w c Dm u 0 +
      (2 * sInf (Set.range fun i ↦ σ i ^ 2))⁻¹ *
        ∫ s in (0 : ℝ)..t, weightedNormSq w (diagInv c *ᵥ S s) := by
  have hpos : 0 < N := by omega
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hdp.weight_pos i).le
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  let m : ℝ := sInf (Set.range fun i : Fin N ↦ σ i ^ 2); let δ : ℝ := 2 * m
  obtain ⟨i0, _, hi0⟩ := (Finset.univ : Finset (Fin N)).exists_min_image
    (fun i ↦ σ i ^ 2) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  have hm_pos : 0 < m := lt_of_lt_of_le (sq_pos_of_ne_zero (hσ i0)) (le_csInf
    ⟨σ ⟨0, hpos⟩ ^ 2, ⟨⟨0, hpos⟩, rfl⟩⟩ (by rintro _ ⟨i, rfl⟩; exact hi0 i (Finset.mem_univ i)))
  have hδ_pos : 0 < δ := by positivity
  have hm_le : ∀ i : Fin N, m ≤ σ i ^ 2 := fun i ↦ csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  let E' : ℝ → ℝ := fun s ↦ -(weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
    semiDiscreteBT N αL βL αR βR u s) + weightedInner w (S s) (diagInvSq c *ᵥ deriv u s)
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (semiDiscreteEnergy w c Dm u) (E' s) s :=
    fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      exact semiDiscrete_homog_energy_deriv hN hdp hc hαL hαR hsol (hsub hs)
  have hE'_int : IntervalIntegrable E' MeasureTheory.volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((continuousOn_homog_energy_deriv hpos αL βL αR βR hS hsol.1).mono hsub).integrableOn_Icc
  have hBT_int : IntervalIntegrable (semiDiscreteBT N αL βL αR βR u) MeasureTheory.volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ((semiDiscreteBT_continuousOn hpos
      αL βL αR βR fun s hs ↦ (hsol.1 s hs).2).mono hsub).integrableOn_Icc
  have hS_int : IntervalIntegrable (fun s ↦ δ⁻¹ * weightedNormSq w (diagInv c *ᵥ S s))
      MeasureTheory.volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((continuousOn_const.mul (continuousOn_weightedNormSq w
      (continuousOn_mulVec (diagInv c) hS))).mono hsub).integrableOn_Icc
  have hpt : ∀ s ∈ Set.Icc 0 t,
      E' s + semiDiscreteBT N αL βL αR βR u s ≤ δ⁻¹ * weightedNormSq w (diagInv c *ᵥ S s) := by
    intro s _; have hcs := weightedInner_le_mul hw0 (diagInv c *ᵥ S s) (diagInv c *ᵥ deriv u s)
    have hyoung : weightedNorm w (diagInv c *ᵥ S s) * weightedNorm w (diagInv c *ᵥ deriv u s) ≤
        (δ / 2) * weightedNormSq w (diagInv c *ᵥ deriv u s) +
          (2 * δ)⁻¹ * weightedNormSq w (diagInv c *ᵥ S s) := by
      rw [← weightedNorm_sq hw0 (diagInv c *ᵥ deriv u s), ← weightedNorm_sq hw0 (diagInv c *ᵥ S s)]
      have hdiv : 0 ≤ (δ * weightedNorm w (diagInv c *ᵥ deriv u s) -
          weightedNorm w (diagInv c *ᵥ S s)) ^ 2 / (2 * δ) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (δ / 2) * weightedNorm w (diagInv c *ᵥ deriv u s) ^ 2 +
          (2 * δ)⁻¹ * weightedNorm w (diagInv c *ᵥ S s) ^ 2 -
          weightedNorm w (diagInv c *ᵥ S s) * weightedNorm w (diagInv c *ᵥ deriv u s) =
          (δ * weightedNorm w (diagInv c *ᵥ deriv u s) -
            weightedNorm w (diagInv c *ᵥ S s)) ^ 2 / (2 * δ) := by field_simp [hδ_pos.ne']; ring
      linarith
    have hdamp : (δ / 2) * weightedNormSq w (diagInv c *ᵥ deriv u s) ≤
        weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) := by
      simp only [weightedNormSq_def, weightedInner_def, diagInv_mulVec, Matrix.mulVec_diagonal,
        Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have := mul_le_mul_of_nonneg_right
        (show δ / 2 ≤ σ i ^ 2 by have := hm_le i; dsimp [δ]; linarith)
        (mul_nonneg (hw0 i) (mul_self_nonneg ((c i)⁻¹ * deriv u s i))); linarith
    have hhalf : (2 * δ)⁻¹ * weightedNormSq w (diagInv c *ᵥ S s) ≤
        δ⁻¹ * weightedNormSq w (diagInv c *ᵥ S s) :=
      mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by positivity) hδ_pos).mpr (by linarith))
        (weightedNormSq_nonneg hw0 _)
    have hE_eq : E' s + semiDiscreteBT N αL βL αR βR u s =
        -weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
          weightedInner w (diagInv c *ᵥ S s) (diagInv c *ᵥ deriv u s) := by
      dsimp only [E']; rw [weightedInner_diagInvSq_right]; ring
    linarith
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hE'_int
  have hmono := intervalIntegral.integral_mono_on ht.1 (hE'_int.add hBT_int) hS_int hpt
  rw [intervalIntegral.integral_add hE'_int hBT_int, hint_eq,
    intervalIntegral.integral_const_mul] at hmono
  have hBT_nn : 0 ≤ ∫ s in (0 : ℝ)..t, semiDiscreteBT N αL βL αR βR u s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ semiDiscreteBT_nonneg hpos hαL hαR hL hR u s
  exact ⟨by linarith, by linarith⟩
/-- Square-root energy bound for the semi-discrete forward wave equation given an explicit
exponential decay rate $\gamma$ satisfying the energy-dissipation lower bound on $[0, t]$. -/
theorem semiDiscrete_sqrt_energy_bound_of_rate {N p : ℕ} {T : ℝ} (hN : 2 ≤ N)
    {x w c σ : Fin N → ℝ} {Dm Dp : Matrix (Fin N) (Fin N) ℝ}
    (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm) (hc : ∀ i, c i ≠ 0)
    {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0) {S : ℝ → Fin N → ℝ}
    (hS : ContinuousOn S (Set.Icc 0 T)) {f g : Fin N → ℝ} {u : ℝ → Fin N → ℝ}
    (hsol : IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR 1 (-1)
      S (fun _ ↦ 0) (fun _ ↦ 0) f g u) {t γ : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hγ : ∀ s ∈ Set.Icc 0 t, 2 * γ * semiDiscreteEnergy w c Dm u s ≤
      weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
        semiDiscreteBT N αL βL αR βR u s) :
    Real.sqrt (semiDiscreteEnergy w c Dm u t) ≤ Real.exp (-γ * t) *
      (Real.sqrt (semiDiscreteEnergy w c Dm u 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * weightedNorm w (diagInv c *ᵥ S s)) := by
  have hpos : 0 < N := by omega
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hdp.weight_pos i).le
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  let E := semiDiscreteEnergy w c Dm u
  let φ : ℝ → ℝ := fun s ↦ Real.sqrt (2 * Real.exp (2 * γ * s) * E s)
  let g_gron : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * weightedNorm w (diagInv c *ᵥ S s)
  have hE_cont := (semiDiscreteEnergy_continuousOn w c Dm hsol.1).mono hsub
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := ((continuousOn_const.mul ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn)).mul hE_cont).sqrt
  have hg_cont : ContinuousOn g_gron (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((continuousOn_weightedNorm w (continuousOn_mulVec (diagInv c) hS)).mono hsub)
  have hφ_sq : ∀ s, φ s ^ 2 / 2 = Real.exp (2 * γ * s) * E s := fun s ↦ by
    dsimp only [φ]; rw [Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _))
      (semiDiscreteEnergy_nonneg hw0 c Dm u s))]; ring
  let E' : ℝ → ℝ := fun s ↦ -(weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
    semiDiscreteBT N αL βL αR βR u s) + weightedInner w (S s) (diagInvSq c *ᵥ deriv u s)
  have hE'_cont : ContinuousOn E' (Set.Icc 0 t) :=
    (continuousOn_homog_energy_deriv hpos αL βL αR βR hS hsol.1).mono hsub
  have hle : ∀ r ∈ Set.Icc 0 t, φ r ^ 2 / 2 ≤ φ 0 ^ 2 / 2 + ∫ s in (0 : ℝ)..r, g_gron s * φ s := by
    intro r hr; have hsub_r : Set.Icc 0 r ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hr.2
    let F' : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * s) * (E' s + 2 * γ * E s)
    have hF_deriv : ∀ s ∈ Set.uIcc 0 r,
        HasDerivAt (fun s ↦ Real.exp (2 * γ * s) * E s) (F' s) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hr.1] at hs
      have hexp : HasDerivAt (fun s ↦ Real.exp (2 * γ * s)) (Real.exp (2 * γ * s) * (2 * γ)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * γ)).exp
      refine (hexp.mul
        (semiDiscrete_homog_energy_deriv hN hdp hc hαL hαR hsol (hsub (hsub_r hs)))).congr_deriv
        (by dsimp only [F', E', E]; ring)
    have hF'_int : IntervalIntegrable F' MeasureTheory.volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          ((hE'_cont.mono hsub_r).add
            (continuousOn_const.mul (hE_cont.mono hsub_r)))).integrableOn_Icc
    have hgφ_int : IntervalIntegrable (fun s ↦ g_gron s * φ s) MeasureTheory.volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hg_cont.mono hsub_r).mul (hφ_cont.mono hsub_r)).integrableOn_Icc
    have hpt : ∀ s ∈ Set.Icc 0 r, F' s ≤ g_gron s * φ s := fun s hs ↦ by
      have hcs := weightedInner_le_mul hw0 (diagInv c *ᵥ S s) (diagInv c *ᵥ deriv u s)
      have hnorm_le : weightedNorm w (diagInv c *ᵥ deriv u s) ≤ Real.sqrt (2 * E s) := by
        rw [weightedNorm_def]; refine Real.sqrt_le_sqrt ?_
        have hnn := weightedNormSq_nonneg hw0 (Dm *ᵥ u s); dsimp only [E]
        rw [semiDiscreteEnergy_def]; linarith
      have hφ_eq : φ s = Real.exp (γ * s) * Real.sqrt (2 * E s) := by
        dsimp only [φ]; rw [show 2 * Real.exp (2 * γ * s) * E s = (Real.exp (γ * s)) ^ 2 *
          (2 * E s) by rw [sq, ← Real.exp_add]; ring_nf, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (Real.exp_nonneg _)]
      have hrate := hγ s (hsub_r hs)
      have hbound : E' s + 2 * γ * E s ≤
          weightedNorm w (diagInv c *ᵥ S s) * Real.sqrt (2 * E s) := by
        have h1 : E' s + 2 * γ * E s ≤
            weightedInner w (diagInv c *ᵥ S s) (diagInv c *ᵥ deriv u s) := by
          dsimp only [E', E] at hrate ⊢; rw [← weightedInner_diagInvSq_right]; linarith
        have := mul_le_mul_of_nonneg_left hnorm_le (weightedNorm_nonneg w (diagInv c *ᵥ S s))
        linarith
      refine (mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg (2 * γ * s))).trans_eq ?_
      rw [hφ_eq]; dsimp only [F', g_gron]; rw [show Real.exp (2 * γ * s) =
        Real.exp (γ * s) * Real.exp (γ * s) by rw [← Real.exp_add]; congr 1; ring]; ring
    have hint_F := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
    have hmono := intervalIntegral.integral_mono_on hr.1 hF'_int hgφ_int hpt
    rw [hint_F] at hmono; rw [hφ_sq r, hφ_sq 0]; linarith
  have hbrezis := TauCeti.brezis_gronwall_le hφ_cont (fun _ _ ↦ Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hg_cont.integrableOn_Icc (MeasureTheory.ae_of_all _ fun s ↦
      mul_nonneg (Real.exp_nonneg _) (weightedNorm_nonneg _ _)) hle t ⟨ht.1, le_rfl⟩
  have hφt : φ t = Real.sqrt 2 * Real.exp (γ * t) * Real.sqrt (E t) := by
    dsimp only [φ]; rw [show 2 * Real.exp (2 * γ * t) * E t = (Real.sqrt 2 * Real.exp (γ * t)) ^ 2 *
      E t by rw [mul_pow, Real.sq_sqrt zero_le_two, sq, ← Real.exp_add]; ring_nf,
      Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))]
  have hφ0_eq : Real.sqrt (2 * Real.exp (2 * γ * 0) * E 0) = Real.sqrt 2 * Real.sqrt (E 0) := by
    simp [Real.sqrt_mul zero_le_two]
  rw [hφt, hφ0_eq] at hbrezis; have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, g_gron s := intervalIntegral.integral_nonneg ht.1
    fun s _ ↦ mul_nonneg (Real.exp_nonneg _) (weightedNorm_nonneg w (diagInv c *ᵥ S s))
  have hdiv : Real.sqrt (E t) ≤ Real.exp (-γ * t) * (Real.sqrt (E 0) + (Real.sqrt 2)⁻¹ *
      ∫ s in (0 : ℝ)..t, g_gron s) := by
    have hmul := mul_le_mul_of_nonneg_left hbrezis
      (mul_nonneg (inv_nonneg.mpr hsqrt2_pos.le) (Real.exp_nonneg (-γ * t)))
    refine hmul.trans_eq' ?_ |>.trans ?_
    · rw [← mul_assoc, ← mul_assoc, show (Real.sqrt 2)⁻¹ * Real.exp (-γ * t) * Real.sqrt 2 *
        Real.exp (γ * t) = 1 from by rw [show Real.exp (-γ * t) = (Real.exp (γ * t))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring]; field_simp [hsqrt2_pos.ne',
            (Real.exp_pos (γ * t)).ne'], one_mul]
    · rw [mul_add, show (Real.sqrt 2)⁻¹ * Real.exp (-γ * t) * (Real.sqrt 2 * Real.sqrt (E 0)) =
        Real.exp (-γ * t) * Real.sqrt (E 0) by field_simp [hsqrt2_pos.ne']]; ring_nf; exact le_rfl
  refine hdiv.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two)
  nlinarith [mul_le_mul_of_nonneg_right hinv_le hint_nonneg]
/-- Square-root energy bound for the semi-discrete forward wave equation using the minimum
damping-to-energy ratio $\gamma_h$ on $[0, t]$. -/
theorem semiDiscrete_sqrt_energy_bound {N p : ℕ} {T : ℝ} (hN : 2 ≤ N) {x w c σ : Fin N → ℝ}
    {Dm Dp : Matrix (Fin N) (Fin N) ℝ} (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm)
    (hc : ∀ i, c i ≠ 0) {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0) (hL : αL * βL ≤ 0)
    (hR : 0 ≤ αR * βR) {S : ℝ → Fin N → ℝ} (hS : ContinuousOn S (Set.Icc 0 T)) {f g : Fin N → ℝ}
    {u : ℝ → Fin N → ℝ} (hsol : IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR 1 (-1)
      S (fun _ ↦ 0) (fun _ ↦ 0) f g u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let γh := sInf ((fun s ↦
      (weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
        semiDiscreteBT N αL βL αR βR u s) / (2 * semiDiscreteEnergy w c Dm u s)) ''
      Set.Icc 0 t)
    0 ≤ γh ∧ Real.sqrt (semiDiscreteEnergy w c Dm u t) ≤ Real.exp (-γh * t) *
      (Real.sqrt (semiDiscreteEnergy w c Dm u 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (γh * s) * weightedNorm w (diagInv c *ᵥ S s)) := by
  have hpos : 0 < N := by omega
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hdp.weight_pos i).le
  set γh := sInf ((fun s ↦ (weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
    semiDiscreteBT N αL βL αR βR u s) / (2 * semiDiscreteEnergy w c Dm u s)) '' Set.Icc 0 t)
  have hS_nn : ∀ r ∈ (fun s ↦ (weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
      semiDiscreteBT N αL βL αR βR u s) / (2 * semiDiscreteEnergy w c Dm u s)) ''
      Set.Icc 0 t, 0 ≤ r := by
    rintro _ ⟨s, _, rfl⟩
    exact div_nonneg (add_nonneg (weightedNormSq_nonneg hw0 _)
      (semiDiscreteBT_nonneg hpos hαL hαR hL hR u s))
      (mul_nonneg zero_le_two (semiDiscreteEnergy_nonneg hw0 c Dm u s))
  have hrate : ∀ s ∈ Set.Icc 0 t, 2 * γh * semiDiscreteEnergy w c Dm u s ≤
      weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv u s)) +
        semiDiscreteBT N αL βL αR βR u s := by
    intro s hs; rcases eq_or_lt_of_le (semiDiscreteEnergy_nonneg hw0 c Dm u s) with hE0 | hEpos
    · rw [← hE0, mul_zero]; exact add_nonneg (weightedNormSq_nonneg hw0 _)
        (semiDiscreteBT_nonneg hpos hαL hαR hL hR u s)
    · have hmul := mul_le_mul_of_nonneg_right (csInf_le ⟨0, hS_nn⟩ ⟨s, hs, rfl⟩)
        (by positivity : 0 ≤ 2 * semiDiscreteEnergy w c Dm u s)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
  exact ⟨Real.sInf_nonneg hS_nn,
    semiDiscrete_sqrt_energy_bound_of_rate hN hdp hc hαL hαR hS hsol ht hrate⟩
end ForwardEnergy

/-! ### Section 4: Semi-Discrete Adjoint Problem and Repaired Estimates -/

section AdjointProblem

/-- Self-adjointness of $\widetilde{D}_{xx} = -H_x^{-1}(D_x^-)^\top H_x D_x^-$ with respect to
the discrete weighted inner product $(\cdot, \cdot)_{H_x}$. -/
theorem semiDiscreteDxx_selfAdjoint {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) :
    weightedInner w u (semiDiscreteDxx w Dm *ᵥ v) =
      weightedInner w (semiDiscreteDxx w Dm *ᵥ u) v := by
  have hsym : ∀ a b : Fin N → ℝ, weightedInner w a (semiDiscreteDxx w Dm *ᵥ b) =
      -weightedInner w (Dm *ᵥ a) (Dm *ᵥ b) := fun a b ↦ by
    rw [semiDiscreteDxx_mulVec, weightedInner_neg_right]; congr 1
    rw [weightedInner_eq_dotProduct, Matrix.mulVec_mulVec, diagonal_mul_diagInv hw,
      Matrix.one_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← weightedInner_eq_dotProduct]
  rw [hsym u v, weightedInner_symm w (semiDiscreteDxx w Dm *ᵥ u) v, hsym v u,
    weightedInner_symm w (Dm *ᵥ u)]
/-- Continuous linear functional $\delta \mapsto (\mathbf{v}, \delta)_{H_x}$ on $\mathbb{R}^N$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedInnerCLM {N : ℕ} (w v : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N,
    (w i * v i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
@[simp, grind =] theorem weightedInnerCLM_apply {N : ℕ} (w v δ : Fin N → ℝ) :
    weightedInnerCLM w v δ = weightedInner w v δ := by
  simp [weightedInnerCLM, weightedInner_def, mul_assoc]
/-- Solution predicate for the semi-discrete adjoint wave system in reversed time $\tau = T - t$
with homogeneous initial data $\bar{\pmb{\lambda}}(0) = \bar{\pmb{\lambda}}'(0) = 0$. -/
@[expose, nolint defsWithUnderscore]
def IsSemiDiscreteAdjointSol {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (gradJ : ℝ → Fin N → ℝ) (lamBar : ℝ → Fin N → ℝ) : Prop :=
  (∀ tau ∈ Set.Icc 0 T, DifferentiableAt ℝ lamBar tau ∧ DifferentiableAt ℝ (deriv lamBar) tau) ∧
  (∀ tau ∈ Set.Icc 0 T, deriv (deriv lamBar) tau +
      (diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ deriv lamBar tau =
    diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ lamBar tau) - diagSq c *ᵥ gradJ (T - tau)) ∧
  lamBar 0 = 0 ∧ deriv lamBar 0 = 0
theorem isSemiDiscreteAdjointSol_def {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR : ℝ) (gradJ lamBar : ℝ → Fin N → ℝ) :
    IsSemiDiscreteAdjointSol T w c σ Dm αL βL αR βR gradJ lamBar =
      ((∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ lamBar t ∧ DifferentiableAt ℝ (deriv lamBar) t) ∧
      (∀ tau ∈ Set.Icc 0 T, deriv (deriv lamBar) tau +
          (diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ deriv lamBar tau =
        diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ lamBar tau) - diagSq c *ᵥ gradJ (T - tau)) ∧
      lamBar 0 = 0 ∧ deriv lamBar 0 = 0) := rfl
@[simp, grind =] theorem isSemiDiscreteAdjointSol_iff {N : ℕ} (T : ℝ) (w c σ : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR : ℝ) (gradJ lamBar : ℝ → Fin N → ℝ) :
    IsSemiDiscreteAdjointSol T w c σ Dm αL βL αR βR gradJ lamBar ↔
      ((∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ lamBar t ∧ DifferentiableAt ℝ (deriv lamBar) t) ∧
      (∀ tau ∈ Set.Icc 0 T, deriv (deriv lamBar) tau +
          (diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ deriv lamBar tau =
        diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ lamBar tau) - diagSq c *ᵥ gradJ (T - tau)) ∧
      lamBar 0 = 0 ∧ deriv lamBar 0 = 0) := Iff.rfl
theorem isSemiDiscreteAdjointSol_iff_compact {N : ℕ} {T : ℝ} {w c σ : Fin N → ℝ}
    {Dm : Matrix (Fin N) (Fin N) ℝ} {αL βL αR βR : ℝ} {gradJ lamBar : ℝ → Fin N → ℝ} :
    IsSemiDiscreteAdjointSol T w c σ Dm αL βL αR βR gradJ lamBar ↔
      IsSemiDiscreteCompactSol T w c σ Dm αL βL αR βR
        (fun tau ↦ -(diagSq c *ᵥ gradJ (T - tau))) 0 0 lamBar := by
  simp only [isSemiDiscreteAdjointSol_iff, isSemiDiscreteCompactSol_iff, sub_eq_add_neg]
/-- Semi-discrete adjoint wave energy $\widetilde{\mathcal{E}}(\tau)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteAdjointEnergy {N : ℕ} (w c : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (lamBar : ℝ → Fin N → ℝ) (tau : ℝ) : ℝ :=
  semiDiscreteEnergy w c Dm lamBar tau
theorem semiDiscreteAdjointEnergy_def {N : ℕ} (w c : Fin N → ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ)
    (lamBar : ℝ → Fin N → ℝ) (tau : ℝ) :
    semiDiscreteAdjointEnergy w c Dm lamBar tau = semiDiscreteEnergy w c Dm lamBar tau := rfl
@[simp, grind =] theorem semiDiscreteAdjointEnergy_apply {N : ℕ} (w c : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (lamBar : ℝ → Fin N → ℝ) (tau : ℝ) :
    semiDiscreteAdjointEnergy w c Dm lamBar tau = (1 / 2 : ℝ) *
      (weightedNormSq w (diagInv c *ᵥ deriv lamBar tau) +
        weightedNormSq w (Dm *ᵥ lamBar tau)) := rfl
/-- Semi-discrete adjoint boundary energy flux term $\widetilde{\mathrm{BT}}_h(\tau)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteAdjointBT (N : ℕ) (αL βL αR βR : ℝ)
    (lamBar : ℝ → Fin N → ℝ) (tau : ℝ) : ℝ := semiDiscreteBT N αL βL αR βR lamBar tau
theorem semiDiscreteAdjointBT_def (N : ℕ) (αL βL αR βR : ℝ) (lamBar : ℝ → Fin N → ℝ) (tau : ℝ) :
    semiDiscreteAdjointBT N αL βL αR βR lamBar tau = semiDiscreteBT N αL βL αR βR lamBar tau := rfl
@[simp, grind =] theorem semiDiscreteAdjointBT_of_pos {N : ℕ} (hN : 0 < N) (αL βL αR βR : ℝ)
    (lamBar : ℝ → Fin N → ℝ) (tau : ℝ) : semiDiscreteAdjointBT N αL βL αR βR lamBar tau =
      (βR / αR) * (deriv lamBar tau ⟨N - 1, by omega⟩) ^ 2 -
        (βL / αL) * (deriv lamBar tau ⟨0, hN⟩) ^ 2 := by simp [semiDiscreteAdjointBT, hN]
/-- Semi-discrete Lagrangian functional $\mathcal{L}(\mathbf{u}, \pmb{\lambda})$ coupling the
objective functional $J$ with the compact semi-discrete forward PDE constraint. -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiDiscreteLagrangian {N : ℕ} (w c σ : Fin N → ℝ)
    (Dm : Matrix (Fin N) (Fin N) ℝ) (αL βL αR βR : ℝ) (tildeS : ℝ → Fin N → ℝ)
    (J : (Fin N → ℝ) → ℝ) (T : ℝ) (u lam : ℝ → Fin N → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, J (u t) + weightedInner w (lam t) (diagInvSq c *ᵥ deriv (deriv u) t +
    diagInvSq c *ᵥ ((diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ deriv u t) -
    semiDiscreteDxx w Dm *ᵥ u t - diagInvSq c *ᵥ tildeS t)
theorem semiDiscreteLagrangian_def {N : ℕ} (w c σ : Fin N → ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (tildeS : ℝ → Fin N → ℝ) (J : (Fin N → ℝ) → ℝ) (T : ℝ)
    (u lam : ℝ → Fin N → ℝ) :
    semiDiscreteLagrangian w c σ Dm αL βL αR βR tildeS J T u lam =
      ∫ t in (0 : ℝ)..T, J (u t) + weightedInner w (lam t) (diagInvSq c *ᵥ deriv (deriv u) t +
        diagInvSq c *ᵥ ((diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ deriv u t) -
        semiDiscreteDxx w Dm *ᵥ u t - diagInvSq c *ᵥ tildeS t) := rfl
private theorem diagInvSq_damping_symm {N : ℕ} {w c σ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hc : ∀ i, c i ≠ 0) (αL βL αR βR : ℝ) (u v : Fin N → ℝ) :
    weightedInner w u (diagInvSq c *ᵥ ((diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ v)) =
      weightedInner w (diagInvSq c *ᵥ ((diagSq σ + semiDiscreteB w c αL βL αR βR) *ᵥ u)) v := by
  have h1 : weightedInner w u (diagInvSq c *ᵥ (diagSq σ *ᵥ v)) =
      weightedInner w (diagInvSq c *ᵥ (diagSq σ *ᵥ u)) v := by
    simp only [weightedInner_def, diagInvSq_mulVec, diagSq_mulVec]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB : ∀ a b : Fin N → ℝ,
      weightedInner w a (diagInvSq c *ᵥ (semiDiscreteB w c αL βL αR βR *ᵥ b)) =
        a ⬝ᵥ (((βR / αR) • projLast N - (βL / αL) • projFirst N) *ᵥ b) := fun a b ↦ by
    rw [semiDiscreteB_def]; simp only [weightedInner_def, dotProduct, diagInvSq_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      diagInv_mulVec, ← Matrix.mulVec_mulVec, diagSq_mulVec]; field_simp [hw i, hc i]
  have hBT : ((βR / αR) • projLast N - (βL / αL) • projFirst N)ᵀ =
      (βR / αR) • projLast N - (βL / αL) • projFirst N := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      show (projLast N)ᵀ = projLast N from by ext r s; simp [projLast_apply, mul_comm],
      show (projFirst N)ᵀ = projFirst N from by ext r s; simp [projFirst_apply, mul_comm]]
  have h2 : weightedInner w u (diagInvSq c *ᵥ (semiDiscreteB w c αL βL αR βR *ᵥ v)) =
      weightedInner w (diagInvSq c *ᵥ (semiDiscreteB w c αL βL αR βR *ᵥ u)) v := by
    rw [hB u v, weightedInner_symm w (diagInvSq c *ᵥ (semiDiscreteB w c αL βL αR βR *ᵥ u)) v,
      hB v u, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBT, dotProduct_comm]
  rw [Matrix.add_mulVec, Matrix.mulVec_add, weightedInner_add_right, Matrix.add_mulVec,
    Matrix.mulVec_add, weightedInner_add_left, h1, h2]
/-- Integration-by-parts identity for the first variation of `semiDiscreteLagrangian`
relating perturbations $\eta$ on $[0, T]$ to the reversed-time adjoint operator for
$\bar{\pmb{\lambda}}(\tau) = \pmb{\lambda}(T - \tau)$. -/
theorem semiDiscrete_first_variation_ibp {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {w c σ : Fin N → ℝ}
    (hw : ∀ i, w i ≠ 0) (hc : ∀ i, c i ≠ 0) (Dm : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (_hαL : αL ≠ 0) (_hαR : αR ≠ 0)
    {gradJ_t η lamBar : ℝ → Fin N → ℝ} (hG : ContinuousOn gradJ_t (Set.Icc 0 T))
    (hη : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ (deriv η) t)
    (hη2 : ContinuousOn (deriv (deriv η)) (Set.Icc 0 T))
    (hlam : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ lamBar t ∧ DifferentiableAt ℝ (deriv lamBar) t)
    (hlam2 : ContinuousOn (deriv (deriv lamBar)) (Set.Icc 0 T)) :
    let B := semiDiscreteB w c αL βL αR βR
    let F : ℝ → ℝ := fun t ↦ weightedInner w (lamBar (T - t)) (diagInvSq c *ᵥ deriv η t) +
      weightedInner w (deriv lamBar (T - t)) (diagInvSq c *ᵥ η t) +
      weightedInner w (diagInvSq c *ᵥ ((diagSq σ + B) *ᵥ lamBar (T - t))) (η t)
    ∫ t in (0 : ℝ)..T, (weightedInner w (gradJ_t t) (η t) +
        weightedInner w (lamBar (T - t)) (diagInvSq c *ᵥ deriv (deriv η) t +
          diagInvSq c *ᵥ ((diagSq σ + B) *ᵥ deriv η t) - semiDiscreteDxx w Dm *ᵥ η t)) =
      F T - F 0 + ∫ t in (0 : ℝ)..T, weightedInner w (diagInvSq c *ᵥ
        (deriv (deriv lamBar) (T - t) + (diagSq σ + B) *ᵥ deriv lamBar (T - t) -
          diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ lamBar (T - t)) + diagSq c *ᵥ gradJ_t t)) (η t) := by
  intro B F; let M := diagSq σ + B
  have hη0_c : ContinuousOn η (Set.Icc 0 T) := fun t h ↦ (hη t h).1.continuousAt.continuousWithinAt
  have hη1_c : ContinuousOn (deriv η) (Set.Icc 0 T) :=
    fun t h ↦ (hη t h).2.continuousAt.continuousWithinAt
  have hrev : ContinuousOn (fun t : ℝ ↦ T - t) (Set.Icc 0 T) := (continuous_sub_left T).continuousOn
  have hmap : Set.MapsTo (fun t : ℝ ↦ T - t) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hl0_c : ContinuousOn (fun t ↦ lamBar (T - t)) (Set.Icc 0 T) :=
    ContinuousOn.comp (fun t h ↦ (hlam t h).1.continuousAt.continuousWithinAt) hrev hmap
  have hl1_c : ContinuousOn (fun t ↦ deriv lamBar (T - t)) (Set.Icc 0 T) :=
    ContinuousOn.comp (fun t h ↦ (hlam t h).2.continuousAt.continuousWithinAt) hrev hmap
  let R : ℝ → ℝ := fun t ↦ weightedInner w (diagInvSq c *ᵥ (deriv (deriv lamBar) (T - t) +
    M *ᵥ deriv lamBar (T - t) - diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ lamBar (T - t)) +
    diagSq c *ᵥ gradJ_t t)) (η t)
  have hF_deriv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt F (weightedInner w (gradJ_t t) (η t) +
      weightedInner w (lamBar (T - t)) (diagInvSq c *ᵥ deriv (deriv η) t +
        diagInvSq c *ᵥ (M *ᵥ deriv η t) - semiDiscreteDxx w Dm *ᵥ η t) - R t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht; have hτ : T - t ∈ Set.Icc 0 T := hmap ht
    have hsub_d : HasDerivAt (fun s ↦ T - s) (-1) t := by
      simpa using (hasDerivAt_const t T).fun_sub (hasDerivAt_id t)
    have hl0_d := ((hlam (T - t) hτ).1.hasDerivAt.scomp t hsub_d).congr_deriv
      (neg_one_smul ℝ (deriv lamBar (T - t)))
    have hl1_d := ((hlam (T - t) hτ).2.hasDerivAt.scomp t hsub_d).congr_deriv
      (neg_one_smul ℝ (deriv (deriv lamBar) (T - t)))
    have hd1 := hasDerivAt_weightedInner w hl0_d
      (hasDerivAt_mulVec (diagInvSq c) (hη t ht).2.hasDerivAt)
    have hd2 := hasDerivAt_weightedInner w hl1_d
      (hasDerivAt_mulVec (diagInvSq c) (hη t ht).1.hasDerivAt)
    have hd3 := hasDerivAt_weightedInner w
      (hasDerivAt_mulVec (diagInvSq c) (hasDerivAt_mulVec M hl0_d)) (hη t ht).1.hasDerivAt
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    have hsym_M := diagInvSq_damping_symm (σ := σ) hw hc αL βL αR βR (lamBar (T - t)) (deriv η t)
    have hsym_D := semiDiscreteDxx_selfAdjoint hw Dm (lamBar (T - t)) (η t)
    have hsq_D := diagInvSq_mulVec_diagSq hc (semiDiscreteDxx w Dm *ᵥ lamBar (T - t))
    have hsq_G := diagInvSq_mulVec_diagSq hc (gradJ_t t)
    have hsym_inv : ∀ a b : Fin N → ℝ,
        weightedInner w a (diagInvSq c *ᵥ b) = weightedInner w (diagInvSq c *ᵥ a) b := fun a b ↦ by
      simp only [weightedInner_def, diagInvSq_mulVec]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [R, Function.comp_def]; simp only [Matrix.mulVec_neg, Matrix.mulVec_add,
      Matrix.mulVec_sub, weightedInner_add_left, weightedInner_sub_left, weightedInner_neg_left,
      weightedInner_add_right, weightedInner_sub_right, hsq_D, hsq_G, hsym_D]
    rw [hsym_inv (deriv (deriv lamBar) (T - t)) (η t), hsym_M]; dsimp only [M, B]; linarith
  have hLHS_int : IntervalIntegrable (fun t ↦ weightedInner w (gradJ_t t) (η t) +
      weightedInner w (lamBar (T - t)) (diagInvSq c *ᵥ deriv (deriv η) t +
        diagInvSq c *ᵥ (M *ᵥ deriv η t) - semiDiscreteDxx w Dm *ᵥ η t))
      MeasureTheory.volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((continuousOn_weightedInner w hG hη0_c).add (continuousOn_weightedInner w hl0_c
      (((continuousOn_mulVec (diagInvSq c) hη2).add (continuousOn_mulVec (diagInvSq c)
        (continuousOn_mulVec M hη1_c))).sub
        (continuousOn_mulVec (semiDiscreteDxx w Dm) hη0_c)))).integrableOn_Icc
  have hR_int : IntervalIntegrable R MeasureTheory.volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (continuousOn_weightedInner w
      (continuousOn_mulVec (diagInvSq c) ((((hlam2.comp hrev hmap).add
        (continuousOn_mulVec M hl1_c)).sub (continuousOn_mulVec (diagSq c)
        (continuousOn_mulVec (semiDiscreteDxx w Dm) hl0_c))).add
        (continuousOn_mulVec (diagSq c) hG))) hη0_c).integrableOn_Icc
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hLHS_int.sub hR_int)
  rw [intervalIntegral.integral_sub hLHS_int hR_int] at hint; linarith
/-- Stationarity of the semi-discrete Lagrangian: the first variation equals zero at a solution
of the semi-discrete adjoint problem `IsSemiDiscreteAdjointSol`. -/
theorem semiDiscrete_lagrangian_first_variation {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {w c σ : Fin N → ℝ}
    (hw : ∀ i, w i ≠ 0) (hc : ∀ i, c i ≠ 0) (Dm : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (hαL : αL ≠ 0) (hαR : αR ≠ 0)
    {tildeS : ℝ → Fin N → ℝ} (hS : ContinuousOn tildeS (Set.Icc 0 T)) {J : (Fin N → ℝ) → ℝ}
    {gradJ : (Fin N → ℝ) → Fin N → ℝ} (hJ : ∀ v, HasFDerivAt J (weightedInnerCLM w (gradJ v)) v)
    (hgradJ : Continuous gradJ) {u η lamBar : ℝ → Fin N → ℝ}
    (hu : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t)
    (hu2 : ContinuousOn (deriv (deriv u)) (Set.Icc 0 T))
    (hη : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ η t ∧ DifferentiableAt ℝ (deriv η) t)
    (hη2 : ContinuousOn (deriv (deriv η)) (Set.Icc 0 T)) (hη_ic : η 0 = 0 ∧ deriv η 0 = 0)
    (hlam : IsSemiDiscreteAdjointSol T w c σ Dm αL βL αR βR (fun t ↦ gradJ (u t)) lamBar) :
    HasDerivAt (fun ε : ℝ ↦ semiDiscreteLagrangian w c σ Dm αL βL αR βR tildeS J T
      (fun t ↦ u t + ε • η t) (fun t ↦ lamBar (T - t))) (0 : ℝ) (0 : ℝ) := by
  let B := semiDiscreteB w c αL βL αR βR; let M := diagSq σ + B; let lam := fun t ↦ lamBar (T - t)
  have hu_c : ContinuousOn u (Set.Icc 0 T) := fun t h ↦ (hu t h).1.continuousAt.continuousWithinAt
  have hu1_c : ContinuousOn (deriv u) (Set.Icc 0 T) :=
    fun t h ↦ (hu t h).2.continuousAt.continuousWithinAt
  have hη_c : ContinuousOn η (Set.Icc 0 T) := fun t h ↦ (hη t h).1.continuousAt.continuousWithinAt
  have hη1_c : ContinuousOn (deriv η) (Set.Icc 0 T) :=
    fun t h ↦ (hη t h).2.continuousAt.continuousWithinAt
  have hrev : ContinuousOn (fun t : ℝ ↦ T - t) (Set.Icc 0 T) := (continuous_sub_left T).continuousOn
  have hmap : Set.MapsTo (fun t : ℝ ↦ T - t) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlam0 : ContinuousOn lamBar (Set.Icc 0 T) :=
    fun τ h ↦ (hlam.1 τ h).1.continuousAt.continuousWithinAt
  have hlam1 : ContinuousOn (deriv lamBar) (Set.Icc 0 T) :=
    fun τ h ↦ (hlam.1 τ h).2.continuousAt.continuousWithinAt
  have hlam_c := hlam0.comp hrev hmap
  have hG_c : ContinuousOn (fun t ↦ gradJ (u t)) (Set.Icc 0 T) := hgradJ.comp_continuousOn hu_c
  have hJ_cont : Continuous J := continuous_iff_continuousAt.mpr fun v ↦ (hJ v).continuousAt
  have hlam2_c : ContinuousOn (deriv (deriv lamBar)) (Set.Icc 0 T) := by
    have heq : Set.EqOn (deriv (deriv lamBar)) (fun tau ↦ -(M *ᵥ deriv lamBar tau) +
        diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ lamBar tau) - diagSq c *ᵥ gradJ (u (T - tau)))
        (Set.Icc 0 T) := fun τ hτ ↦ by
      have hode := hlam.2.1 τ hτ; dsimp only [M, B] at hode ⊢; rw [eq_sub_of_add_eq hode]; abel
    exact (((continuousOn_mulVec M hlam1).neg.add (continuousOn_mulVec (diagSq c)
      (continuousOn_mulVec (semiDiscreteDxx w Dm) hlam0))).sub
      (continuousOn_mulVec (diagSq c) (hG_c.comp hrev hmap))).congr heq
  let L0 : ℝ → ℝ := fun t ↦ weightedInner w (lam t) (diagInvSq c *ᵥ deriv (deriv u) t +
    diagInvSq c *ᵥ (M *ᵥ deriv u t) - semiDiscreteDxx w Dm *ᵥ u t - diagInvSq c *ᵥ tildeS t)
  let L1 : ℝ → ℝ := fun t ↦ weightedInner w (lam t) (diagInvSq c *ᵥ deriv (deriv η) t +
    diagInvSq c *ᵥ (M *ᵥ deriv η t) - semiDiscreteDxx w Dm *ᵥ η t)
  have hL0_int : IntervalIntegrable L0 MeasureTheory.volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (continuousOn_weightedInner w hlam_c
      ((((continuousOn_mulVec (diagInvSq c) hu2).add (continuousOn_mulVec (diagInvSq c)
        (continuousOn_mulVec M hu1_c))).sub (continuousOn_mulVec (semiDiscreteDxx w Dm) hu_c)).sub
        (continuousOn_mulVec (diagInvSq c) hS))).integrableOn_Icc
  have hL1_int : IntervalIntegrable L1 MeasureTheory.volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (continuousOn_weightedInner w hlam_c
      (((continuousOn_mulVec (diagInvSq c) hη2).add (continuousOn_mulVec (diagInvSq c)
        (continuousOn_mulVec M hη1_c))).sub
        (continuousOn_mulVec (semiDiscreteDxx w Dm) hη_c))).integrableOn_Icc
  have hF_c : ∀ ε : ℝ, ContinuousOn (fun t ↦ J (u t + ε • η t)) (Set.Icc 0 T) := fun ε ↦
    hJ_cont.comp_continuousOn (hu_c.fun_add (hη_c.const_smul ε))
  have hsplit : ∀ ε : ℝ, semiDiscreteLagrangian w c σ Dm αL βL αR βR tildeS J T
      (fun t ↦ u t + ε • η t) lam = (∫ t in (0 : ℝ)..T, J (u t + ε • η t)) +
        ((∫ t in (0 : ℝ)..T, L0 t) + ε * ∫ t in (0 : ℝ)..T, L1 t) := fun ε ↦ by
    rw [semiDiscreteLagrangian_def]
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 T → J (u t + ε • η t) +
        weightedInner w (lam t) (diagInvSq c *ᵥ deriv (deriv (fun s ↦ u s + ε • η s)) t +
          diagInvSq c *ᵥ (M *ᵥ deriv (fun s ↦ u s + ε • η s) t) -
          semiDiscreteDxx w Dm *ᵥ (u t + ε • η t) - diagInvSq c *ᵥ tildeS t) =
          J (u t + ε • η t) + (L0 t + ε * L1 t) := by
      filter_upwards [MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume {t | ¬t ≠ T} = 0)]
        with t htT ht_uIoc
      rw [Set.uIoc_of_le hT] at ht_uIoc
      have ht_oo : t ∈ Set.Ioo 0 T := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 htT⟩
      have ht_cc : t ∈ Set.Icc 0 T := ⟨ht_oo.1.le, ht_oo.2.le⟩
      have hd1 : deriv (fun s ↦ u s + ε • η s) t = deriv u t + ε • deriv η t :=
        ((hu t ht_cc).1.hasDerivAt.add ((hη t ht_cc).1.hasDerivAt.const_smul ε)).deriv
      have hev : (fun s ↦ deriv (fun r ↦ u r + ε • η r) s) =ᶠ[nhds t]
          (fun s ↦ deriv u s + ε • deriv η s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs; exact ((hu s ⟨hs.1.le, hs.2.le⟩).1
          |>.hasDerivAt.add ((hη s ⟨hs.1.le, hs.2.le⟩).1.hasDerivAt.const_smul ε)).deriv
      have hd2 : deriv (deriv (fun s ↦ u s + ε • η s)) t =
          deriv (deriv u) t + ε • deriv (deriv η) t := by rw [hev.deriv_eq]; exact
        ((hu t ht_cc).2.hasDerivAt.add ((hη t ht_cc).2.hasDerivAt.const_smul ε)).deriv
      rw [hd1, hd2]; dsimp only [L0, L1]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
        weightedInner_add_right, weightedInner_sub_right, weightedInner_smul_right]; ring
    have hJ_int : IntervalIntegrable (fun t ↦ J (u t + ε • η t)) MeasureTheory.volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hF_c ε).integrableOn_Icc
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add hJ_int (hL0_int.add (hL1_int.const_mul ε)),
      intervalIntegral.integral_add hL0_int (hL1_int.const_mul ε),
      intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ → ℝ := fun ε t ↦ J (u t + ε • η t)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦ weightedInner w (gradJ (u t + ε • η t)) (η t)
  have hF'_c : ContinuousOn (fun p : ℝ × ℝ ↦ ‖F' p.2 p.1‖)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-1 : ℝ) 1) := by
    let D := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-1 : ℝ) 1
    have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) D := continuous_fst.continuousOn
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 + p.2 • η p.1) D :=
      (hu_c.comp hfst fun _ hp ↦ hp.1).add
        (continuous_snd.continuousOn.smul (hη_c.comp hfst fun _ hp ↦ hp.1))
    refine (continuousOn_sum_fin (α := ℝ × ℝ) _ fun i ↦ continuousOn_const.mul
      (((continuous_apply i).comp_continuousOn (hgradJ.comp_continuousOn h1)).mul
        ((continuous_apply i).comp_continuousOn (hη_c.comp hfst fun _ hp ↦ hp.1)))).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_c
  have hJ_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (x₀ := (0 : ℝ)) (s := Set.Icc (-1 : ℝ) 1) (F := F) (F' := F')
    (bound := fun _ ↦ C) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun ε ↦ ((hF_c ε).mono (by rw [Set.uIoc_of_le hT]; exact
      Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hF_c 0).integrableOn_Icc)
    ((((continuousOn_weightedInner w hG_c hη_c).congr (fun t _ ↦ by simp [F'])).mono
      (by rw [Set.uIoc_of_le hT]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      rw [Set.uIoc_of_le hT] at ht; exact hC ⟨(t, ε), ⟨⟨ht.1.le, ht.2⟩, hε⟩, rfl⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun t _ ε _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ u t + s • η t) (η t) ε := by
        simpa using ((hasDerivAt_id ε).smul_const (η t)).const_add (u t)
      dsimp only [F, F']; exact ((hJ (u t + ε • η t)).comp_hasDerivAt ε hd).congr_deriv
        (weightedInnerCLM_apply w (gradJ (u t + ε • η t)) (η t)))
  have hsum := (show HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..T, J (u t + ε • η t))
      (∫ t in (0 : ℝ)..T, weightedInner w (gradJ (u t)) (η t)) 0 from by
    simpa [F, F'] using hJ_deriv.2).fun_add (show HasDerivAt (fun ε : ℝ ↦
      (∫ t in (0 : ℝ)..T, L0 t) + ε * ∫ t in (0 : ℝ)..T, L1 t) (∫ t in (0 : ℝ)..T, L1 t) 0 from by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ t in (0 : ℝ)..T, L1 t)).const_add
      (∫ t in (0 : ℝ)..T, L0 t))
  have hibp := semiDiscrete_first_variation_ibp (σ := σ)
    hT hw hc Dm αL βL αR βR hαL hαR hG_c hη hη2 hlam.1 hlam2_c
  have hF_bd : (weightedInner w (lamBar (T - T)) (diagInvSq c *ᵥ deriv η T) +
        weightedInner w (deriv lamBar (T - T)) (diagInvSq c *ᵥ η T) +
        weightedInner w (diagInvSq c *ᵥ ((diagSq σ + B) *ᵥ lamBar (T - T))) (η T)) -
      (weightedInner w (lamBar (T - 0)) (diagInvSq c *ᵥ deriv η 0) +
        weightedInner w (deriv lamBar (T - 0)) (diagInvSq c *ᵥ η 0) +
        weightedInner w (diagInvSq c *ᵥ ((diagSq σ + B) *ᵥ lamBar (T - 0))) (η 0)) = 0 := by
    rw [sub_self, hlam.2.2.1, hlam.2.2.2, hη_ic.1, hη_ic.2]
    simp [Matrix.mulVec_zero, weightedInner_zero_left, weightedInner_zero_right]
  have hR_zero : (∫ t in (0 : ℝ)..T, weightedInner w (diagInvSq c *ᵥ (deriv (deriv lamBar)
      (T - t) + (diagSq σ + B) *ᵥ deriv lamBar (T - t) - diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ
      lamBar (T - t)) + diagSq c *ᵥ gradJ (u t))) (η t)) = 0 := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ ?_), intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hT] at ht
    have hode := hlam.2.1 (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hzero : deriv (deriv lamBar) (T - t) + (diagSq σ + B) *ᵥ deriv lamBar (T - t) -
        diagSq c *ᵥ (semiDiscreteDxx w Dm *ᵥ lamBar (T - t)) + diagSq c *ᵥ gradJ (u t) = 0 := by
      have hsub : T - (T - t) = t := by ring
      dsimp only [B] at hode ⊢; rw [hsub] at hode; rw [hode]; abel
    simp only [hzero, Matrix.mulVec_zero, weightedInner_zero_left]
  have hG_int : IntervalIntegrable (fun t ↦ weightedInner w (gradJ (u t)) (η t))
      MeasureTheory.volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (continuousOn_weightedInner w hG_c hη_c).integrableOn_Icc
  have hzero_deriv : (∫ t in (0 : ℝ)..T, weightedInner w (gradJ (u t)) (η t)) +
      ∫ t in (0 : ℝ)..T, L1 t = 0 := by
    have heq : (∫ t in (0 : ℝ)..T, weightedInner w (gradJ (u t)) (η t) + L1 t) = 0 + 0 := by
      dsimp only [L1, lam, M]; rw [hibp, hF_bd, hR_zero]
    rw [← intervalIntegral.integral_add hG_int hL1_int, heq]; norm_num
  change HasDerivAt (fun ε : ℝ ↦ semiDiscreteLagrangian w c σ Dm αL βL αR βR tildeS J T
    (fun t ↦ u t + ε • η t) lam) 0 0
  rw [funext hsplit]; exact hsum.congr_deriv hzero_deriv
private theorem adjoint_as_forward {N p : ℕ} {T : ℝ} (hN : 2 ≤ N) {x w c σ : Fin N → ℝ}
    {Dm Dp : Matrix (Fin N) (Fin N) ℝ} (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm)
    {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0) {gradJ : ℝ → Fin N → ℝ}
    (hgradJ : ContinuousOn gradJ (Set.Icc 0 T)) {lamBar : ℝ → Fin N → ℝ}
    (hsol : IsSemiDiscreteAdjointSol T w c σ Dm αL βL αR βR gradJ lamBar) :
    let S_adj : ℝ → Fin N → ℝ := fun s ↦ -(diagSq c *ᵥ gradJ (T - s))
    ContinuousOn S_adj (Set.Icc 0 T) ∧ IsSemiDiscreteForwardSol T w c σ Dm Dp αL βL αR βR 1 (-1)
      S_adj (fun _ ↦ 0) (fun _ ↦ 0) 0 0 lamBar := by
  refine ⟨(continuousOn_mulVec (diagSq c) (hgradJ.comp (continuous_sub_left T).continuousOn
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)).neg,
    (semiDiscreteForward_iff_compact hN hdp hαL hαR).mpr ?_⟩
  rw [show semiDiscreteTildeS w c αL αR (fun s ↦ -(diagSq c *ᵥ gradJ (T - s)))
      (fun _ ↦ 0) (fun _ ↦ 0) = fun s ↦ -(diagSq c *ᵥ gradJ (T - s)) from
    funext fun t ↦ semiDiscreteTildeS_homog w c αL αR _ t]
  exact isSemiDiscreteAdjointSol_iff_compact.mp hsol
/-- Damped energy bound for the semi-discrete adjoint equation, including the wave-speed factor
$\mathbf{c}$ on the objective gradient $\nabla \mathbf{J}$. -/
theorem semiDiscrete_adjoint_energy_damped_bound {N p : ℕ} {T : ℝ} (hN : 2 ≤ N)
    {x w c σ : Fin N → ℝ} {Dm Dp : Matrix (Fin N) (Fin N) ℝ}
    (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm) (hc : ∀ i, c i ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0) (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR)
    {gradJ : ℝ → Fin N → ℝ} (hgradJ : ContinuousOn gradJ (Set.Icc 0 T)) {lamBar : ℝ → Fin N → ℝ}
    (hsol : IsSemiDiscreteAdjointSol T w c σ Dm αL βL αR βR gradJ lamBar)
    {tau : ℝ} (htau : tau ∈ Set.Icc 0 T) :
    semiDiscreteAdjointEnergy w c Dm lamBar tau +
        ∫ s in (0 : ℝ)..tau, semiDiscreteAdjointBT N αL βL αR βR lamBar s ≤
      semiDiscreteAdjointEnergy w c Dm lamBar 0 + (2 * sInf (Set.range fun i ↦ σ i ^ 2))⁻¹ *
          ∫ s in (0 : ℝ)..tau, weightedNormSq w (Matrix.diagonal c *ᵥ gradJ (T - s)) ∧
    semiDiscreteAdjointEnergy w c Dm lamBar tau ≤
      semiDiscreteAdjointEnergy w c Dm lamBar 0 + (2 * sInf (Set.range fun i ↦ σ i ^ 2))⁻¹ *
          ∫ s in (0 : ℝ)..tau, weightedNormSq w (Matrix.diagonal c *ᵥ gradJ (T - s)) := by
  obtain ⟨hS_cont, hf⟩ := adjoint_as_forward hN hdp hαL hαR hgradJ hsol
  have hres := semiDiscrete_energy_damped_bound hN hdp hc hσ hαL hαR hL hR hS_cont hf htau
  have hnorm_eq : ∀ s, weightedNormSq w (diagInv c *ᵥ (-(diagSq c *ᵥ gradJ (T - s)))) =
      weightedNormSq w (Matrix.diagonal c *ᵥ gradJ (T - s)) := fun s ↦ by
    rw [Matrix.mulVec_neg, diagInv_mulVec_diagSq hc, weightedNormSq_def, weightedInner_def]
    simp only [Pi.neg_apply, neg_mul_neg]; rfl
  simp only [semiDiscreteAdjointEnergy_def, semiDiscreteAdjointBT_def]
  simpa only [hnorm_eq] using hres
/-- Square-root energy bound for the semi-discrete adjoint equation, including the wave-speed
factor $\mathbf{c}$ on the objective gradient $\nabla \mathbf{J}$. -/
theorem semiDiscrete_adjoint_sqrt_energy_bound {N p : ℕ} {T : ℝ} (hN : 2 ≤ N)
    {x w c σ : Fin N → ℝ} {Dm Dp : Matrix (Fin N) (Fin N) ℝ}
    (hdp : IsDPSBPOperator (polySubspace p) x w Dp Dm) (hc : ∀ i, c i ≠ 0) {αL βL αR βR : ℝ}
    (hαL : αL ≠ 0) (hαR : αR ≠ 0) (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR)
    {gradJ : ℝ → Fin N → ℝ} (hgradJ : ContinuousOn gradJ (Set.Icc 0 T)) {lamBar : ℝ → Fin N → ℝ}
    (hsol : IsSemiDiscreteAdjointSol T w c σ Dm αL βL αR βR gradJ lamBar)
    {tau : ℝ} (htau : tau ∈ Set.Icc 0 T) :
    let γh := sInf ((fun s ↦
      (weightedNormSq w (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ deriv lamBar s)) +
        semiDiscreteAdjointBT N αL βL αR βR lamBar s) /
        (2 * semiDiscreteAdjointEnergy w c Dm lamBar s)) '' Set.Icc 0 tau)
    0 ≤ γh ∧ Real.sqrt (semiDiscreteAdjointEnergy w c Dm lamBar tau) ≤ Real.exp (-γh * tau) *
      (Real.sqrt (semiDiscreteAdjointEnergy w c Dm lamBar 0) +
        ∫ s in (0 : ℝ)..tau,
          Real.exp (γh * s) * weightedNorm w (Matrix.diagonal c *ᵥ gradJ (T - s))) := by
  obtain ⟨hS_cont, hf⟩ := adjoint_as_forward hN hdp hαL hαR hgradJ hsol
  have hres := semiDiscrete_sqrt_energy_bound hN hdp hc hαL hαR hL hR hS_cont hf htau
  have hnorm_eq : ∀ s, weightedNorm w (diagInv c *ᵥ (-(diagSq c *ᵥ gradJ (T - s)))) =
      weightedNorm w (Matrix.diagonal c *ᵥ gradJ (T - s)) := fun s ↦ by
    rw [Matrix.mulVec_neg, diagInv_mulVec_diagSq hc, weightedNorm_def, weightedNormSq_def,
      weightedInner_def]; simp only [Pi.neg_apply, neg_mul_neg]; rfl
  simp only [semiDiscreteAdjointEnergy_def, semiDiscreteAdjointBT_def]
  simpa only [hnorm_eq] using hres
end AdjointProblem

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses
/-- Non-vacuity witness: the damped constant-in-space exponential mode $u(t, i) = e^{-t}$ on
$[0, 1]$ solves the homogeneous semi-discrete forward system on the trapezoidal DP-SBP grid with
strictly positive initial energy and strict energy decay. -/
theorem trapezoidal_constant_mode_witness :
    let u : ℝ → Fin 2 → ℝ := fun t _ ↦ Real.exp (-t)
    IsSemiDiscreteForwardSol 1 trapezoidalWeights (fun _ ↦ 1) (fun _ ↦ 1)
      trapezoidalDiff trapezoidalDiff (-1) 0 1 0 1 (-1)
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) u ∧
      0 < semiDiscreteEnergy trapezoidalWeights (fun _ ↦ 1) trapezoidalDiff u 0 ∧
      semiDiscreteEnergy trapezoidalWeights (fun _ ↦ 1) trapezoidalDiff u 1 <
        semiDiscreteEnergy trapezoidalWeights (fun _ ↦ 1) trapezoidalDiff u 0 := by
  intro u
  have hd_u : ∀ t, HasDerivAt u (fun _ ↦ -Real.exp (-t)) t := fun t ↦
    hasDerivAt_pi.2 fun _ ↦ by simpa using (hasDerivAt_id t).neg.exp
  have hderiv_u : ∀ t, deriv u t = fun _ ↦ -Real.exp (-t) := fun t ↦ (hd_u t).deriv
  have hd_du : ∀ t, HasDerivAt (deriv u) (fun _ ↦ Real.exp (-t)) t := fun t ↦ by
    rw [show deriv u = fun s _ ↦ -Real.exp (-s) from funext hderiv_u]
    exact hasDerivAt_pi.2 fun _ ↦ by simpa [Pi.neg_apply] using ((hasDerivAt_id t).neg.exp).fun_neg
  have hdm_u : ∀ t, trapezoidalDiff *ᵥ u t = 0 := fun t ↦ by
    ext i; rw [trapezoidalDiff_def]; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
  have hsol : IsSemiDiscreteForwardSol 1 trapezoidalWeights (fun _ ↦ 1) (fun _ ↦ 1)
      trapezoidalDiff trapezoidalDiff (-1) 0 1 0 1 (-1)
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) u := by
    refine ⟨fun t _ ↦ ⟨(hd_u t).differentiableAt, (hd_du t).differentiableAt⟩, fun t _ ↦ ?_,
      by ext i; simp [u], by rw [hderiv_u 0]; ext i; simp⟩
    rw [(hd_du t).deriv, hderiv_u t, semiDiscreteRHS_def, hdm_u t]
    simp only [Matrix.mulVec_zero, add_zero, zero_add, zero_div, zero_smul, inv_neg, inv_one,
      mul_zero, sub_zero, one_smul, neg_smul, diagSq_mulVec]
    ext i; simp only [Pi.add_apply, Pi.zero_apply, neg_zero, add_zero]; ring
  have hE0 : semiDiscreteEnergy trapezoidalWeights (fun _ ↦ 1) trapezoidalDiff u 0 = 1 / 2 := by
    rw [semiDiscreteEnergy_def, hderiv_u 0, hdm_u 0, trapezoidalWeights_def]; simp only [
      weightedNormSq_def, weightedInner_def, diagInv_mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul, mul_neg, neg_mul, neg_neg,
      Pi.zero_apply]; norm_num
  have hE1 : semiDiscreteEnergy trapezoidalWeights (fun _ ↦ 1) trapezoidalDiff u 1 =
      (1 / 2 : ℝ) * (Real.exp (-1)) ^ 2 := by
    rw [semiDiscreteEnergy_def, hderiv_u 1, hdm_u 1, trapezoidalWeights_def]; simp only [
      weightedNormSq_def, weightedInner_def, diagInv_mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul, mul_neg, neg_mul, neg_neg,
      Pi.zero_apply]; ring
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsq_lt : (Real.exp (-1)) ^ 2 < 1 :=
    sq_lt_one_iff_abs_lt_one _ |>.mpr (by rw [abs_of_pos (Real.exp_pos _)]; exact hexp_lt)
  refine ⟨hsol, by linarith, by rw [hE0, hE1]; linarith⟩
end Witnesses

end Papers.arxiv_2603_17014
