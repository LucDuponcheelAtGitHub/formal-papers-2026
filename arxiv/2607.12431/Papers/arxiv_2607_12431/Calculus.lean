module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, "Local Maxima of the Entrywise
   $\ell_4$ Norm on the Orthogonal Group", arXiv:2607.12431 (v2),
   https://arxiv.org/abs/2607.12431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2607_12431.Objective
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# First- and Second-Order Calculus on $\mathrm{O}(r)$ for the $\ell_4^4$ Objective

This module develops the one-parameter exponential-curve calculus on the real orthogonal group
$\mathrm{O}(r)$ needed to characterize stationary points and rule out non-permutation local maxima
of $f_r(Q) = \sum_{i,j=1}^r q_{ij}^4$, formalized under standard Lean axioms.

## Main declarations

* `exp_smul_mem_orthogonalGroup`, `mul_exp_smul_mem_orthogonalGroup`, `continuous_mul_exp_smul`:
  feasibility and continuity of exponential curves $t \mapsto Q e^{t\Omega}$ on $\mathrm{O}(r)$
  for skew-symmetric $\Omega$.
* `hasDerivAt_mul_exp_smul`, `hasDerivAt_mul_exp_smul_mul`, `hasDerivAt_l4FourthPower_curve`,
  `deriv_l4FourthPower_curve_zero`: first derivatives of $Q e^{t\Omega}$, $Q e^{t\Omega}\Omega$,
  and $f_r(Q e^{t\Omega})$.
* `IsStationary`, `isStationary_iff_isSymm`, `isLocalMaxOn_imp_isStationary`: characterization of
  first-order stationarity on $\mathrm{O}(r)$ as symmetry of $A(Q) = Q^\top Q^{\circ 3}$, and
  necessity for local maximizers.
* `hasDerivAt_deriv_l4FourthPower_curve_zero`, `secondDeriv_l4FourthPower_curve_zero`,
  `iteratedDeriv_two_l4FourthPower_curve_zero`, `l4FourthPower_curve_taylor`,
  `exists_pos_nhds_l4FourthPower_curve_gt_of_riemannianHessian_pos`,
  `riemannianHessian_nonpos_of_isLocalMaxOn`,
  `not_isLocalMaxOn_of_isStationary_of_riemannianHessian_pos`: exact second-variation formula
  $f_r''(0) = 4\mathcal{H}_Q(\Omega)$, second-order Taylor expansion at $t = 0$, and the
  second-order local-maximum obstruction.
* `givensRot`, `givensRot_mem_orthogonalGroup`, `givens_first_deriv`, `givens_second_deriv`:
  two-column Givens rotation sanity check for first and second derivatives at $t = 0$.

## Source correspondence

* Section 4: `IsStationary`, `isStationary_iff_isSymm`, `givensRot`,
  `givensRot_mem_orthogonalGroup`, `givens_first_deriv`, `givens_second_deriv`.
* Section 5 and Sections 6.3–6.4: `hasDerivAt_deriv_l4FourthPower_curve_zero`,
  `secondDeriv_l4FourthPower_curve_zero`, `l4FourthPower_curve_taylor`,
  `exists_pos_nhds_l4FourthPower_curve_gt_of_riemannianHessian_pos`,
  `riemannianHessian_nonpos_of_isLocalMaxOn`,
  `not_isLocalMaxOn_of_isStationary_of_riemannianHessian_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2607_12431

open scoped Topology Matrix

variable {r : ℕ}

/-! ### Feasible exponential curves on $\mathrm{O}(r)$ -/

/-- For any skew-symmetric matrix $\Omega$ and real $t$, $\exp(t\Omega)$ lies in $\mathrm{O}(r)$.
-/
theorem exp_smul_mem_orthogonalGroup {Ω : Matrix (Fin r) (Fin r) ℝ} (hΩ : IsSkewSymm Ω)
    (t : ℝ) : NormedSpace.exp (t • Ω) ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, Matrix.transpose_smul, hΩ.eq,
    smul_neg, Matrix.exp_mul_exp_neg]

/-- For $Q \in \mathrm{O}(r)$ and skew-symmetric $\Omega$, the exponential curve
$t \mapsto Q\exp(t\Omega)$ stays in $\mathrm{O}(r)$. -/
theorem mul_exp_smul_mem_orthogonalGroup {Q Ω : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hΩ : IsSkewSymm Ω) (t : ℝ) :
    Q * NormedSpace.exp (t • Ω) ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
  Submonoid.mul_mem _ hQ (exp_smul_mem_orthogonalGroup hΩ t)

/-! ### Derivatives of matrix exponential curves -/

/-- Derivative of the exponential curve $u \mapsto Q \exp(u\Omega)$. -/
theorem hasDerivAt_mul_exp_smul (Q Ω : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Q * NormedSpace.exp (u • Ω))
      (Q * NormedSpace.exp (t • Ω) * Ω) t := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [Matrix.mul_assoc] using! (hasDerivAt_exp_smul_const Ω t).const_mul Q

/-- Derivative of $u \mapsto Q \exp(u\Omega) \Omega$. -/
theorem hasDerivAt_mul_exp_smul_mul (Q Ω : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Q * NormedSpace.exp (u • Ω) * Ω)
      (Q * NormedSpace.exp (t • Ω) * (Ω * Ω)) t := by
  rw [← Matrix.mul_assoc (Q * NormedSpace.exp (t • Ω)) Ω Ω]
  open scoped Matrix.Norms.Frobenius in
  simpa using! HasDerivAt.mul_const (by simpa using! hasDerivAt_mul_exp_smul Q Ω t) Ω

section EntryCLM

open scoped Matrix.Norms.Frobenius

private def entryLinear (k l : Fin r) : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] ℝ where
  toFun A := A k l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def entryCLM (k l : Fin r) : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ :=
  (entryLinear k l).mkContinuous 1 fun A ↦ by
    simpa [entryLinear] using! Matrix.norm_apply_le_frobenius_norm A k l

end EntryCLM

private theorem hasDerivAt_entry_comp {f : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {f' : Matrix (Fin r) (Fin r) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (k l : Fin r) :
    HasDerivAt (fun u : ℝ ↦ f u k l) (f' k l) t := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [Function.comp_def, entryCLM, entryLinear, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk] using!
    (entryCLM k l).hasFDerivAt.comp_hasDerivAt t (by simpa using! hf)

private theorem hasDerivAt_mul_exp_smul_apply (Q Ω : Matrix (Fin r) (Fin r) ℝ) (t : ℝ)
    (k l : Fin r) :
    HasDerivAt (fun u : ℝ ↦ (Q * NormedSpace.exp (u • Ω)) k l)
      ((Q * NormedSpace.exp (t • Ω) * Ω) k l) t :=
  hasDerivAt_entry_comp (hasDerivAt_mul_exp_smul Q Ω t) k l

private theorem hasDerivAt_mul_exp_smul_mul_apply (Q Ω : Matrix (Fin r) (Fin r) ℝ) (t : ℝ)
    (k l : Fin r) :
    HasDerivAt (fun u : ℝ ↦ (Q * NormedSpace.exp (u • Ω) * Ω) k l)
      ((Q * NormedSpace.exp (t • Ω) * (Ω * Ω)) k l) t :=
  hasDerivAt_entry_comp (hasDerivAt_mul_exp_smul_mul Q Ω t) k l

/-- The exponential curve $t \mapsto Q \exp(t\Omega)$ is continuous on $\mathbb{R}$. -/
theorem continuous_mul_exp_smul (Q Ω : Matrix (Fin r) (Fin r) ℝ) :
    Continuous (fun t : ℝ ↦ Q * NormedSpace.exp (t • Ω)) := by
  refine continuous_pi fun k ↦ continuous_pi fun l ↦ continuous_iff_continuousAt.mpr fun t ↦ ?_
  exact (hasDerivAt_mul_exp_smul_apply Q Ω t k l).continuousAt

/-- First derivative of $u \mapsto f_r(Q \exp(u\Omega))$ at any $t \in \mathbb{R}$. -/
theorem hasDerivAt_l4FourthPower_curve (Q Ω : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (u • Ω)))
      (4 * ∑ k : Fin r, ∑ l : Fin r,
        (Q * NormedSpace.exp (t • Ω)) k l ^ 3 *
          (Q * NormedSpace.exp (t • Ω) * Ω) k l) t := by
  have hterm : ∀ k l : Fin r,
      HasDerivAt (fun u : ℝ ↦ ((Q * NormedSpace.exp (u • Ω)) k l) ^ 4)
        (4 * ((Q * NormedSpace.exp (t • Ω)) k l ^ 3 *
          (Q * NormedSpace.exp (t • Ω) * Ω) k l)) t := by
    intro k l
    simpa [mul_assoc] using! ((hasDerivAt_mul_exp_smul_apply Q Ω t k l).fun_pow 4)
  have hsum :
      HasDerivAt (fun u : ℝ ↦ ∑ k : Fin r, ∑ l : Fin r,
          ((Q * NormedSpace.exp (u • Ω)) k l) ^ 4)
        (∑ k : Fin r, ∑ l : Fin r,
          4 * ((Q * NormedSpace.exp (t • Ω)) k l ^ 3 *
            (Q * NormedSpace.exp (t • Ω) * Ω) k l)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm k l
  simpa only [l4FourthPower_def, Finset.mul_sum] using! hsum

private theorem sum_cube_mul_eq_trace (Q M : Matrix (Fin r) (Fin r) ℝ) :
    ∑ k : Fin r, ∑ l : Fin r, Q k l ^ 3 * (Q * M) k l =
      ((stationarityMatrix Q)ᵀ * M).trace := by
  have htr : ((stationarityMatrix Q)ᵀ * M).trace =
      ((entrywiseCube Q)ᵀ * (Q * M)).trace := by
    rw [stationarityMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, entrywiseCube_apply]
  exact Finset.sum_comm

/-- First derivative of $u \mapsto f_r(Q \exp(u\Omega))$ at $t = 0$. -/
theorem deriv_l4FourthPower_curve_zero (Q Ω : Matrix (Fin r) (Fin r) ℝ) :
    deriv (fun u : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (u • Ω))) 0 =
      4 * ((stationarityMatrix Q)ᵀ * Ω).trace := by
  rw [(hasDerivAt_l4FourthPower_curve Q Ω 0).deriv]
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
  rw [sum_cube_mul_eq_trace]

/-! ### First-order stationarity -/

/-- A matrix $Q$ is first-order stationary for $f_r$ along skew-symmetric exponential curves if the
directional derivative at $t = 0$ vanishes for every skew-symmetric $\Omega$. -/
def IsStationary (Q : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ Ω : Matrix (Fin r) (Fin r) ℝ, IsSkewSymm Ω →
    deriv (fun t : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (t • Ω))) 0 = 0

/-- Unfolding equivalence for `IsStationary`. -/
theorem isStationary_def (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsStationary Q ↔
      ∀ Ω : Matrix (Fin r) (Fin r) ℝ, IsSkewSymm Ω →
        deriv (fun t : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (t • Ω))) 0 = 0 :=
  Iff.rfl

private theorem trace_transpose_mul_self (B : Matrix (Fin r) (Fin r) ℝ) :
    (Bᵀ * B).trace = ∑ k : Fin r, ∑ l : Fin r, (B k l) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- A matrix $Q$ is stationary if and only if its stationarity matrix $A(Q) = Q^\top Q^{\circ 3}$
is symmetric. -/
theorem isStationary_iff_isSymm (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsStationary Q ↔ (stationarityMatrix Q).IsSymm := by
  rw [isStationary_def]
  simp_rw [deriv_l4FourthPower_curve_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · intro h
    set A := stationarityMatrix Q
    have hΩ : IsSkewSymm (A - Aᵀ) := by
      rw [isSkewSymm_iff, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
    have htr0 : (Aᵀ * (A - Aᵀ)).trace = 0 := h (A - Aᵀ) hΩ
    have htr_other : (A * (A - Aᵀ)).trace = -(Aᵀ * (A - Aᵀ)).trace := by
      calc
        (A * (A - Aᵀ)).trace = ((A * (A - Aᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = ((A - Aᵀ)ᵀ * Aᵀ).trace := by rw [Matrix.transpose_mul]
        _ = (-(A - Aᵀ) * Aᵀ).trace := by rw [hΩ.eq]
        _ = -((A - Aᵀ) * Aᵀ).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
        _ = -(Aᵀ * (A - Aᵀ)).trace := by rw [Matrix.trace_mul_comm]
    have hsq0 : ∑ k : Fin r, ∑ l : Fin r, ((A - Aᵀ) k l) ^ 2 = 0 := by
      rw [← trace_transpose_mul_self (A - Aᵀ), hΩ.eq]
      calc
        (-(A - Aᵀ) * (A - Aᵀ)).trace = ((Aᵀ - A) * (A - Aᵀ)).trace := by rw [neg_sub]
        _ = (Aᵀ * (A - Aᵀ) - A * (A - Aᵀ)).trace := by rw [Matrix.sub_mul]
        _ = (Aᵀ * (A - Aᵀ)).trace - (A * (A - Aᵀ)).trace := Matrix.trace_sub _ _
        _ = 0 := by rw [htr_other, htr0, neg_zero, sub_zero]
    have hzero : ∀ k l : Fin r, ((A - Aᵀ) k l) ^ 2 = 0 := by
      intro k l
      have hrow : ∑ l' : Fin r, ((A - Aᵀ) k l') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
          Finset.sum_nonneg fun l' _ ↦ sq_nonneg _).mp hsq0 k (Finset.mem_univ k)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ sq_nonneg _).mp hrow
        l (Finset.mem_univ l)
    rw [Matrix.IsSymm]
    ext k l
    have hkl : (A - Aᵀ) k l = 0 := sq_eq_zero_iff.mp (hzero k l)
    exact (sub_eq_zero.mp hkl).symm
  · intro hA Ω hΩ
    have hsym : ((stationarityMatrix Q)ᵀ * Ω).trace =
        -((stationarityMatrix Q)ᵀ * Ω).trace := by
      calc
        ((stationarityMatrix Q)ᵀ * Ω).trace = (stationarityMatrix Q * Ω).trace := by
          rw [hA.eq]
        _ = ((stationarityMatrix Q * Ω)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (Ωᵀ * (stationarityMatrix Q)ᵀ).trace := by rw [Matrix.transpose_mul]
        _ = (-Ω * stationarityMatrix Q).trace := by rw [hΩ.eq, hA.eq]
        _ = -((Ω * stationarityMatrix Q).trace) := by rw [Matrix.neg_mul, Matrix.trace_neg]
        _ = -((stationarityMatrix Q * Ω).trace) := by rw [Matrix.trace_mul_comm]
        _ = -((stationarityMatrix Q)ᵀ * Ω).trace := by rw [hA.eq]
    linarith

private theorem isLocalMax_l4FourthPower_curve_of_isLocalMaxOn
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hmax : IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q)
    {Ω : Matrix (Fin r) (Fin r) ℝ} (hΩ : IsSkewSymm Ω) :
    IsLocalMax (fun t : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (t • Ω))) 0 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ Q * NormedSpace.exp (t • Ω)) 0 :=
    (continuous_mul_exp_smul Q Ω).continuousAt
  have h0 : Q * NormedSpace.exp ((0 : ℝ) • Ω) = Q := by simp
  have htend : Filter.Tendsto (fun t : ℝ ↦ Q * NormedSpace.exp (t • Ω)) (𝓝 0)
      (𝓝[Matrix.orthogonalGroup (Fin r) ℝ] Q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [h0] using hcont.tendsto
    · exact Filter.Eventually.of_forall (mul_exp_smul_mem_orthogonalGroup hQ hΩ)
  have hev := htend.eventually hmax
  simpa only [IsLocalMax, IsMaxFilter, h0] using hev

/-- Every local maximizer of `l4FourthPower` on $\mathrm{O}(r)$ is first-order stationary. -/
theorem isLocalMaxOn_imp_isStationary {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hmax : IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q) :
    IsStationary Q := by
  intro Ω hΩ
  exact (isLocalMax_l4FourthPower_curve_of_isLocalMaxOn hQ hmax hΩ).deriv_eq_zero

/-! ### Second-order formula and local-maximum obstruction -/

/-- Derivative at $t = 0$ of the first derivative of $u \mapsto f_r(Q \exp(u\Omega))$. -/
theorem hasDerivAt_deriv_l4FourthPower_curve_zero (Q Ω : Matrix (Fin r) (Fin r) ℝ) :
    HasDerivAt (deriv (fun u : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (u • Ω))))
      (12 * (∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * Ω) k l ^ 2) +
        4 * ((stationarityMatrix Q)ᵀ * (Ω * Ω)).trace) 0 := by
  have heq : deriv (fun u : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (u • Ω))) =
      fun t : ℝ ↦ 4 * ∑ k : Fin r, ∑ l : Fin r,
        (Q * NormedSpace.exp (t • Ω)) k l ^ 3 *
          (Q * NormedSpace.exp (t • Ω) * Ω) k l := by
    ext t
    exact (hasDerivAt_l4FourthPower_curve Q Ω t).deriv
  rw [heq]
  have hterm : ∀ k l : Fin r,
      HasDerivAt
        (fun t : ℝ ↦ (Q * NormedSpace.exp (t • Ω)) k l ^ 3 *
          (Q * NormedSpace.exp (t • Ω) * Ω) k l)
        (3 * (Q k l) ^ 2 * (Q * Ω) k l ^ 2 +
          (Q k l) ^ 3 * (Q * (Ω * Ω)) k l) 0 := by
    intro k l
    have hA : HasDerivAt (fun t : ℝ ↦ (Q * NormedSpace.exp (t • Ω)) k l)
        ((Q * Ω) k l) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using
        hasDerivAt_mul_exp_smul_apply Q Ω 0 k l
    have hB : HasDerivAt (fun t : ℝ ↦ (Q * NormedSpace.exp (t • Ω) * Ω) k l)
        ((Q * (Ω * Ω)) k l) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using
        hasDerivAt_mul_exp_smul_mul_apply Q Ω 0 k l
    have hA3 : HasDerivAt (fun t : ℝ ↦ (Q * NormedSpace.exp (t • Ω)) k l ^ 3)
        (3 * (Q k l) ^ 2 * (Q * Ω) k l) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using! hA.fun_pow 3
    convert! hA3.mul hB using 1
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
    ring
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ 4 * ∑ k : Fin r, ∑ l : Fin r,
          (Q * NormedSpace.exp (t • Ω)) k l ^ 3 *
            (Q * NormedSpace.exp (t • Ω) * Ω) k l)
        (4 * ∑ k : Fin r, ∑ l : Fin r,
          (3 * (Q k l) ^ 2 * (Q * Ω) k l ^ 2 +
            (Q k l) ^ 3 * (Q * (Ω * Ω)) k l)) 0 := by
    simpa using! (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm k l).const_mul 4
  have hval :
      4 * ∑ k : Fin r, ∑ l : Fin r,
          (3 * (Q k l) ^ 2 * (Q * Ω) k l ^ 2 + (Q k l) ^ 3 * (Q * (Ω * Ω)) k l) =
        12 * (∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * Ω) k l ^ 2) +
          4 * ((stationarityMatrix Q)ᵀ * (Ω * Ω)).trace := by
    have hsplit :
        ∑ k : Fin r, ∑ l : Fin r,
            (3 * (Q k l) ^ 2 * (Q * Ω) k l ^ 2 + (Q k l) ^ 3 * (Q * (Ω * Ω)) k l) =
          3 * (∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * Ω) k l ^ 2) +
            ∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 3 * (Q * (Ω * Ω)) k l := by
      simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsplit, sum_cube_mul_eq_trace Q (Ω * Ω)]
    ring
  exact hval ▸ hsum

private theorem trace_stationarityMatrix_mul_sq_of_isStationary
    {Q Ω : Matrix (Fin r) (Fin r) ℝ} (hstat : IsStationary Q) (hΩ : IsSkewSymm Ω) :
    ((stationarityMatrix Q)ᵀ * (Ω * Ω)).trace =
      -(stationarityMatrix Q * Ωᵀ * Ω).trace := by
  have hsym : (stationarityMatrix Q).IsSymm := (isStationary_iff_isSymm Q).mp hstat
  rw [hsym.eq]
  calc
    (stationarityMatrix Q * (Ω * Ω)).trace =
        (stationarityMatrix Q * (-Ωᵀ * Ω)).trace := by rw [hΩ.eq, neg_neg]
    _ = (-(stationarityMatrix Q * (Ωᵀ * Ω))).trace := by
      rw [Matrix.neg_mul, Matrix.mul_neg]
    _ = -(stationarityMatrix Q * Ωᵀ * Ω).trace := by
      rw [Matrix.trace_neg, Matrix.mul_assoc]

/-- At a stationary point $Q$ and skew-symmetric $\Omega$, the second derivative of
$u \mapsto f_r(Q \exp(u\Omega))$ at $0$ equals $4 \mathcal{H}_Q(\Omega)$. -/
theorem secondDeriv_l4FourthPower_curve_zero {Q Ω : Matrix (Fin r) (Fin r) ℝ}
    (hstat : IsStationary Q) (hΩ : IsSkewSymm Ω) :
    deriv (deriv (fun u : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (u • Ω)))) 0 =
      4 * riemannianHessian Q Ω := by
  rw [(hasDerivAt_deriv_l4FourthPower_curve_zero Q Ω).deriv,
    trace_stationarityMatrix_mul_sq_of_isStationary hstat hΩ, riemannianHessian_def]
  ring

/-- Iterated second derivative form of `secondDeriv_l4FourthPower_curve_zero`. -/
theorem iteratedDeriv_two_l4FourthPower_curve_zero {Q Ω : Matrix (Fin r) (Fin r) ℝ}
    (hstat : IsStationary Q) (hΩ : IsSkewSymm Ω) :
    iteratedDeriv 2 (fun u : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (u • Ω))) 0 =
      4 * riemannianHessian Q Ω := by
  rw [iteratedDeriv_eq_iterate]
  exact secondDeriv_l4FourthPower_curve_zero hstat hΩ

/-- Second-order Peano Taylor expansion of $t \mapsto f_r(Q \exp(t\Omega))$ at $t = 0$ for a
stationary matrix $Q$ and skew-symmetric $\Omega$. -/
theorem l4FourthPower_curve_taylor {Q Ω : Matrix (Fin r) (Fin r) ℝ}
    (hstat : IsStationary Q) (hΩ : IsSkewSymm Ω) :
    (fun t : ℝ ↦ l4FourthPower (Q * NormedSpace.exp (t • Ω)) - l4FourthPower Q -
      2 * riemannianHessian Q Ω * t ^ 2) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ l4FourthPower (Q * NormedSpace.exp (t • Ω))
  let H : ℝ := riemannianHessian Q Ω
  let h : ℝ → ℝ := fun t ↦ f t - l4FourthPower Q - 2 * H * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ deriv f t - 4 * H * t
  have hf' : ∀ t : ℝ, HasDerivAt f (deriv f t) t := fun t ↦
    (hasDerivAt_l4FourthPower_curve Q Ω t).differentiableAt.hasDerivAt
  have hh' : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hq : HasDerivAt (fun u : ℝ ↦ 2 * H * u ^ 2) (4 * H * t) t := by
      convert! ((hasDerivAt_pow 2 t).const_mul (2 * H)) using 1
      ring
    simpa only [h, h'] using! ((hf' t).sub_const (l4FourthPower Q)).sub hq
  have hh0 : h 0 = 0 := by
    simp [h, f]
  have hf''0 : HasDerivAt (deriv f) (4 * H) 0 := by
    have h0 := hasDerivAt_deriv_l4FourthPower_curve_zero Q Ω
    rwa [trace_stationarityMatrix_mul_sq_of_isStationary hstat hΩ,
      show 12 * (∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * Ω) k l ^ 2) +
          4 * -(stationarityMatrix Q * Ωᵀ * Ω).trace = 4 * H by
        rw [show H = riemannianHessian Q Ω from rfl, riemannianHessian_def]
        ring] at h0
  have ho : h' =o[𝓝 (0 : ℝ)] id := by
    have hderiv := hf''0.isLittleO
    have h0 : deriv f 0 = 0 := hstat Ω hΩ
    simpa only [h', h0, zero_add, sub_zero, smul_eq_mul, mul_comm (4 * H),
      ← mul_assoc] using! hderiv
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  intro c hc
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (ho hc)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδpos, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  change |h t| ≤ c * |t ^ 2|
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hq : ∀ u ∈ Set.Ioo t 0, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := fun u _ ↦ by
      simpa using! hasDerivAt_pow 2 u
    have hhc : ContinuousOn h (Set.Icc t 0) :=
      continuous_iff_continuousAt.mpr (fun u ↦ (hh' u).continuousAt) |>.continuousOn
    have hqc : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Icc t 0) :=
      (continuous_pow 2).continuousOn
    obtain ⟨u, hu, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h h' ht_neg hhc
      (fun u _ ↦ hh' u) (fun x : ℝ ↦ x ^ 2) (fun u ↦ 2 * u) hqc hq
    have hu_lt : |u| < δ := by
      have h1 : -t < δ := by
        rw [abs_of_neg ht_neg] at ht
        exact ht
      have h2 : |u| = -u := abs_of_neg hu.2
      linarith [hu.1]
    have hu_dist : dist u 0 < δ := by
      simpa only [Real.dist_eq, sub_zero] using hu_lt
    have hbound : |h' u| ≤ c * |u| := by
      simpa only [id_eq, Real.norm_eq_abs] using hδ hu_dist
    have hcmvt : t ^ 2 * |h' u| = |h t| * (2 * |u|) := by
      have heq : -(t ^ 2) * h' u = -(h t) * (2 * u) := by
        simpa only [zero_pow two_ne_zero, zero_sub, hh0] using hratio
      have heq' : t ^ 2 * h' u = h t * (2 * u) := by linarith
      have habs := congrArg abs heq'
      simpa only [abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using habs
    have hu_pos : 0 < |u| := abs_pos.mpr hu.2.ne
    have h2 : 2 * |h t| * |u| ≤ c * |t ^ 2| * |u| := by
      calc
        2 * |h t| * |u| = |h t| * (2 * |u|) := by ring
        _ = t ^ 2 * |h' u| := hcmvt.symm
        _ ≤ t ^ 2 * (c * |u|) := mul_le_mul_of_nonneg_left hbound (sq_nonneg t)
        _ = c * |t ^ 2| * |u| := by rw [abs_of_nonneg (sq_nonneg t)]; ring
    have h2' : 2 * |h t| ≤ c * |t ^ 2| := le_of_mul_le_mul_right h2 hu_pos
    linarith [abs_nonneg (h t)]
  · simp [hh0]
  · have hq : ∀ u ∈ Set.Ioo 0 t, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := fun u _ ↦ by
      simpa using! hasDerivAt_pow 2 u
    have hhc : ContinuousOn h (Set.Icc 0 t) :=
      continuous_iff_continuousAt.mpr (fun u ↦ (hh' u).continuousAt) |>.continuousOn
    have hqc : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Icc 0 t) :=
      (continuous_pow 2).continuousOn
    obtain ⟨u, hu, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h h' ht_pos hhc
      (fun u _ ↦ hh' u) (fun x : ℝ ↦ x ^ 2) (fun u ↦ 2 * u) hqc hq
    have hu_lt : |u| < δ := by
      have h1 : t < δ := by
        rw [abs_of_pos ht_pos] at ht
        exact ht
      have h2 : |u| = u := abs_of_pos hu.1
      linarith [hu.2]
    have hu_dist : dist u 0 < δ := by
      simpa only [Real.dist_eq, sub_zero] using hu_lt
    have hbound : |h' u| ≤ c * |u| := by
      simpa only [id_eq, Real.norm_eq_abs] using hδ hu_dist
    have hcmvt : t ^ 2 * |h' u| = |h t| * (2 * |u|) := by
      have heq : t ^ 2 * h' u = h t * (2 * u) := by
        simpa only [zero_pow two_ne_zero, sub_zero, hh0] using hratio
      have habs := congrArg abs heq
      simpa only [abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using habs
    have hu_pos : 0 < |u| := abs_pos.mpr hu.1.ne'
    have h2 : 2 * |h t| * |u| ≤ c * |t ^ 2| * |u| := by
      calc
        2 * |h t| * |u| = |h t| * (2 * |u|) := by ring
        _ = t ^ 2 * |h' u| := hcmvt.symm
        _ ≤ t ^ 2 * (c * |u|) := mul_le_mul_of_nonneg_left hbound (sq_nonneg t)
        _ = c * |t ^ 2| * |u| := by rw [abs_of_nonneg (sq_nonneg t)]; ring
    have h2' : 2 * |h t| ≤ c * |t ^ 2| := le_of_mul_le_mul_right h2 hu_pos
    linarith [abs_nonneg (h t)]

/-- If $Q$ is stationary and $\mathcal{H}_Q(\Omega) > 0$ for a skew-symmetric $\Omega$, then
$f_r(Q \exp(t\Omega)) > f_r(Q)$ for all sufficiently small nonzero $t$. -/
theorem exists_pos_nhds_l4FourthPower_curve_gt_of_riemannianHessian_pos
    {Q Ω : Matrix (Fin r) (Fin r) ℝ} (hstat : IsStationary Q) (hΩ : IsSkewSymm Ω)
    (hH : 0 < riemannianHessian Q Ω) :
    ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
      l4FourthPower Q < l4FourthPower (Q * NormedSpace.exp (t • Ω)) := by
  have ho := Asymptotics.isLittleO_iff.mp (l4FourthPower_curve_taylor hstat hΩ) hH
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp ho
  refine ⟨δ, hδpos, fun t ht0 htδ ↦ ?_⟩
  have hdist : dist t 0 < δ := by simpa only [Real.dist_eq, sub_zero] using htδ
  have hbound :
      |l4FourthPower (Q * NormedSpace.exp (t • Ω)) - l4FourthPower Q -
        2 * riemannianHessian Q Ω * t ^ 2| ≤ riemannianHessian Q Ω * t ^ 2 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using hδ hdist
  have hlow := (abs_le.mp hbound).1
  have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
  have hquad : 0 < riemannianHessian Q Ω * t ^ 2 := mul_pos hH htsq
  linarith

/-- If $Q \in \mathrm{O}(r)$ is stationary and $\mathcal{H}_Q(\Omega) > 0$ for some skew-symmetric
$\Omega$, then $Q$ cannot be a local maximizer of `l4FourthPower` on $\mathrm{O}(r)$. -/
theorem not_isLocalMaxOn_of_isStationary_of_riemannianHessian_pos
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hstat : IsStationary Q) {Ω : Matrix (Fin r) (Fin r) ℝ} (hΩ : IsSkewSymm Ω)
    (hH : 0 < riemannianHessian Q Ω) :
    ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q := by
  intro hmax
  obtain ⟨δ₁, hδ₁, hgt⟩ :=
    exists_pos_nhds_l4FourthPower_curve_gt_of_riemannianHessian_pos hstat hΩ hH
  have hloc := isLocalMax_l4FourthPower_curve_of_isLocalMaxOn hQ hmax hΩ
  have hev : ∀ᶠ t : ℝ in 𝓝 0,
      l4FourthPower (Q * NormedSpace.exp (t • Ω)) ≤ l4FourthPower Q := by
    simpa only [IsLocalMax, IsMaxFilter, zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using
      hloc
  obtain ⟨δ₂, hδ₂, hle⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := min δ₁ δ₂ / 2
  have htpos : 0 < t := by positivity
  have hhalf : min δ₁ δ₂ / 2 < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
  have ht1 : |t| < δ₁ := by
    rw [abs_of_pos htpos]
    exact lt_of_lt_of_le hhalf (min_le_left δ₁ δ₂)
  have ht2 : dist t 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact lt_of_lt_of_le hhalf (min_le_right δ₁ δ₂)
  have h1 := hgt t htpos.ne' ht1
  linarith [hle ht2]

/-- Second-order necessary condition: at any local maximizer $Q \in \mathrm{O}(r)$,
$\mathcal{H}_Q(\Omega) \le 0$ for every skew-symmetric matrix $\Omega$. -/
theorem riemannianHessian_nonpos_of_isLocalMaxOn {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hmax : IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q)
    {Ω : Matrix (Fin r) (Fin r) ℝ} (hΩ : IsSkewSymm Ω) :
    riemannianHessian Q Ω ≤ 0 := by
  by_contra! hH
  exact not_isLocalMaxOn_of_isStationary_of_riemannianHessian_pos
    hQ (isLocalMaxOn_imp_isStationary hQ hmax) hΩ hH hmax

/-! ### Two-column Givens rotation sanity check -/

/-- Planar Givens rotation matrix acting on columns $a$ and $b$ by angle $t$. -/
noncomputable def givensRot (a b : Fin r) (t : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  1 + (Real.cos t - 1) • (Matrix.single a a 1 + Matrix.single b b 1) +
    Real.sin t • (Matrix.single b a 1 - Matrix.single a b 1)

/-- Unfolding identity for `givensRot`. -/
theorem givensRot_def (a b : Fin r) (t : ℝ) :
    givensRot a b t =
      1 + (Real.cos t - 1) • (Matrix.single a a 1 + Matrix.single b b 1) +
        Real.sin t • (Matrix.single b a 1 - Matrix.single a b 1) :=
  rfl

/-- Entrywise evaluation of `givensRot`. -/
@[simp, grind =]
theorem givensRot_apply (a b : Fin r) (t : ℝ) (i j : Fin r) :
    givensRot a b t i j =
      (if i = j then 1 else 0) +
        (Real.cos t - 1) * ((if a = i ∧ a = j then 1 else 0) +
          (if b = i ∧ b = j then 1 else 0)) +
        Real.sin t * ((if b = i ∧ a = j then 1 else 0) -
          (if a = i ∧ b = j then 1 else 0)) := by
  simp only [givensRot, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.single_apply, smul_eq_mul]

private theorem givensRot_transpose (a b : Fin r) (t : ℝ) :
    (givensRot a b t)ᵀ = givensRot a b (-t) := by
  rw [givensRot_def, givensRot_def]
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_single, Real.cos_neg, Real.sin_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Every planar Givens rotation with $a \ne b$ belongs to $\mathrm{O}(r)$. -/
theorem givensRot_mem_orthogonalGroup {a b : Fin r} (hab : a ≠ b) (t : ℝ) :
    givensRot a b t ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, givensRot_transpose]
  let P : Matrix (Fin r) (Fin r) ℝ := Matrix.single a a 1 + Matrix.single b b 1
  let J : Matrix (Fin r) (Fin r) ℝ := Matrix.single b a 1 - Matrix.single a b 1
  have hPP : P * P = P := by
    simp [P, Matrix.add_mul, Matrix.mul_add, hab, hab.symm]
  have hPJ : P * J = J := by
    simp [P, J, Matrix.add_mul, Matrix.mul_sub, hab, hab.symm]
  have hJP : J * P = J := by
    simp [P, J, Matrix.sub_mul, Matrix.mul_add, hab, hab.symm]
    abel
  have hJJ : J * J = -P := by
    simp [P, J, Matrix.sub_mul, Matrix.mul_sub, hab, hab.symm]
    abel
  have hG1 : givensRot a b t = 1 + (Real.cos t - 1) • P + Real.sin t • J := rfl
  have hG2 : givensRot a b (-t) = 1 + (Real.cos t - 1) • P - Real.sin t • J := by
    ext i j
    simp only [givensRot_def, P, J, Real.cos_neg, Real.sin_neg, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hG1, hG2]
  have hmul :
      (1 + (Real.cos t - 1) • P + Real.sin t • J) *
          (1 + (Real.cos t - 1) • P - Real.sin t • J) =
        1 + ((Real.cos t) ^ 2 + (Real.sin t) ^ 2 - 1) • P := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hPP, hPJ, hJP, hJJ]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hmul, Real.cos_sq_add_sin_sq t, sub_self, zero_smul, add_zero]

private theorem mul_givensRot_apply_left {a b : Fin r} (hab : a ≠ b)
    (Q : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) (i : Fin r) :
    (Q * givensRot a b t) i a = Q i a * Real.cos t + Q i b * Real.sin t := by
  simp [givensRot_def, Matrix.mul_add, Matrix.mul_sub, hab]
  ring

private theorem mul_givensRot_apply_right {a b : Fin r} (hab : a ≠ b)
    (Q : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) (i : Fin r) :
    (Q * givensRot a b t) i b = -Q i a * Real.sin t + Q i b * Real.cos t := by
  simp [givensRot_def, Matrix.mul_add, Matrix.mul_sub, hab.symm]
  ring

private theorem mul_givensRot_apply_of_ne {a b : Fin r} (Q : Matrix (Fin r) (Fin r) ℝ)
    (t : ℝ) (i : Fin r) {k : Fin r} (hka : k ≠ a) (hkb : k ≠ b) :
    (Q * givensRot a b t) i k = Q i k := by
  simp [givensRot_def, Matrix.mul_add, Matrix.mul_sub, hka, hkb]

private theorem l4FourthPower_mul_givensRot_eq {a b : Fin r} (hab : a ≠ b)
    (Q : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    l4FourthPower (Q * givensRot a b t) =
      (∑ i : Fin r,
          ((Q i a * Real.cos t + Q i b * Real.sin t) ^ 4 +
            (-Q i a * Real.sin t + Q i b * Real.cos t) ^ 4)) +
        ∑ i : Fin r, ∑ k ∈ (Finset.univ.erase a).erase b, (Q i k) ^ 4 := by
  rw [l4FourthPower_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ hb, mul_givensRot_apply_left hab, mul_givensRot_apply_right hab]
  have hrest :
      ∑ k ∈ (Finset.univ.erase a).erase b, ((Q * givensRot a b t) i k) ^ 4 =
        ∑ k ∈ (Finset.univ.erase a).erase b, (Q i k) ^ 4 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [mul_givensRot_apply_of_ne Q t i hka hkb]
  rw [hrest, add_assoc]

private theorem hasDerivAt_givens_pair (q₁ q₂ t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        (q₁ * Real.cos u + q₂ * Real.sin u) ^ 4 + (-q₁ * Real.sin u + q₂ * Real.cos u) ^ 4)
      (4 * ((q₁ * Real.cos t + q₂ * Real.sin t) ^ 3 * (-q₁ * Real.sin t + q₂ * Real.cos t) -
        (-q₁ * Real.sin t + q₂ * Real.cos t) ^ 3 * (q₁ * Real.cos t + q₂ * Real.sin t))) t := by
  have hu : HasDerivAt (fun u : ℝ ↦ q₁ * Real.cos u + q₂ * Real.sin u)
      (-q₁ * Real.sin t + q₂ * Real.cos t) t := by
    convert! ((Real.hasDerivAt_cos t).const_mul q₁).add
      ((Real.hasDerivAt_sin t).const_mul q₂) using 1
    ring
  have hv : HasDerivAt (fun u : ℝ ↦ -q₁ * Real.sin u + q₂ * Real.cos u)
      (-(q₁ * Real.cos t + q₂ * Real.sin t)) t := by
    convert! ((Real.hasDerivAt_sin t).const_mul (-q₁)).add
      ((Real.hasDerivAt_cos t).const_mul q₂) using 1
    ring
  convert! (hu.fun_pow 4).add (hv.fun_pow 4) using 1
  norm_num
  ring

/-- First derivative at $t = 0$ of `l4FourthPower` along a planar Givens rotation of columns
$a$ and $b$. -/
theorem givens_first_deriv {a b : Fin r} (hab : a ≠ b) (Q : Matrix (Fin r) (Fin r) ℝ) :
    deriv (fun t : ℝ ↦ l4FourthPower (Q * givensRot a b t)) 0 =
      4 * ∑ i : Fin r, Q i a * Q i b * ((Q i a) ^ 2 - (Q i b) ^ 2) := by
  have heq : (fun t : ℝ ↦ l4FourthPower (Q * givensRot a b t)) =
      fun t : ℝ ↦
        (∑ i : Fin r,
            ((Q i a * Real.cos t + Q i b * Real.sin t) ^ 4 +
              (-Q i a * Real.sin t + Q i b * Real.cos t) ^ 4)) +
          ∑ i : Fin r, ∑ k ∈ (Finset.univ.erase a).erase b, (Q i k) ^ 4 :=
    funext (l4FourthPower_mul_givensRot_eq hab Q)
  rw [heq]
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦
          (∑ i : Fin r,
              ((Q i a * Real.cos t + Q i b * Real.sin t) ^ 4 +
                (-Q i a * Real.sin t + Q i b * Real.cos t) ^ 4)) +
            ∑ i : Fin r, ∑ k ∈ (Finset.univ.erase a).erase b, (Q i k) ^ 4)
        (4 * ∑ i : Fin r, Q i a * Q i b * ((Q i a) ^ 2 - (Q i b) ^ 2)) 0 := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_givens_pair (Q i a) (Q i b) 0
    have h2 := h1.add_const (∑ i : Fin r, ∑ k ∈ (Finset.univ.erase a).erase b, (Q i k) ^ 4)
    convert! h2 using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.cos_zero, Real.sin_zero]
    ring
  exact hsum.deriv

/-- Second derivative at $t = 0$ of `l4FourthPower` along a planar Givens rotation of columns
$a$ and $b$. -/
theorem givens_second_deriv {a b : Fin r} (hab : a ≠ b) (Q : Matrix (Fin r) (Fin r) ℝ) :
    deriv (deriv (fun t : ℝ ↦ l4FourthPower (Q * givensRot a b t))) 0 =
      4 * ∑ i : Fin r, (6 * (Q i a) ^ 2 * (Q i b) ^ 2 - (Q i a) ^ 4 - (Q i b) ^ 4) := by
  have heq : deriv (fun t : ℝ ↦ l4FourthPower (Q * givensRot a b t)) =
      fun t : ℝ ↦
        4 * ∑ i : Fin r,
          ((Q i a * Real.cos t + Q i b * Real.sin t) ^ 3 *
              (-Q i a * Real.sin t + Q i b * Real.cos t) -
            (-Q i a * Real.sin t + Q i b * Real.cos t) ^ 3 *
              (Q i a * Real.cos t + Q i b * Real.sin t)) := by
    ext t
    have hcurve : (fun u : ℝ ↦ l4FourthPower (Q * givensRot a b u)) =
        fun u : ℝ ↦
          (∑ i : Fin r,
              ((Q i a * Real.cos u + Q i b * Real.sin u) ^ 4 +
                (-Q i a * Real.sin u + Q i b * Real.cos u) ^ 4)) +
            ∑ i : Fin r, ∑ k ∈ (Finset.univ.erase a).erase b, (Q i k) ^ 4 :=
      funext (l4FourthPower_mul_givensRot_eq hab Q)
    rw [hcurve]
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_givens_pair (Q i a) (Q i b) t).add_const
      (∑ i : Fin r, ∑ k ∈ (Finset.univ.erase a).erase b, (Q i k) ^ 4)
    rw [hsum.deriv, Finset.mul_sum]
  rw [heq]
  have hterm : ∀ i : Fin r,
      HasDerivAt
        (fun t : ℝ ↦
          (Q i a * Real.cos t + Q i b * Real.sin t) ^ 3 *
              (-Q i a * Real.sin t + Q i b * Real.cos t) -
            (-Q i a * Real.sin t + Q i b * Real.cos t) ^ 3 *
              (Q i a * Real.cos t + Q i b * Real.sin t))
        (6 * (Q i a) ^ 2 * (Q i b) ^ 2 - (Q i a) ^ 4 - (Q i b) ^ 4) 0 := by
    intro i
    have hu : HasDerivAt (fun t : ℝ ↦ Q i a * Real.cos t + Q i b * Real.sin t) (Q i b) 0 := by
      convert! ((Real.hasDerivAt_cos 0).const_mul (Q i a)).add
        ((Real.hasDerivAt_sin 0).const_mul (Q i b)) using 1
      simp only [Real.sin_zero, Real.cos_zero]
      ring
    have hv : HasDerivAt (fun t : ℝ ↦ -Q i a * Real.sin t + Q i b * Real.cos t) (-Q i a) 0 := by
      convert! ((Real.hasDerivAt_sin 0).const_mul (-Q i a)).add
        ((Real.hasDerivAt_cos 0).const_mul (Q i b)) using 1
      simp only [Real.sin_zero, Real.cos_zero]
      ring
    have hu3 : HasDerivAt (fun t : ℝ ↦ (Q i a * Real.cos t + Q i b * Real.sin t) ^ 3)
        (3 * (Q i a) ^ 2 * Q i b) 0 := by
      convert! hu.fun_pow 3 using 1
      simp only [Real.cos_zero, Real.sin_zero]
      ring
    have hv3 : HasDerivAt (fun t : ℝ ↦ (-Q i a * Real.sin t + Q i b * Real.cos t) ^ 3)
        (3 * (Q i b) ^ 2 * (-Q i a)) 0 := by
      convert! hv.fun_pow 3 using 1
      simp only [Real.cos_zero, Real.sin_zero]
      ring
    convert! (hu3.mul hv).sub (hv3.mul hu) using 1
    simp only [Real.cos_zero, Real.sin_zero]
    ring
  have htot := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul 4
  exact htot.deriv

end Papers.arxiv_2607_12431
