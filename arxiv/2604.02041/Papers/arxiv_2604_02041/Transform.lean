module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Webb, Georg Maierhofer, "Stable
   Hermite transforms via the Golub-Welsch algorithm", arXiv:2604.02041,
   https://arxiv.org/abs/2604.02041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Hermite Transform Matrix and Orthogonal Decomposition

This module formalizes the mathematical foundations of the finite Hermite transform, its inverse
via Gauss--Hermite quadrature, and its orthogonal matrix decomposition in Lean with standard
axioms.

## Main declarations

* `hermiteFunction_eq_physicistsHermiteR`, `hermiteFunction_succ_recurrence`,
  `hermiteFunction_eq_zero_iff_eval_physicistsHermiteR`, `hermiteFunction_hermiteZero`,
  `hermiteFunction_eq_zero_iff_exists_hermiteZero`, `deriv_physicistsHermiteR_hermiteZero_ne_zero`,
  `hermiteFunction_pred_hermiteZero_ne_zero`: bridge between `TauCeti.hermiteFunction` and
  `Polynomial.physicistsHermiteR`, the three-term recurrence, and node characterization.
* `hermiteExpansion`, `hermiteSubspace`, `mem_hermiteSubspace_iff`, `hermiteTransformMatrix`,
  `hermiteTransformMatrix_mulVec`: finite Hermite expansions, the `N`-dimensional subspace, and the
  forward transform matrix `T`.
* `gaussHermiteWeight`, `gaussHermiteWeight_pos`, `sum_gaussHermiteWeight_mul_eval`,
  `sum_gaussHermiteWeight_mul_exp_sq_mul_hermiteFunction`, `gaussHermiteWeight_eq_div_deriv_sq`,
  `gaussHermiteWeight_eq_exp_neg_sq_div`, `hermiteWeightDiag`,
  `transpose_hermiteTransformMatrix_mul_weightDiag_mul_self`, `isUnit_hermiteTransformMatrix`,
  `hermiteTransformMatrix_inv`, `linearIndependent_hermiteFunction_fin`,
  `existsUnique_hermiteExpansion_interpolant`, `existsUnique_mem_hermiteSubspace_interpolant`:
  Gauss--Hermite quadrature exactness, weight formulas, `T⁻¹ = Tᵀ W`, and unique interpolation.
* `hermiteDiagVec`, `hermiteDiagVec_pos`, `hermiteDiagFactor`, `isUnit_hermiteDiagFactor`,
  `hermiteDiagFactor_inv`, `hermiteOrthFactor`, `hermiteOrthFactor_mem_orthogonalGroup`,
  `hermiteTransformMatrix_eq_diagFactor_mul_transpose_orthFactor`,
  `hermiteTransformMatrix_inv_eq_orthFactor_mul_inv_diagFactor`: orthogonal factorization
  `T = D Qᵀ` and `T⁻¹ = Q D⁻¹`.
* `gaussHermiteWeight_eq_exp_neg_sq_div_diagVec_sq`,
  `gaussHermiteWeight_eq_sqrt_pi_mul_orthFactor_zero_sq`, `hermiteDiagVec_rev`,
  `hermiteZero_nonneg_iff`: quadrature weight extraction from `D` or `Q` and reflection symmetry.
* `hermiteZero_two`, `hermiteDiagVec_two`, `hermiteOrthFactor_two`,
  `hermiteOrthFactor_two_det`: explicit closed-form `N = 2` non-vacuity benchmark.

## Source correspondence

* Section 1.1 (`\eqref{eqn:def_hermite_fns}`, `\eqref{eqn:hermiterec}`,
  `\eqref{eqn:finite_expansion}`, `\eqref{eqn:T}`): Hermite functions, expansions, and `T`.
* Section 2 preamble (`\eqref{eqn:GHexact}`, Eq. (6), `\eqref{eqn:ghweights}`, `\eqref{eqn:Tinv}`):
  Gauss--Hermite quadrature exactness, Szegő weight formula, and `T⁻¹ = Tᵀ W`.
* Section 2.2: orthogonal decomposition `T = D Qᵀ` and `T⁻¹ = Q D⁻¹`.
* Section 2.3 and Section 5: node sign characterization, diagonal reflection symmetry, and
  weight recovery `w_k = \exp(-x_k^2) / d_k^2 = \sqrt{\pi} Q_{0,k}^2`.

## Formalization Notes

None for the sections formalized in this module.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_2604_02041

/-! ### Section 1.1: Hermite Functions, Three-Term Recurrence, and Nodes -/

/-- Expresses `TauCeti.hermiteFunction n x` in terms of the physicists' Hermite polynomial
`Polynomial.physicistsHermiteR n`. -/
theorem hermiteFunction_eq_physicistsHermiteR (n : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction n x =
      ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(x ^ 2 / 2)) * (Polynomial.physicistsHermiteR n).eval x := by
  have hbase_pos : 0 < (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi := by positivity
  have hrpow : ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ := by
    rw [Real.rpow_neg hbase_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm n 2,
      pow_mul, Real.sq_sqrt zero_le_two]
  have hsqrt_split : Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) =
      (Real.sqrt 2) ^ n * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), hsqrt_pow]
  have hs2 : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hnorm : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have haeval : (TauCeti.hermiteℝ n).eval (Real.sqrt 2 * x) =
      Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) := by
    rw [mul_comm (Real.sqrt 2) x, Polynomial.hermiteℝ_eq_sum, Polynomial.hermite_eq_sum]
    have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
        (∑ i ∈ s, f i).eval (x * Real.sqrt 2) =
          ∑ i ∈ s, (f i).eval (x * Real.sqrt 2) :=
      fun s f ↦ map_sum (Polynomial.evalRingHom (x * Real.sqrt 2)) f s
    simp [map_sum, heval_sum]
  rw [TauCeti.hermiteFunction_def, hrpow, hsqrt_split,
    Polynomial.eval_physicistsHermiteR_eq_eval_hermiteℝ, haeval]
  field_simp

/-- Three-term recurrence for the Hermite functions. -/
theorem hermiteFunction_succ_recurrence (n : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction (n + 1) x =
      Real.sqrt (2 / ((n : ℝ) + 1)) * x * TauCeti.hermiteFunction n x -
        Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n - 1) x := by
  have hmul := TauCeti.mul_hermiteFunction n x
  have hpos : 0 < ((n : ℝ) + 1) / 2 := by positivity
  have hsqpos : 0 < Real.sqrt (((n : ℝ) + 1) / 2) := Real.sqrt_pos.mpr hpos
  have hinv : (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ = Real.sqrt (2 / ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_inv, inv_div]
  have hdiv : Real.sqrt ((n : ℝ) / 2) / Real.sqrt (((n : ℝ) + 1) / 2) =
      Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have hiso : TauCeti.hermiteFunction (n + 1) x =
      (x * TauCeti.hermiteFunction n x -
        Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x) /
        Real.sqrt (((n : ℝ) + 1) / 2) := by
    rw [eq_div_iff hsqpos.ne']
    linarith
  calc
    TauCeti.hermiteFunction (n + 1) x
      = (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ * x * TauCeti.hermiteFunction n x -
          (Real.sqrt ((n : ℝ) / 2) / Real.sqrt (((n : ℝ) + 1) / 2)) *
            TauCeti.hermiteFunction (n - 1) x := by
          rw [hiso]
          ring
    _ = Real.sqrt (2 / ((n : ℝ) + 1)) * x * TauCeti.hermiteFunction n x -
          Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n - 1) x := by
          rw [hinv, hdiv]

/-- The real roots of `TauCeti.hermiteFunction N` coincide with those of
`Polynomial.physicistsHermiteR N`. -/
theorem hermiteFunction_eq_zero_iff_eval_physicistsHermiteR (N : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction N x = 0 ↔ (Polynomial.physicistsHermiteR N).eval x = 0 := by
  have ha : ((2 : ℝ) ^ N * (N.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) ≠ 0 := by
    positivity
  have hb : Real.exp (-(x ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
  rw [hermiteFunction_eq_physicistsHermiteR, mul_eq_zero, mul_eq_zero]
  simp only [ha, hb, false_or]

/-- Every Gauss--Hermite node `Polynomial.hermiteZero N k` is a root of `TauCeti.hermiteFunction N`.
-/
@[simp, grind =]
theorem hermiteFunction_hermiteZero (N : ℕ) (k : Fin N) :
    TauCeti.hermiteFunction N (Polynomial.hermiteZero N k) = 0 :=
  (hermiteFunction_eq_zero_iff_eval_physicistsHermiteR N _).mpr (Polynomial.eval_hermiteZero N k)

/-- A real number `x` is a root of `TauCeti.hermiteFunction N` if and only if it is one of the
Gauss--Hermite nodes `Polynomial.hermiteZero N k`. -/
theorem hermiteFunction_eq_zero_iff_exists_hermiteZero (N : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction N x = 0 ↔ ∃ k : Fin N, Polynomial.hermiteZero N k = x := by
  rw [hermiteFunction_eq_zero_iff_eval_physicistsHermiteR, ← Polynomial.IsRoot.def,
    ← Polynomial.mem_roots (Polynomial.physicistsHermiteR_ne_zero N),
    Polynomial.mem_roots_physicistsHermiteR_iff_exists_hermiteZero]

/-- The derivative of `Polynomial.physicistsHermiteR N` is nonzero at every Gauss--Hermite node
`Polynomial.hermiteZero N k`. -/
theorem deriv_physicistsHermiteR_hermiteZero_ne_zero (N : ℕ) (k : Fin N) :
    (Polynomial.physicistsHermiteR N).derivative.eval (Polynomial.hermiteZero N k) ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Polynomial.separable_physicistsHermiteR N
  intro hderiv
  have h1 := congrArg (Polynomial.eval (Polynomial.hermiteZero N k)) huv
  have h0 := Polynomial.eval_hermiteZero N k
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, h0, hderiv,
    mul_zero, mul_zero, zero_add, Polynomial.eval_one] at h1
  exact zero_ne_one h1

/-- The `(N - 1)`-th Hermite function is nonzero at every node `Polynomial.hermiteZero N k`. -/
theorem hermiteFunction_pred_hermiteZero_ne_zero (N : ℕ) (k : Fin N) :
    TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  have hder := deriv_physicistsHermiteR_hermiteZero_ne_zero (m + 1) k
  rw [Polynomial.derivative_physicistsHermiteR_succ m, eval_mul, eval_C] at hder
  have heval : (Polynomial.physicistsHermiteR m).eval (Polynomial.hermiteZero (m + 1) k) ≠ 0 :=
    right_ne_zero_of_mul hder
  simpa [Nat.add_sub_cancel, hermiteFunction_eq_zero_iff_eval_physicistsHermiteR] using heval

/-! ### Finite Hermite Expansions, Subspace, and Transform Matrix -/

/-- Finite Hermite function expansion `∑ n, c n * ψ_n(x)` of length `N`. -/
def hermiteExpansion {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ n : Fin N, c n * TauCeti.hermiteFunction n x

/-- Definitional equation for `hermiteExpansion`. -/
theorem hermiteExpansion_def {N : ℕ} (c : Fin N → ℝ) (x : ℝ) :
    hermiteExpansion c x = ∑ n : Fin N, c n * TauCeti.hermiteFunction n x :=
  hermiteExpansion.eq_1 c x

/-- Zero coefficient vector produces the zero Hermite expansion. -/
@[simp]
theorem hermiteExpansion_zero {N : ℕ} (x : ℝ) :
    hermiteExpansion (0 : Fin N → ℝ) x = 0 := by
  simp [hermiteExpansion_def]

/-- Linearity of `hermiteExpansion` under addition of coefficient vectors. -/
@[simp]
theorem hermiteExpansion_add {N : ℕ} (c d : Fin N → ℝ) (x : ℝ) :
    hermiteExpansion (c + d) x = hermiteExpansion c x + hermiteExpansion d x := by
  simp [hermiteExpansion_def, add_mul, Finset.sum_add_distrib]

/-- Linearity of `hermiteExpansion` under scalar multiplication of coefficient vectors. -/
@[simp]
theorem hermiteExpansion_smul {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (x : ℝ) :
    hermiteExpansion (a • c) x = a * hermiteExpansion c x := by
  simp [hermiteExpansion_def, mul_assoc, Finset.mul_sum]

/-- Evaluation of a single-mode Hermite expansion. -/
@[simp]
theorem hermiteExpansion_single {N : ℕ} (n : Fin N) (a : ℝ) (x : ℝ) :
    hermiteExpansion (Pi.single n a) x = a * TauCeti.hermiteFunction n x := by
  rw [hermiteExpansion_def, Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    simp [Pi.single_eq_of_ne hm]
  · intro hm
    exact absurd (Finset.mem_univ n) hm

/-- The finite-dimensional subspace spanned by the first `N` Hermite functions. -/
def hermiteSubspace (N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun n : Fin N ↦ TauCeti.hermiteFunction n)

/-- Definitional equation for `hermiteSubspace`. -/
theorem hermiteSubspace_def (N : ℕ) :
    hermiteSubspace N = Submodule.span ℝ (Set.range fun n : Fin N ↦ TauCeti.hermiteFunction n) :=
  hermiteSubspace.eq_1 N

/-- Membership in `hermiteSubspace N` is equivalent to being a finite Hermite expansion. -/
theorem mem_hermiteSubspace_iff (N : ℕ) (f : ℝ → ℝ) :
    f ∈ hermiteSubspace N ↔ ∃ c : Fin N → ℝ, f = hermiteExpansion c := by
  rw [hermiteSubspace_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext x
    simp [hermiteExpansion_def, Finset.sum_apply, smul_eq_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext x
    simp [hermiteExpansion_def, Finset.sum_apply, smul_eq_mul]

/-- The Hermite transform matrix `T` with entries `T_{i,j} = ψ_j(x_i)`. -/
def hermiteTransformMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ TauCeti.hermiteFunction j (Polynomial.hermiteZero N i)

/-- Definitional equation for `hermiteTransformMatrix`. -/
theorem hermiteTransformMatrix_def (N : ℕ) :
    hermiteTransformMatrix N =
      Matrix.of fun i j : Fin N ↦ TauCeti.hermiteFunction j (Polynomial.hermiteZero N i) :=
  hermiteTransformMatrix.eq_1 N

/-- Entrywise formula for `hermiteTransformMatrix`. -/
@[simp, grind =]
theorem hermiteTransformMatrix_apply (N : ℕ) (i j : Fin N) :
    hermiteTransformMatrix N i j = TauCeti.hermiteFunction j (Polynomial.hermiteZero N i) := by
  rw [hermiteTransformMatrix_def, Matrix.of_apply]

/-- Multiplying the Hermite transform matrix by a coefficient vector evaluates the Hermite
expansion at the Gauss--Hermite nodes. -/
@[simp]
theorem hermiteTransformMatrix_mulVec {N : ℕ} (c : Fin N → ℝ) (i : Fin N) :
    (hermiteTransformMatrix N *ᵥ c) i = hermiteExpansion c (Polynomial.hermiteZero N i) := by
  simp [Matrix.mulVec, dotProduct, hermiteTransformMatrix_apply, hermiteExpansion_def, mul_comm]

/-! ### Section 2: Gauss--Hermite Quadrature, Weight Formulas, and Inverse Transform -/

/-- The `k`-th Gauss--Hermite quadrature weight on `N` nodes. -/
def gaussHermiteWeight (N : ℕ) (k : Fin N) : ℝ :=
  Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap (Polynomial.hermiteZero N) k

/-- Definitional equation for `gaussHermiteWeight`. -/
theorem gaussHermiteWeight_def (N : ℕ) (k : Fin N) :
    gaussHermiteWeight N k =
      Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
        (Polynomial.hermiteZero N) k :=
  gaussHermiteWeight.eq_1 N k

private lemma physicistsHermiteR_eq_C_mul_nodal (N : ℕ) :
    Polynomial.physicistsHermiteR N =
      C (Polynomial.physicistsHermiteR N).leadingCoeff *
        Lagrange.nodal Finset.univ (Polynomial.hermiteZero N) := by
  have hsub : Finset.univ.image (Polynomial.hermiteZero N) ⊆
      (Polynomial.physicistsHermiteR N).roots.toFinset := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.physicistsHermiteR_ne_zero N),
      Polynomial.IsRoot.def]
    exact Polynomial.eval_hermiteZero N k
  have himg_card : (Finset.univ.image (Polynomial.hermiteZero N)).card = N := by
    rw [Finset.card_image_of_injective _ (Polynomial.strictMono_hermiteZero N).injective,
      Finset.card_fin]
  have heq_set : Finset.univ.image (Polynomial.hermiteZero N) =
      (Polynomial.physicistsHermiteR N).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Polynomial.card_roots_toFinset_physicistsHermiteR N, himg_card])
  have hval : (Polynomial.physicistsHermiteR N).roots.toFinset.val =
      (Polynomial.physicistsHermiteR N).roots :=
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots_physicistsHermiteR N)
  conv_lhs => rw [(Polynomial.splits_physicistsHermiteR N).eq_prod_roots, ← hval]
  congr 1
  rw [← heq_set, Lagrange.nodal]
  exact Finset.prod_image fun i _ j _ hij ↦ (Polynomial.strictMono_hermiteZero N).injective hij

private lemma exists_sum_C_mul_physicistsHermiteR_of_degree_lt {M : ℕ} :
    ∀ {q : Polynomial ℝ}, q.degree < M →
      ∃ α : ℕ → ℝ, q = ∑ k ∈ Finset.range M, C (α k) * Polynomial.physicistsHermiteR k := by
  induction M with
  | zero =>
    intro q hq
    refine ⟨fun _ ↦ 0, ?_⟩
    by_contra hne
    rw [Finset.sum_range_zero] at hne
    rw [Polynomial.degree_eq_natDegree hne] at hq
    exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hq)
  | succ m ih =>
    intro q hq
    have hm_ne : Polynomial.physicistsHermiteR m ≠ 0 := Polynomial.physicistsHermiteR_ne_zero m
    let c : ℝ := q.coeff m / (Polynomial.physicistsHermiteR m).leadingCoeff
    let r : Polynomial ℝ := q - C c * Polynomial.physicistsHermiteR m
    have hr_deg : r.degree < m := by
      by_contra hge
      push Not at hge
      have hr0 : r ≠ 0 := Polynomial.degree_ne_bot.mp
        (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
      have hk : m ≤ r.natDegree := by
        rw [Polynomial.degree_eq_natDegree hr0] at hge
        exact_mod_cast hge
      refine Polynomial.leadingCoeff_ne_zero.mpr hr0 ?_
      rw [Polynomial.leadingCoeff]
      rcases eq_or_lt_of_le hk with heq | hgt
      · dsimp only [r, c]
        rw [← heq, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          show (Polynomial.physicistsHermiteR m).coeff m =
              (Polynomial.physicistsHermiteR m).leadingCoeff by
            rw [Polynomial.leadingCoeff, Polynomial.natDegree_physicistsHermiteR],
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hm_ne), sub_self]
      · dsimp only [r]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_degree_lt (hq.trans_le (by exact_mod_cast hgt)),
          Polynomial.coeff_eq_zero_of_degree_lt
            (by rw [Polynomial.degree_physicistsHermiteR]; exact_mod_cast hgt),
          mul_zero, sub_zero]
    obtain ⟨α, hα⟩ := ih hr_deg
    refine ⟨fun k ↦ if k < m then α k else c, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_right (lt_irrefl m),
      show ∑ k ∈ Finset.range m, C (if k < m then α k else c) * Polynomial.physicistsHermiteR k =
          r by
        rw [hα]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.mp hk)]]
    exact (sub_add_cancel q (C c * Polynomial.physicistsHermiteR m)).symm

private lemma hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero {N : ℕ} {q : Polynomial ℝ}
    (hq : q.degree < N) :
    Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR N * q) = 0 := by
  obtain ⟨α, hα⟩ := exists_sum_C_mul_physicistsHermiteR_of_degree_lt hq
  rw [hα, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul,
    Polynomial.hermiteIntegralLinearMap_apply]
  simp_rw [Polynomial.eval_mul]
  rw [Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq,
    ite_eq_right (Finset.mem_range.mp hk).ne', mul_zero]

/-- Exactness of `N`-point Gauss--Hermite quadrature for polynomials of degree strictly less than
`2 * N`. -/
theorem sum_gaussHermiteWeight_mul_eval (N : ℕ) {p : Polynomial ℝ} (hp : p.degree < 2 * N) :
    ∑ k : Fin N, gaussHermiteWeight N k * p.eval (Polynomial.hermiteZero N k) =
      ∫ x : ℝ, p.eval x * Real.exp (-x ^ 2) := by
  have hc : (Polynomial.physicistsHermiteR N).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.physicistsHermiteR_ne_zero N)
  have hquad := Polynomial.quadrature_exact_of_degree_lt_two_mul hc
    (Polynomial.strictMono_hermiteZero N).injective (physicistsHermiteR_eq_C_mul_nodal N)
    (fun Q hQ ↦ hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero hQ) hp
  simpa [gaussHermiteWeight_def, Polynomial.hermiteIntegralLinearMap_apply] using hquad.symm

/-- Gauss--Hermite quadrature exactness for products of Hermite functions of index `< N`. -/
theorem sum_gaussHermiteWeight_mul_exp_sq_mul_hermiteFunction {N : ℕ} (i j : Fin N) :
    (∑ k : Fin N,
        gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) *
          TauCeti.hermiteFunction i (Polynomial.hermiteZero N k) *
          TauCeti.hermiteFunction j (Polynomial.hermiteZero N k) =
      ∫ x : ℝ, TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x) ∧
    (∑ k : Fin N,
        gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) *
          TauCeti.hermiteFunction i (Polynomial.hermiteZero N k) *
          TauCeti.hermiteFunction j (Polynomial.hermiteZero N k) =
      if i = j then 1 else 0) := by
  let ci : ℝ := ((2 : ℝ) ^ (i : ℕ) * ((i : ℕ).factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ))
  let cj : ℝ := ((2 : ℝ) ^ (j : ℕ) * ((j : ℕ).factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ))
  let p : Polynomial ℝ :=
    C (ci * cj) * Polynomial.physicistsHermiteR i * Polynomial.physicistsHermiteR j
  have hdeg_p : p.degree < 2 * N := by
    have hC : (C (ci * cj)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
    have hle1 : (C (ci * cj) * Polynomial.physicistsHermiteR i).degree ≤ ((i : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans
        ((add_le_add hC (Polynomial.degree_physicistsHermiteR i).le).trans_eq (zero_add _))
    have hle : p.degree ≤ ↑((i : ℕ) + (j : ℕ)) :=
      (Polynomial.degree_mul_le _ _).trans
        (by simpa [Nat.cast_add] using add_le_add hle1 (Polynomial.degree_physicistsHermiteR j).le)
    have hlt : (↑((i : ℕ) + (j : ℕ)) : WithBot ℕ) < ↑(2 * N) := by
      exact_mod_cast (by omega : (i : ℕ) + (j : ℕ) < 2 * N)
    exact hle.trans_lt hlt
  have hpt : ∀ x : ℝ, p.eval x * Real.exp (-x ^ 2) =
      TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x := fun x ↦ by
    have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hermiteFunction_eq_physicistsHermiteR, hermiteFunction_eq_physicistsHermiteR]
    simp only [p, ci, cj, Polynomial.eval_mul, Polynomial.eval_C]
    rw [← hexp]
    ring
  have hquad := sum_gaussHermiteWeight_mul_eval N hdeg_p
  have hsum :
      ∑ k : Fin N,
          gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) *
            TauCeti.hermiteFunction i (Polynomial.hermiteZero N k) *
            TauCeti.hermiteFunction j (Polynomial.hermiteZero N k) =
        ∑ k : Fin N, gaussHermiteWeight N k * p.eval (Polynomial.hermiteZero N k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (Polynomial.hermiteZero N k ^ 2) *
        Real.exp (-(Polynomial.hermiteZero N k ^ 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hptk := hpt (Polynomial.hermiteZero N k)
    calc
      gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) *
          TauCeti.hermiteFunction i (Polynomial.hermiteZero N k) *
          TauCeti.hermiteFunction j (Polynomial.hermiteZero N k)
        = gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) *
            (p.eval (Polynomial.hermiteZero N k) *
              Real.exp (-(Polynomial.hermiteZero N k ^ 2))) := by
            rw [mul_assoc (gaussHermiteWeight N k * Real.exp _), hptk]
      _ = gaussHermiteWeight N k * p.eval (Polynomial.hermiteZero N k) *
            (Real.exp (Polynomial.hermiteZero N k ^ 2) *
              Real.exp (-(Polynomial.hermiteZero N k ^ 2))) := by
            ring
      _ = gaussHermiteWeight N k * p.eval (Polynomial.hermiteZero N k) := by rw [hexp, mul_one]
  have hint :
      ∑ k : Fin N,
          gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) *
            TauCeti.hermiteFunction i (Polynomial.hermiteZero N k) *
            TauCeti.hermiteFunction j (Polynomial.hermiteZero N k) =
        ∫ x : ℝ, TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x := by
    rw [hsum, hquad]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  rw [hint, TauCeti.integral_hermiteFunction_mul_hermiteFunction]
  simp [Fin.ext_iff]

/-- Szegő's formula for the Gauss--Hermite quadrature weights in terms of `H'_N(x_k)`. -/
theorem gaussHermiteWeight_eq_div_deriv_sq (N : ℕ) (k : Fin N) :
    gaussHermiteWeight N k =
      (Real.sqrt Real.pi * (2 : ℝ) ^ (N + 1) * (N.factorial : ℝ)) /
        ((Polynomial.physicistsHermiteR N).derivative.eval (Polynomial.hermiteZero N k)) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  let xk : ℝ := Polynomial.hermiteZero (m + 1) k
  let ℓ : Polynomial ℝ := Polynomial.christoffelBasisPoly (Polynomial.hermiteZero (m + 1)) k
  let H' : ℝ := (Polynomial.physicistsHermiteR (m + 1)).derivative.eval xk
  have hH'_ne : H' ≠ 0 := deriv_physicistsHermiteR_hermiteZero_ne_zero (m + 1) k
  have hη_inj : Function.Injective (Polynomial.hermiteZero (m + 1)) :=
    (Polynomial.strictMono_hermiteZero (m + 1)).injective
  have hℓ_deg : ℓ.degree = m := by
    dsimp only [ℓ]
    rw [Polynomial.christoffelBasisPoly_def, Lagrange.degree_basis hη_inj.injOn (Finset.mem_univ k),
      Finset.card_fin, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hp_deg : (Polynomial.physicistsHermiteR m * ℓ).degree < 2 * (m + 1) := by
    have hle : (Polynomial.physicistsHermiteR m * ℓ).degree ≤ ↑(m + m) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [Polynomial.degree_physicistsHermiteR, hℓ_deg]
      norm_cast
    exact hle.trans_lt (by exact_mod_cast (by omega : m + m < 2 * (m + 1)))
  have hlhs :
      ∑ j : Fin (m + 1),
          gaussHermiteWeight (m + 1) j *
            (Polynomial.physicistsHermiteR m * ℓ).eval (Polynomial.hermiteZero (m + 1) j) =
        gaussHermiteWeight (m + 1) k * (Polynomial.physicistsHermiteR m).eval xk := by
    rw [Finset.sum_eq_single k]
    · simp [ℓ, xk, Polynomial.eval_christoffelBasisPoly_self hη_inj k]
    · intro j _ hjk
      simp [ℓ, Polynomial.eval_christoffelBasisPoly_of_ne (Polynomial.hermiteZero (m + 1)) hjk]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  have hnodal : Polynomial.physicistsHermiteR (m + 1) / (X - C xk) =
      C ((2 : ℝ) ^ (m + 1)) *
        Lagrange.nodal (Finset.univ.erase k) (Polynomial.hermiteZero (m + 1)) := by
    have hfac := physicistsHermiteR_eq_C_mul_nodal (m + 1)
    rw [Polynomial.leadingCoeff_physicistsHermiteR,
      Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ k)] at hfac
    rw [hfac, mul_left_comm (C ((2 : ℝ) ^ (m + 1))),
      mul_div_cancel_left₀ _ (Polynomial.X_sub_C_ne_zero xk)]
  have hℓ_eq :
      ℓ = C (((2 : ℝ) ^ (m + 1)) / H') *
        Lagrange.nodal (Finset.univ.erase k) (Polynomial.hermiteZero (m + 1)) := by
    dsimp only [ℓ, H', xk]
    rw [Polynomial.christoffelBasisPoly_eq_C_inv_mul_div
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.physicistsHermiteR_ne_zero (m + 1)))
      (physicistsHermiteR_eq_C_mul_nodal (m + 1)) k, hnodal, ← mul_assoc, ← C_mul,
      div_eq_inv_mul]
  have hnodal_monic :
      (Lagrange.nodal (Finset.univ.erase k) (Polynomial.hermiteZero (m + 1))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hnodal_natDeg :
      (Lagrange.nodal (Finset.univ.erase k) (Polynomial.hermiteZero (m + 1))).natDegree = m := by
    have hdeg := Lagrange.degree_nodal (s := Finset.univ.erase k)
      (v := Polynomial.hermiteZero (m + 1))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.succ_sub_one] at hdeg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hℓ_coeff : ℓ.coeff m = (2 : ℝ) ^ (m + 1) / H' := by
    have hlc :
        (Lagrange.nodal (Finset.univ.erase k) (Polynomial.hermiteZero (m + 1))).coeff m = 1 := by
      have h := hnodal_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hnodal_natDeg] at h
    rw [hℓ_eq, Polynomial.coeff_C_mul, hlc, mul_one]
  let q : Polynomial ℝ := ℓ - C (2 / H') * Polynomial.physicistsHermiteR m
  have hq_deg : q.degree < m := by
    have hq_le : q.degree ≤ m := by
      refine (Polynomial.degree_sub_le _ _).trans (max_le hℓ_deg.le ?_)
      refine (Polynomial.degree_mul_le _ _).trans ?_
      refine (add_le_add Polynomial.degree_C_le
        (Polynomial.degree_physicistsHermiteR m).le).trans_eq (zero_add _)
    have hself : (Polynomial.physicistsHermiteR m).coeff m = (2 : ℝ) ^ m := by
      have h1 := Polynomial.leadingCoeff_physicistsHermiteR m
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_physicistsHermiteR] at h1
    have hq_coeff : q.coeff m = 0 := by
      dsimp only [q]
      rw [Polynomial.coeff_sub, hℓ_coeff, Polynomial.coeff_C_mul, hself, pow_succ]
      ring
    by_cases hq0 : q = 0
    · rw [hq0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe m
    · have hnat_le : q.natDegree ≤ m := Polynomial.natDegree_le_of_degree_le hq_le
      have hnat_ne : q.natDegree ≠ m := fun h ↦
        Polynomial.leadingCoeff_ne_zero.mpr hq0 (by rw [Polynomial.leadingCoeff, h, hq_coeff])
      rw [Polynomial.degree_eq_natDegree hq0]
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hnat_le hnat_ne)
  have hℓ_split : ℓ = C (2 / H') * Polynomial.physicistsHermiteR m + q := by
    dsimp only [q]
    ring
  have hrhs : ∫ x : ℝ, (Polynomial.physicistsHermiteR m * ℓ).eval x * Real.exp (-x ^ 2) =
      (2 / H') * ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) := by
    rw [← Polynomial.hermiteIntegralLinearMap_apply, hℓ_split, mul_add, map_add,
      hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero hq_deg, add_zero,
      mul_left_comm, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
      Polynomial.hermiteIntegralLinearMap_apply]
    simp_rw [Polynomial.eval_mul]
    rw [Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq, ite_eq_left rfl]
  have hquad := sum_gaussHermiteWeight_mul_eval (m + 1) hp_deg
  rw [hlhs, hrhs] at hquad
  have hH'_rel : H' = 2 * ((m : ℝ) + 1) * (Polynomial.physicistsHermiteR m).eval xk := by
    dsimp only [H', xk]
    rw [Polynomial.derivative_physicistsHermiteR_succ m, Polynomial.eval_mul, Polynomial.eval_C]
  have hm1 : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
  have hstep :
      gaussHermiteWeight (m + 1) k * (H' / (2 * ((m : ℝ) + 1))) =
        (2 / H') * ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) := by
    calc
      gaussHermiteWeight (m + 1) k * (H' / (2 * ((m : ℝ) + 1)))
        = gaussHermiteWeight (m + 1) k * (Polynomial.physicistsHermiteR m).eval xk := by
            rw [hH'_rel, mul_div_cancel_left₀ _ hm1]
      _ = (2 / H') * ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) := hquad
  have hpow : (2 : ℝ) ^ (m.succ + 1) = 4 * (2 : ℝ) ^ m := by
    rw [Nat.succ_eq_add_one]
    ring
  have hfac : ((m.succ).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.succ_eq_add_one, Nat.factorial_succ]
    push_cast
    ring
  rw [hpow, hfac, eq_div_iff (pow_ne_zero 2 hH'_ne)]
  have hcross :
      gaussHermiteWeight (m + 1) k * H' ^ 2 =
        Real.sqrt Real.pi * (4 * (2 : ℝ) ^ m) * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
    have hmul := congrArg (· * (2 * ((m : ℝ) + 1) * H')) hstep
    field_simp at hmul ⊢
    linarith
  exact hcross

/-- Positivity of every Gauss--Hermite quadrature weight. -/
theorem gaussHermiteWeight_pos (N : ℕ) (k : Fin N) : 0 < gaussHermiteWeight N k := by
  rw [gaussHermiteWeight_eq_div_deriv_sq]
  have hsq :
      0 < ((Polynomial.physicistsHermiteR N).derivative.eval (Polynomial.hermiteZero N k)) ^ 2 :=
    sq_pos_of_ne_zero (deriv_physicistsHermiteR_hermiteZero_ne_zero N k)
  positivity

/-- Gauss--Hermite quadrature weights expressed via `ψ_{N-1}(x_k)`. -/
theorem gaussHermiteWeight_eq_exp_neg_sq_div (N : ℕ) (k : Fin N) :
    gaussHermiteWeight N k =
      Real.exp (-(Polynomial.hermiteZero N k ^ 2)) /
        ((N : ℝ) * TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N k) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  let xk : ℝ := Polynomial.hermiteZero (m + 1) k
  have hψ : TauCeti.hermiteFunction m xk ^ 2 =
      ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi)⁻¹ *
        Real.exp (-xk ^ 2) * ((Polynomial.physicistsHermiteR m).eval xk) ^ 2 := by
    have hbase_pos : 0 < (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi := by positivity
    have hpow : (((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ))) ^ 2 =
        ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      norm_num [Real.rpow_neg_one]
    have hexp : (Real.exp (-(xk ^ 2 / 2))) ^ 2 = Real.exp (-xk ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hermiteFunction_eq_physicistsHermiteR]
    calc
      (((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(xk ^ 2 / 2)) * (Polynomial.physicistsHermiteR m).eval xk) ^ 2
        = (((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ))) ^ 2 *
            (Real.exp (-(xk ^ 2 / 2))) ^ 2 * ((Polynomial.physicistsHermiteR m).eval xk) ^ 2 := by
            ring
      _ = ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi)⁻¹ *
            Real.exp (-xk ^ 2) * ((Polynomial.physicistsHermiteR m).eval xk) ^ 2 := by
            rw [hpow, hexp]
  have hder : (Polynomial.physicistsHermiteR (m + 1)).derivative.eval xk =
      2 * ((m : ℝ) + 1) * (Polynomial.physicistsHermiteR m).eval xk := by
    rw [Polynomial.derivative_physicistsHermiteR_succ m, Polynomial.eval_mul, Polynomial.eval_C]
  have hne_ψ : TauCeti.hermiteFunction m xk ≠ 0 := by
    simpa [Nat.succ_sub_one, xk] using hermiteFunction_pred_hermiteZero_ne_zero m.succ k
  have hne_der : (Polynomial.physicistsHermiteR (m + 1)).derivative.eval xk ≠ 0 :=
    deriv_physicistsHermiteR_hermiteZero_ne_zero (m + 1) k
  have hden1 : (m + 1 : ℝ) * TauCeti.hermiteFunction m xk ^ 2 ≠ 0 :=
    mul_ne_zero (by positivity) (pow_ne_zero 2 hne_ψ)
  have hden2 : ((Polynomial.physicistsHermiteR (m + 1)).derivative.eval xk) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hne_der
  rw [Nat.succ_sub_one, gaussHermiteWeight_eq_div_deriv_sq]
  push_cast
  change (Real.sqrt Real.pi * (2 : ℝ) ^ (m + 1 + 1) * ((m + 1).factorial : ℝ)) /
        ((Polynomial.physicistsHermiteR (m + 1)).derivative.eval xk) ^ 2 =
      Real.exp (-xk ^ 2) / (((m : ℝ) + 1) * TauCeti.hermiteFunction m xk ^ 2)
  rw [div_eq_div_iff hden2 hden1, hψ, hder, Nat.factorial_succ]
  push_cast
  have hbase_ne : (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp
  ring

/-- The diagonal rescaled weight matrix `W` with diagonal entries `w_k * exp(x_k^2)`. -/
def hermiteWeightDiag (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun k : Fin N ↦ gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2)

/-- Definitional equation for `hermiteWeightDiag`. -/
theorem hermiteWeightDiag_def (N : ℕ) :
    hermiteWeightDiag N =
      Matrix.diagonal fun k : Fin N ↦
        gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) :=
  hermiteWeightDiag.eq_1 N

/-- Diagonal entry of `hermiteWeightDiag`. -/
@[simp]
theorem hermiteWeightDiag_apply_same (N : ℕ) (k : Fin N) :
    hermiteWeightDiag N k k =
      gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) := by
  simp [hermiteWeightDiag_def]

/-- Off-diagonal entry of `hermiteWeightDiag`. -/
@[simp]
theorem hermiteWeightDiag_apply_of_ne (N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    hermiteWeightDiag N i j = 0 := by
  simp [hermiteWeightDiag_def, hij]

/-- Closed-form diagonal entry of `hermiteWeightDiag` in terms of `ψ_{N-1}(x_k)`. -/
theorem hermiteWeightDiag_apply_eq_inv (N : ℕ) (k : Fin N) :
    hermiteWeightDiag N k k =
      ((N : ℝ) * TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N k) ^ 2)⁻¹ := by
  rw [hermiteWeightDiag_apply_same, gaussHermiteWeight_eq_exp_neg_sq_div]
  have hexp : Real.exp (-(Polynomial.hermiteZero N k ^ 2)) *
      Real.exp (Polynomial.hermiteZero N k ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [div_mul_eq_mul_div, hexp, one_div]

/-- Weighted discrete orthogonality in matrix form: `Tᵀ * W * T = 1`. -/
theorem transpose_hermiteTransformMatrix_mul_weightDiag_mul_self (N : ℕ) :
    (hermiteTransformMatrix N)ᵀ * hermiteWeightDiag N * hermiteTransformMatrix N = 1 := by
  ext i j
  rw [Matrix.mul_apply, hermiteWeightDiag_def]
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, hermiteTransformMatrix_apply]
  have hsum :
      ∑ k : Fin N,
          TauCeti.hermiteFunction i (Polynomial.hermiteZero N k) *
            (gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2)) *
            TauCeti.hermiteFunction j (Polynomial.hermiteZero N k) =
        ∑ k : Fin N,
          gaussHermiteWeight N k * Real.exp (Polynomial.hermiteZero N k ^ 2) *
            TauCeti.hermiteFunction i (Polynomial.hermiteZero N k) *
            TauCeti.hermiteFunction j (Polynomial.hermiteZero N k) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, (sum_gaussHermiteWeight_mul_exp_sq_mul_hermiteFunction i j).2, Matrix.one_apply]

/-- The Hermite transform matrix `T` is invertible. -/
theorem isUnit_hermiteTransformMatrix (N : ℕ) : IsUnit (hermiteTransformMatrix N) := by
  let T := hermiteTransformMatrix N
  let B := Tᵀ * hermiteWeightDiag N
  have hBT : B * T = 1 := transpose_hermiteTransformMatrix_mul_weightDiag_mul_self N
  exact ⟨⟨T, B, mul_eq_one_comm.mp hBT, hBT⟩, rfl⟩

/-- Explicit formula for the inverse Hermite transform matrix: `T⁻¹ = Tᵀ * W`. -/
theorem hermiteTransformMatrix_inv (N : ℕ) :
    (hermiteTransformMatrix N)⁻¹ = (hermiteTransformMatrix N)ᵀ * hermiteWeightDiag N :=
  Matrix.inv_eq_left_inv (transpose_hermiteTransformMatrix_mul_weightDiag_mul_self N)

/-- Right inverse identity for `hermiteTransformMatrix`. -/
theorem hermiteTransformMatrix_mul_inv (N : ℕ) :
    hermiteTransformMatrix N * (hermiteTransformMatrix N)⁻¹ = 1 := by
  rw [hermiteTransformMatrix_inv, mul_eq_one_comm]
  exact transpose_hermiteTransformMatrix_mul_weightDiag_mul_self N

/-- Left inverse identity for `hermiteTransformMatrix`. -/
theorem inv_mul_hermiteTransformMatrix (N : ℕ) :
    (hermiteTransformMatrix N)⁻¹ * hermiteTransformMatrix N = 1 := by
  rw [hermiteTransformMatrix_inv]
  exact transpose_hermiteTransformMatrix_mul_weightDiag_mul_self N

/-- The first `N` Hermite functions are linearly independent as functions `ℝ → ℝ`. -/
theorem linearIndependent_hermiteFunction_fin (N : ℕ) :
    LinearIndependent ℝ (fun n : Fin N ↦ TauCeti.hermiteFunction n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc n
  have heval : hermiteTransformMatrix N *ᵥ c = 0 := by
    ext i
    have hi := congrFun hc (Polynomial.hermiteZero N i)
    simpa [hermiteTransformMatrix_mulVec, hermiteExpansion_def, Finset.sum_apply, smul_eq_mul]
      using hi
  have hmul := congrArg ((hermiteTransformMatrix N)⁻¹ *ᵥ ·) heval
  rw [Matrix.mulVec_mulVec, inv_mul_hermiteTransformMatrix, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact congrFun hmul n

/-- Unique existence of Hermite expansion coefficients interpolating any nodal value vector `v`. -/
theorem existsUnique_hermiteExpansion_interpolant (N : ℕ) (v : Fin N → ℝ) :
    ∃! c : Fin N → ℝ, ∀ i : Fin N, hermiteExpansion c (Polynomial.hermiteZero N i) = v i := by
  refine ⟨(hermiteTransformMatrix N)⁻¹ *ᵥ v, ?_, ?_⟩
  · intro i
    rw [← hermiteTransformMatrix_mulVec, Matrix.mulVec_mulVec, hermiteTransformMatrix_mul_inv,
      Matrix.one_mulVec]
  · intro c hc
    have hvec : hermiteTransformMatrix N *ᵥ c = v := by
      ext i
      rw [hermiteTransformMatrix_mulVec, hc i]
    calc
      c = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = ((hermiteTransformMatrix N)⁻¹ * hermiteTransformMatrix N) *ᵥ c := by
          rw [inv_mul_hermiteTransformMatrix]
      _ = (hermiteTransformMatrix N)⁻¹ *ᵥ v := by
          rw [← Matrix.mulVec_mulVec, hvec]

/-- Unique existence of an interpolant in `hermiteSubspace N` for any function `f : ℝ → ℝ` at the
Gauss--Hermite nodes. -/
theorem existsUnique_mem_hermiteSubspace_interpolant (N : ℕ) (f : ℝ → ℝ) :
    ∃! g : ℝ → ℝ, g ∈ hermiteSubspace N ∧
      ∀ i : Fin N, g (Polynomial.hermiteZero N i) = f (Polynomial.hermiteZero N i) := by
  obtain ⟨c, hc, hcuniq⟩ :=
    existsUnique_hermiteExpansion_interpolant N (fun i ↦ f (Polynomial.hermiteZero N i))
  refine ⟨hermiteExpansion c, ⟨(mem_hermiteSubspace_iff N _).mpr ⟨c, rfl⟩, hc⟩, ?_⟩
  rintro g ⟨hgmem, hgint⟩
  obtain ⟨c', rfl⟩ := (mem_hermiteSubspace_iff N g).mp hgmem
  rw [hcuniq c' hgint]

/-! ### Section 2.2: Orthogonal Decomposition `T = D Qᵀ` and Symmetry Properties -/

/-- The diagonal scaling vector `d_j = √N |ψ_{N-1}(x_j)|`. -/
def hermiteDiagVec (N : ℕ) (j : Fin N) : ℝ :=
  Real.sqrt N * |TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j)|

/-- Definitional equation for `hermiteDiagVec`. -/
theorem hermiteDiagVec_def (N : ℕ) (j : Fin N) :
    hermiteDiagVec N j =
      Real.sqrt N * |TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j)| :=
  hermiteDiagVec.eq_1 N j

/-- Every entry of `hermiteDiagVec N` is strictly positive. -/
theorem hermiteDiagVec_pos (N : ℕ) (j : Fin N) : 0 < hermiteDiagVec N j := by
  rw [hermiteDiagVec_def]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos j)
  have hψ : 0 < |TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j)| :=
    abs_pos.mpr (hermiteFunction_pred_hermiteZero_ne_zero N j)
  exact mul_pos (Real.sqrt_pos.mpr hN) hψ

/-- The diagonal scaling matrix `D = diag(d)`. -/
def hermiteDiagFactor (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (hermiteDiagVec N)

/-- Definitional equation for `hermiteDiagFactor`. -/
theorem hermiteDiagFactor_def (N : ℕ) :
    hermiteDiagFactor N = Matrix.diagonal (hermiteDiagVec N) :=
  hermiteDiagFactor.eq_1 N

/-- The diagonal scaling matrix `D` is invertible. -/
theorem isUnit_hermiteDiagFactor (N : ℕ) : IsUnit (hermiteDiagFactor N) := by
  let D := hermiteDiagFactor N
  let Dinv : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun j ↦ (hermiteDiagVec N j)⁻¹
  have hleft : Dinv * D = 1 := by
    ext i j
    dsimp only [D, Dinv]
    rw [hermiteDiagFactor_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (hermiteDiagVec_pos N i).ne']
    · simp [hij]
  exact ⟨⟨D, Dinv, mul_eq_one_comm.mp hleft, hleft⟩, rfl⟩

/-- Explicit inverse of the diagonal scaling matrix `D`. -/
theorem hermiteDiagFactor_inv (N : ℕ) :
    (hermiteDiagFactor N)⁻¹ = Matrix.diagonal fun j : Fin N ↦ (hermiteDiagVec N j)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  rw [hermiteDiagFactor_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (hermiteDiagVec_pos N i).ne']
  · simp [hij]

/-- The orthogonal matrix factor `Q` with entries `Q_{k,j} = ψ_k(x_j) / (√N |ψ_{N-1}(x_j)|)`. -/
def hermiteOrthFactor (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j : Fin N ↦
    TauCeti.hermiteFunction k (Polynomial.hermiteZero N j) /
      (Real.sqrt N * |TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j)|)

/-- Definitional equation for `hermiteOrthFactor`. -/
theorem hermiteOrthFactor_def (N : ℕ) :
    hermiteOrthFactor N =
      Matrix.of fun k j : Fin N ↦
        TauCeti.hermiteFunction k (Polynomial.hermiteZero N j) /
          (Real.sqrt N * |TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j)|) :=
  hermiteOrthFactor.eq_1 N

/-- Entrywise formula for `hermiteOrthFactor`. -/
@[simp, grind =]
theorem hermiteOrthFactor_apply (N : ℕ) (k j : Fin N) :
    hermiteOrthFactor N k j =
      TauCeti.hermiteFunction k (Polynomial.hermiteZero N j) /
        (Real.sqrt N * |TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j)|) := by
  rw [hermiteOrthFactor_def, Matrix.of_apply]

/-- `Q * Qᵀ = 1` for the orthogonal factor `hermiteOrthFactor N`. -/
@[simp]
theorem hermiteOrthFactor_mul_transpose_self (N : ℕ) :
    hermiteOrthFactor N * (hermiteOrthFactor N)ᵀ = 1 := by
  have hQ : hermiteOrthFactor N = (hermiteTransformMatrix N)ᵀ * (hermiteDiagFactor N)⁻¹ := by
    ext k j
    rw [hermiteDiagFactor_inv, Matrix.mul_diagonal, Matrix.transpose_apply,
      hermiteTransformMatrix_apply, hermiteOrthFactor_apply, hermiteDiagVec_def, div_eq_mul_inv]
  have hDsq : (hermiteDiagFactor N)⁻¹ * (hermiteDiagFactor N)⁻¹ = hermiteWeightDiag N := by
    ext i j
    rw [hermiteDiagFactor_inv, Matrix.diagonal_mul_diagonal, hermiteWeightDiag_def]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      rw [← hermiteWeightDiag_apply_same, hermiteWeightDiag_apply_eq_inv, hermiteDiagVec_def,
        ← mul_inv, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), sq_abs]
    · simp [hij]
  calc
    hermiteOrthFactor N * (hermiteOrthFactor N)ᵀ
      = ((hermiteTransformMatrix N)ᵀ * (hermiteDiagFactor N)⁻¹) *
          (((hermiteTransformMatrix N)ᵀ * (hermiteDiagFactor N)⁻¹))ᵀ := by rw [hQ]
    _ = ((hermiteTransformMatrix N)ᵀ * (hermiteDiagFactor N)⁻¹) *
          (((hermiteDiagFactor N)⁻¹)ᵀ * hermiteTransformMatrix N) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (hermiteTransformMatrix N)ᵀ *
          ((hermiteDiagFactor N)⁻¹ * (hermiteDiagFactor N)⁻¹) * hermiteTransformMatrix N := by
          rw [hermiteDiagFactor_inv, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
    _ = (hermiteTransformMatrix N)ᵀ * hermiteWeightDiag N * hermiteTransformMatrix N := by
          rw [hDsq]
    _ = 1 := transpose_hermiteTransformMatrix_mul_weightDiag_mul_self N

/-- `Qᵀ * Q = 1` for the orthogonal factor `hermiteOrthFactor N`. -/
@[simp]
theorem transpose_hermiteOrthFactor_mul_self (N : ℕ) :
    (hermiteOrthFactor N)ᵀ * hermiteOrthFactor N = 1 :=
  mul_eq_one_comm.mp (hermiteOrthFactor_mul_transpose_self N)

/-- `hermiteOrthFactor N` lies in the real orthogonal group `O(N)`. -/
theorem hermiteOrthFactor_mem_orthogonalGroup (N : ℕ) :
    hermiteOrthFactor N ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mpr (hermiteOrthFactor_mul_transpose_self N)

/-- Orthogonal decomposition of the forward Hermite transform matrix: `T = D Qᵀ`. -/
theorem hermiteTransformMatrix_eq_diagFactor_mul_transpose_orthFactor (N : ℕ) :
    hermiteTransformMatrix N = hermiteDiagFactor N * (hermiteOrthFactor N)ᵀ := by
  ext i j
  rw [hermiteDiagFactor_def, Matrix.diagonal_mul, Matrix.transpose_apply,
    hermiteTransformMatrix_apply, hermiteOrthFactor_apply, ← hermiteDiagVec_def,
    mul_div_cancel₀ _ (hermiteDiagVec_pos N i).ne']

/-- Orthogonal decomposition of the inverse Hermite transform matrix: `T⁻¹ = Q D⁻¹`. -/
theorem hermiteTransformMatrix_inv_eq_orthFactor_mul_inv_diagFactor (N : ℕ) :
    (hermiteTransformMatrix N)⁻¹ = hermiteOrthFactor N * (hermiteDiagFactor N)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  calc
    (hermiteOrthFactor N * (hermiteDiagFactor N)⁻¹) * hermiteTransformMatrix N
      = (hermiteOrthFactor N * (hermiteDiagFactor N)⁻¹) *
          (hermiteDiagFactor N * (hermiteOrthFactor N)ᵀ) := by
          rw [hermiteTransformMatrix_eq_diagFactor_mul_transpose_orthFactor]
    _ = hermiteOrthFactor N * ((hermiteDiagFactor N)⁻¹ * hermiteDiagFactor N) *
          (hermiteOrthFactor N)ᵀ := by simp only [Matrix.mul_assoc]
    _ = hermiteOrthFactor N * (hermiteOrthFactor N)ᵀ := by
          have hleft : (hermiteDiagFactor N)⁻¹ * hermiteDiagFactor N = 1 := by
            rw [hermiteDiagFactor_inv]
            ext i j
            rw [hermiteDiagFactor_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij
              simp [inv_mul_cancel₀ (hermiteDiagVec_pos N i).ne']
            · simp [hij]
          rw [hleft, Matrix.mul_one]
    _ = 1 := hermiteOrthFactor_mul_transpose_self N

/-! ### Section 5 & Section 2.3: Quadrature Weight Extraction and Symmetry -/

/-- Recovering the Gauss--Hermite weights from the diagonal factor `hermiteDiagVec N`. -/
theorem gaussHermiteWeight_eq_exp_neg_sq_div_diagVec_sq (N : ℕ) (k : Fin N) :
    gaussHermiteWeight N k =
      Real.exp (-(Polynomial.hermiteZero N k ^ 2)) / hermiteDiagVec N k ^ 2 := by
  rw [gaussHermiteWeight_eq_exp_neg_sq_div, hermiteDiagVec_def, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), sq_abs]

/-- Golub--Welsch-style weight extraction from the zeroth row of `hermiteOrthFactor N`. -/
theorem gaussHermiteWeight_eq_sqrt_pi_mul_orthFactor_zero_sq {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    gaussHermiteWeight N k =
      Real.sqrt Real.pi * hermiteOrthFactor N ⟨0, hN⟩ k ^ 2 := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp :
      Real.exp (-(Polynomial.hermiteZero N k ^ 2 / 2)) ^ 2 =
        Real.exp (-(Polynomial.hermiteZero N k ^ 2)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hψ0 : TauCeti.hermiteFunction 0 (Polynomial.hermiteZero N k) ^ 2 =
      Real.exp (-(Polynomial.hermiteZero N k ^ 2)) / Real.sqrt Real.pi := by
    rw [TauCeti.hermiteFunction_zero, div_pow, Real.sq_sqrt (Real.sqrt_nonneg Real.pi), hexp]
  rw [gaussHermiteWeight_eq_exp_neg_sq_div_diagVec_sq, hermiteOrthFactor_apply,
    ← hermiteDiagVec_def, Fin.val_mk, div_pow, hψ0]
  field_simp

/-- Reflection symmetry of the diagonal scaling vector `hermiteDiagVec N`. -/
theorem hermiteDiagVec_rev (N : ℕ) (j : Fin N) :
    hermiteDiagVec N (Fin.rev j) = hermiteDiagVec N j := by
  rw [hermiteDiagVec_def, hermiteDiagVec_def, Polynomial.hermiteZero_rev,
    TauCeti.hermiteFunction_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Characterization of nonnegative Gauss--Hermite quadrature nodes by index. -/
theorem hermiteZero_nonneg_iff (N : ℕ) (k : Fin N) :
    0 ≤ Polynomial.hermiteZero N k ↔ N / 2 ≤ k.val := by
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, rfl⟩
  · have hN : N = 2 * m := by omega
    subst hN
    rw [show 2 * m / 2 = m by omega]
    constructor
    · intro hk
      by_contra hlt
      push Not at hlt
      have hkrev : k < Fin.rev k := by
        change k.val < (Fin.rev k).val
        simp only [Fin.val_rev]
        omega
      have hmono := Polynomial.strictMono_hermiteZero (2 * m) hkrev
      rw [Polynomial.hermiteZero_rev] at hmono
      linarith
    · intro hm_le
      have hrevk : Fin.rev k < k := by
        change (Fin.rev k).val < k.val
        simp only [Fin.val_rev]
        omega
      have hmono := Polynomial.strictMono_hermiteZero (2 * m) hrevk
      rw [Polynomial.hermiteZero_rev] at hmono
      linarith
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hmid : Polynomial.hermiteZero (2 * m + 1) ⟨m, by omega⟩ = 0 :=
      Polynomial.hermiteZero_mid_odd m
    constructor
    · intro hk
      rw [← hmid] at hk
      exact ((Polynomial.strictMono_hermiteZero (2 * m + 1)).le_iff_le).mp hk
    · intro hm_le
      rw [← hmid]
      exact (Polynomial.strictMono_hermiteZero (2 * m + 1)).monotone hm_le

/-! ### Non-Vacuity Benchmark (`N = 2`) -/

/-- Explicit Gauss--Hermite nodes for `N = 2`: `± 1 / √2`. -/
theorem hermiteZero_two :
    Polynomial.hermiteZero 2 0 = -(Real.sqrt 2)⁻¹ ∧
      Polynomial.hermiteZero 2 1 = (Real.sqrt 2)⁻¹ := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hprob := Polynomial.probabilistsHermiteZero_two
  have h0 := Polynomial.probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero 2 0
  have h1 := Polynomial.probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero 2 1
  rw [hprob.1] at h0
  rw [hprob.2] at h1
  constructor
  · apply mul_left_cancel₀ hs2
    rw [← h0, mul_neg, mul_inv_cancel₀ hs2]
  · apply mul_left_cancel₀ hs2
    rw [← h1, mul_inv_cancel₀ hs2]

/-- Explicit diagonal factor entries for `N = 2`. -/
theorem hermiteDiagVec_two (j : Fin 2) :
    hermiteDiagVec 2 j =
      Real.sqrt 2 * Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (Real.sqrt Real.pi) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 / 2 = (1 / 4 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hcpos : 0 < Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (Real.sqrt Real.pi) := by positivity
  rw [hermiteDiagVec_def, show (2 - 1 : ℕ) = 1 by norm_num, Nat.cast_ofNat]
  fin_cases j <;> dsimp
  · rw [TauCeti.hermiteFunction_one, TauCeti.hermiteFunction_zero, hermiteZero_two.1,
      neg_sq, hsq2, mul_neg, mul_inv_cancel₀ hs2, neg_one_mul, abs_neg,
      abs_of_pos hcpos, mul_div_assoc]
  · rw [TauCeti.hermiteFunction_one, TauCeti.hermiteFunction_zero, hermiteZero_two.2,
      hsq2, mul_inv_cancel₀ hs2, one_mul, abs_of_pos hcpos, mul_div_assoc]

/-- Explicit closed-form Gauss--Hermite weights for `N = 2`: `w₀ = w₁ = √π / 2`. -/
theorem gaussHermiteWeight_two (k : Fin 2) :
    gaussHermiteWeight 2 k = Real.sqrt Real.pi / 2 := by
  have hsq : Polynomial.hermiteZero 2 k ^ 2 = (1 / 2 : ℝ) := by
    fin_cases k <;> dsimp
    · rw [hermiteZero_two.1, neg_sq, inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    · rw [hermiteZero_two.2, inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
  have hexp : Real.exp (-(1 / 2 : ℝ)) =
      Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqpi : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  have hexp4 : Real.exp (-(1 / 4 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  rw [gaussHermiteWeight_eq_exp_neg_sq_div_diagVec_sq, hsq, hermiteDiagVec_two,
    div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Real.sqrt_nonneg Real.pi),
    sq (Real.exp (-(1 / 4 : ℝ))), ← hexp]
  field_simp

/-- Explicit orthogonal factor matrix `Q` for `N = 2`. -/
theorem hermiteOrthFactor_two :
    hermiteOrthFactor 2 =
      !![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hexp4 : Real.exp (-(1 / 4 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hsqpi : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 / 2 = (1 / 4 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  ext k j
  rw [hermiteOrthFactor_apply, ← hermiteDiagVec_def, hermiteDiagVec_two]
  fin_cases k <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [TauCeti.hermiteFunction_zero, hermiteZero_two.1, neg_sq, hsq2]
    field_simp
  · rw [TauCeti.hermiteFunction_zero, hermiteZero_two.2, hsq2]
    field_simp
  · rw [TauCeti.hermiteFunction_one, TauCeti.hermiteFunction_zero, hermiteZero_two.1,
      neg_sq, hsq2]
    field_simp
  · rw [TauCeti.hermiteFunction_one, TauCeti.hermiteFunction_zero, hermiteZero_two.2, hsq2]
    field_simp

/-- The `N = 2` orthogonal factor has determinant `1` (hence lies in `SO(2)`). -/
theorem hermiteOrthFactor_two_det : (hermiteOrthFactor 2).det = 1 := by
  rw [hermiteOrthFactor_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_neg, sub_neg_eq_add, ← sq, inv_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- Explicit forward Hermite transform matrix `T` for `N = 2`. -/
theorem hermiteTransformMatrix_two :
    let c : ℝ := Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (Real.sqrt Real.pi)
    hermiteTransformMatrix 2 = !![c, -c; c, c] := by
  intro c
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 / 2 = (1 / 4 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  ext i j
  rw [hermiteTransformMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [TauCeti.hermiteFunction_zero, hermiteZero_two.1, neg_sq, hsq2]
  · rw [TauCeti.hermiteFunction_one, TauCeti.hermiteFunction_zero, hermiteZero_two.1,
      neg_sq, hsq2]
    calc
      Real.sqrt 2 * -(Real.sqrt 2)⁻¹ * c = -(Real.sqrt 2 * (Real.sqrt 2)⁻¹) * c := by ring
      _ = -c := by rw [mul_inv_cancel₀ hs2, neg_one_mul]
  · rw [TauCeti.hermiteFunction_zero, hermiteZero_two.2, hsq2]
  · rw [TauCeti.hermiteFunction_one, TauCeti.hermiteFunction_zero, hermiteZero_two.2, hsq2]
    calc
      Real.sqrt 2 * (Real.sqrt 2)⁻¹ * c = (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * c := by ring
      _ = c := by rw [mul_inv_cancel₀ hs2, one_mul]

end Papers.arxiv_2604_02041

end
