module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bézier Curves, Derivatives, and Control-Point Uniqueness

Formalization of degree-$n$ planar Bézier curves, endpoint interpolation, first forward differences,
closed-form derivatives, parametric probability density ratios, and linear independence of the
Bernstein polynomial basis from Section 2 of Leiva, Medaglia, and Zuluaga (`arXiv:2606.23841v1`).

## Main declarations

- `bezierPoly`, `bezierCoord`, `bezierCoord_apply`, `bezierCoord_zero`, `bezierCoord_one`,
  `contDiff_bezierCoord`, `continuous_bezierCoord`, `differentiable_bezierCoord`.
- `bezierCurve`, `bezierCurve_zero`, `bezierCurve_one`, `norm_bezierCurve_sub`.
- `controlDiff`, `sum_controlDiff`, `derivative_bezierPoly`, `deriv_bezierCoord`,
  `continuous_deriv_bezierCoord`, `bezierParametricPdf`, `bezierParametricPdf_eq_div_sum`.
- `linearIndependent_bernsteinPolynomial_real`, `bezierPoly_injective`,
  `bezierCoord_eq_on_Icc_iff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Section 2):
- Section 2 (`main.tex:170-209`, Eqs. (1)–(3)): `bezierPoly`, `bezierCoord`,
  `bezierCurve`, `controlDiff`, `deriv_bezierCoord`, `bezierParametricPdf`,
  `bezierParametricPdf_eq_div_sum`, `linearIndependent_bernsteinPolynomial_real`,
  `bezierPoly_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Polynomial Set

/-! ### Bézier polynomials, curves, derivatives, and control-point uniqueness -/

section BezierCurve

/-- The degree-$n$ Bézier coordinate polynomial $\sum_{i=0}^n x_i B_{n, i}(X) \in \mathbb{R}[X]$
associated with control coordinates $x : \mathrm{Fin}(n + 1) \to \mathbb{R}$. -/
@[expose] noncomputable def bezierPoly (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n + 1), Polynomial.C (x i) * bernsteinPolynomial ℝ n i

/-- Definitional unfolding of `bezierPoly`. -/
lemma bezierPoly_def (n : ℕ) (x : Fin (n + 1) → ℝ) :
    bezierPoly n x = ∑ i : Fin (n + 1), Polynomial.C (x i) * bernsteinPolynomial ℝ n i := rfl

/-- Evaluation of the degree-$n$ Bézier coordinate curve $P_x(t; n, \mathbf{x})$ at
$t \in \mathbb{R}$. -/
@[expose]
noncomputable def bezierCoord (n : ℕ) (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  (bezierPoly n x).eval t

/-- Definitional unfolding of `bezierCoord`. -/
lemma bezierCoord_def (n : ℕ) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    bezierCoord n x t = (bezierPoly n x).eval t := rfl

/-- Expansion of `bezierCoord n x t` in the degree-$n$ Bernstein polynomial basis. -/
@[grind =]
theorem bezierCoord_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    bezierCoord n x t = ∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval t * x i := by
  simp only [bezierCoord_def, bezierPoly_def, eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Left-endpoint interpolation $P_x(0; n, \mathbf{x}) = x_0$. -/
@[simp, grind =]
theorem bezierCoord_zero (n : ℕ) (x : Fin (n + 1) → ℝ) : bezierCoord n x 0 = x 0 := by
  rw [bezierCoord_apply, Finset.sum_eq_single 0]
  · simp [bernsteinPolynomial.eval_at_0]
  · intro i _ hi
    have hval : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne hi
    simp [bernsteinPolynomial.eval_at_0, hval]
  · simp

/-- Right-endpoint interpolation $P_x(1; n, \mathbf{x}) = x_n$. -/
@[simp, grind =]
theorem bezierCoord_one (n : ℕ) (x : Fin (n + 1) → ℝ) : bezierCoord n x 1 = x (Fin.last n) := by
  rw [bezierCoord_apply, Finset.sum_eq_single (Fin.last n)]
  · simp [bernsteinPolynomial.eval_at_1]
  · intro i _ hi
    have hval : (i : ℕ) ≠ n := fun h ↦ hi (Fin.ext h)
    simp [bernsteinPolynomial.eval_at_1, hval]
  · simp

/-- Every Bézier coordinate function is smooth of arbitrary order $k$ on $\mathbb{R}$. -/
theorem contDiff_bezierCoord {n : ℕ} {x : Fin (n + 1) → ℝ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (bezierCoord n x) := by
  have h : bezierCoord n x = fun t : ℝ ↦ (bezierPoly n x).aeval t := by
    ext t
    rw [bezierCoord_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simp
  rw [h]
  exact (bezierPoly n x).contDiff_aeval k

/-- Every Bézier coordinate function is continuous on $\mathbb{R}$. -/
theorem continuous_bezierCoord {n : ℕ} {x : Fin (n + 1) → ℝ} :
    Continuous (bezierCoord n x) :=
  (bezierPoly n x).continuous

/-- Every Bézier coordinate function is differentiable on $\mathbb{R}$. -/
theorem differentiable_bezierCoord {n : ℕ} {x : Fin (n + 1) → ℝ} :
    Differentiable ℝ (bezierCoord n x) :=
  (bezierPoly n x).differentiable

/-- Planar degree-$n$ Bézier curve
$\mathbf{P}(t) = (P_x(t; n, \mathbf{x}), P_z(t; n, \mathbf{z}))$. -/
@[expose]
noncomputable def bezierCurve (n : ℕ) (x z : Fin (n + 1) → ℝ) (t : ℝ) : ℝ × ℝ :=
  (bezierCoord n x t, bezierCoord n z t)

/-- Definitional unfolding of `bezierCurve`. -/
lemma bezierCurve_def (n : ℕ) (x z : Fin (n + 1) → ℝ) (t : ℝ) :
    bezierCurve n x z t = (bezierCoord n x t, bezierCoord n z t) := rfl

@[simp, grind =]
theorem bezierCurve_zero (n : ℕ) (x z : Fin (n + 1) → ℝ) :
    bezierCurve n x z 0 = (x 0, z 0) := by
  rw [bezierCurve_def, bezierCoord_zero, bezierCoord_zero]

@[simp, grind =]
theorem bezierCurve_one (n : ℕ) (x z : Fin (n + 1) → ℝ) :
    bezierCurve n x z 1 = (x (Fin.last n), z (Fin.last n)) := by
  rw [bezierCurve_def, bezierCoord_one, bezierCoord_one]

/-- Pointwise $\ell_\infty$ distance between two planar Bézier curves at parameter $t$. -/
theorem norm_bezierCurve_sub (n m : ℕ) (x z : Fin (n + 1) → ℝ) (x' z' : Fin (m + 1) → ℝ)
    (t : ℝ) :
    ‖bezierCurve n x z t - bezierCurve m x' z' t‖ =
      max |bezierCoord n x t - bezierCoord m x' t| |bezierCoord n z t - bezierCoord m z' t| := by
  simp [bezierCurve_def, Prod.norm_def]

/-- First forward difference $\Delta x_i = x_{i+1} - x_i$ of control coordinates for
$i \in \mathrm{Fin}\, n$. -/
@[expose]
def controlDiff {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  x i.succ - x i.castSucc

/-- Definitional unfolding of `controlDiff`. -/
lemma controlDiff_def {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    controlDiff x i = x i.succ - x i.castSucc := rfl

@[simp, grind =]
theorem controlDiff_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    controlDiff x i = x i.succ - x i.castSucc := rfl

/-- Telescoping sum of first differences $\sum_{i=0}^{n-1} \Delta x_i = x_n - x_0$. -/
theorem sum_controlDiff (n : ℕ) (x : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, controlDiff x i = x (Fin.last n) - x 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j ↦ x j.castSucc)
    simp only [controlDiff_apply, Fin.succ_castSucc] at hih ⊢
    rw [hih]
    simp [Fin.castSucc_zero, Fin.succ_last]

/-- Polynomial derivative of `bezierPoly n x` in terms of degree-$(n - 1)$ Bernstein polynomials
and first differences `controlDiff x`. -/
theorem derivative_bezierPoly (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (bezierPoly n x).derivative =
      (n : ℝ[X]) * ∑ i : Fin n,
        Polynomial.C (controlDiff x i) * bernsteinPolynomial ℝ (n - 1) i := by
  cases n with
  | zero =>
    simp [bezierPoly_def, bernsteinPolynomial]
  | succ m =>
    rw [bezierPoly_def, derivative_sum]
    have hterm : ∀ k : Fin (m + 2),
        (Polynomial.C (x k) * bernsteinPolynomial ℝ (m + 1) k).derivative =
          ((m + 1 : ℕ) : ℝ[X]) *
            (Polynomial.C (x k) * bernsteinInt ℝ m ((k : ℤ) - 1) -
              Polynomial.C (x k) * bernsteinInt ℝ m (k : ℤ)) := fun k ↦ by
      rw [derivative_C_mul, ← bernsteinInt_natCast ℝ (m + 1) k, derivative_bernsteinInt]
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Nat.add_sub_cancel]
    congr 1
    have h1 : ∑ k : Fin (m + 2), Polynomial.C (x k) * bernsteinInt ℝ m ((k : ℤ) - 1) =
        ∑ i : Fin (m + 1), Polynomial.C (x i.succ) * bernsteinPolynomial ℝ m i := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub,
        bernsteinInt_of_neg ℝ m (by omega : (-1 : ℤ) < 0), mul_zero, zero_add, Fin.val_succ,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right, bernsteinInt_natCast]
    have h2 : ∑ k : Fin (m + 2), Polynomial.C (x k) * bernsteinInt ℝ m (k : ℤ) =
        ∑ i : Fin (m + 1), Polynomial.C (x i.castSucc) * bernsteinPolynomial ℝ m i := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, bernsteinInt_natCast, Fin.val_last,
        bernsteinInt_of_gt ℝ (by omega : (m : ℤ) < ((m + 1 : ℕ) : ℤ)), mul_zero, add_zero]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, ← map_sub, controlDiff_apply]

/-- Closed-form derivative
$P_x'(t; n, \mathbf{x}) = n \sum_{i=0}^{n-1} B_{n-1, i}(t) \Delta x_i$. -/
theorem deriv_bezierCoord (n : ℕ) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    deriv (bezierCoord n x) t =
      (n : ℝ) * ∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval t * controlDiff x i := by
  change deriv (fun s ↦ (bezierPoly n x).eval s) t = _
  rw [(bezierPoly n x).deriv, derivative_bezierPoly, eval_mul, eval_natCast, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, mul_comm]

/-- Continuity of the first derivative `deriv (bezierCoord n x)` on $\mathbb{R}$. -/
theorem continuous_deriv_bezierCoord (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Continuous (deriv (bezierCoord n x)) := by
  have h : deriv (bezierCoord n x) = fun t ↦ (bezierPoly n x).derivative.eval t := by
    ext t
    exact (bezierPoly n x).deriv
  rw [h]
  exact (bezierPoly n x).derivative.continuous

/-- Parametric Bézier probability density function
$f_X(t; n, \mathbf{x}, \mathbf{z}) = P_z'(t) / P_x'(t)$. -/
@[expose]
noncomputable def bezierParametricPdf (n : ℕ) (x z : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  deriv (bezierCoord n z) t / deriv (bezierCoord n x) t

/-- Definitional unfolding of `bezierParametricPdf`. -/
lemma bezierParametricPdf_def (n : ℕ) (x z : Fin (n + 1) → ℝ) (t : ℝ) :
    bezierParametricPdf n x z t = deriv (bezierCoord n z) t / deriv (bezierCoord n x) t := rfl

/-- Ratio-of-differences formula for `bezierParametricPdf` for $n \ge 1$. -/
theorem bezierParametricPdf_eq_div_sum {n : ℕ} (hn : 1 ≤ n) (x z : Fin (n + 1) → ℝ) (t : ℝ) :
    bezierParametricPdf n x z t =
      (∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval t * controlDiff z i) /
        (∑ i : Fin n, (bernsteinPolynomial ℝ (n - 1) i).eval t * controlDiff x i) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bezierParametricPdf_def, deriv_bezierCoord, deriv_bezierCoord, mul_div_mul_left _ _ hn0]

private lemma linearIndependent_bernsteinPolynomial_real_aux (n k : ℕ) (h : k ≤ n + 1) :
    LinearIndependent ℝ fun ν : Fin k ↦ bernsteinPolynomial ℝ n ν := by
  induction k with
  | zero => exact linearIndependent_empty_type
  | succ k ih =>
    apply linearIndependent_finSucc'.mpr
    refine ⟨ih (le_of_lt h), ?_⟩
    clear ih
    simp only [add_le_add_iff_right] at h
    simp only [Fin.val_last, Fin.init_def]
    apply Submodule.notMem_span_of_apply_notMem_span_image (@Polynomial.derivative ℝ _ ^ (n - k))
    simp only [not_exists, not_and, Submodule.mem_map, Submodule.span_image _]
    intro p m hp
    have heval := congrArg (Polynomial.eval (1 : ℝ)) hp
    simp only [pow_apply_eq_iterate] at heval
    suffices (Polynomial.derivative^[n - k] p).eval 1 = 0 by
      rw [this] at heval
      exact bernsteinPolynomial.iterate_derivative_at_1_ne_zero ℝ n k h heval.symm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ m
    · simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
      rintro ⟨a, w⟩
      exact bernsteinPolynomial.iterate_derivative_at_1_eq_zero_of_lt ℝ n
        ((tsub_lt_tsub_iff_left_of_le h).mpr w)
    · simp
    · intro u v _ _ hu hv; simp [hu, hv]
    · intro c u _ hu; simp [hu]

/-- Linear independence over $\mathbb{R}$ of the degree-$n$ Bernstein basis polynomials
$\{B_{n, 0}, \dots, B_{n, n}\}$. -/
theorem linearIndependent_bernsteinPolynomial_real (n : ℕ) :
    LinearIndependent ℝ fun i : Fin (n + 1) ↦ bernsteinPolynomial ℝ n i :=
  linearIndependent_bernsteinPolynomial_real_aux n (n + 1) le_rfl

/-- Control coordinates uniquely determine the Bézier coordinate polynomial. -/
theorem bezierPoly_injective (n : ℕ) : Function.Injective (bezierPoly n) := by
  intro x y hxy
  have hlin := linearIndependent_iff'.mp (linearIndependent_bernsteinPolynomial_real n)
    Finset.univ (fun i ↦ x i - y i)
  have hsum : ∑ i : Fin (n + 1), (x i - y i) • bernsteinPolynomial ℝ n i = 0 := by
    simp_rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hxy
  ext i
  exact sub_eq_zero.mp (hlin hsum i (Finset.mem_univ i))

/-- Two degree-$n$ Bézier coordinate functions agree on $[0, 1]$ if and only if their control
coordinates are identical. -/
theorem bezierCoord_eq_on_Icc_iff {n : ℕ} {x y : Fin (n + 1) → ℝ} :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, bezierCoord n x t = bezierCoord n y t) ↔ x = y := by
  refine ⟨fun h ↦ bezierPoly_injective n ?_, fun h ↦ by subst h; intro _ _; rfl⟩
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Icc_infinite zero_lt_one).mono fun t ht ↦ ?_)
  exact h t ht

end BezierCurve

end Papers.arxiv_2606_23841
