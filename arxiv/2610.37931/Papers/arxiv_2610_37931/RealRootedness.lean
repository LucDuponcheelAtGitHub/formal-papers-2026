module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, "Generalised hyperbolic
   polynomials: combinatorial interpretation and real-rootedness", arXiv:2610.37931,
   https://arxiv.org/abs/2610.37931. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37931.LiuWangCriteria
public import Papers.arxiv_2610_37931.ReducedHyperbolicPoly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Rootedness of Univariate Reduced Hyperbolic Polynomials

This module formalizes Section 4 and Theorem
`\label{thm.xhat.realrooted}` of Bishal Deb, *Generalised hyperbolic polynomials: combinatorial
interpretation and real-rootedness* (`arXiv:2610.37931v1`):

* The specialization map `evalOneUnivariate` sending a bivariate polynomial $f(x, y)$ to
  $f(x, 1) \in R[X]$, together with the Euler-type identity
  $\left.\frac{\partial}{\partial y} f(x, y)\right|_{y \to 1} = (d - x \frac{d}{dx}) f(x, 1)$
  for homogeneous polynomials of total degree $d$ (`evalOneUnivariate_pderiv_one_of_isHomogeneous`).
* The univariate reduced hyperbolic polynomials
  `reducedHypPolyUnivariate R p q n` $= \widehat{X}_n^{\langle p, q \rangle}(x, 1)$ and their
  four-branch differential recurrences (`reducedHypPolyUnivariate_succ_pos_pos`,
  `reducedHypPolyUnivariate_succ_pos_zero`, `reducedHypPolyUnivariate_succ_zero_pos`,
  `reducedHypPolyUnivariate_succ_zero_zero`).
* Inductive propagation via the Liu–Wang criteria (`reducedHypPolyUnivariate_hasSimpleNegRoots`)
  showing that for all $p, q \ge 3$ and $n \ge 3$, $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ has
  degree $n - \lceil (n - 1) / p \rceil - \lceil n / q \rceil \ge 1$, positive leading coefficient,
  and simple strictly negative real roots (`Polynomial.HasSimpleNegRoots`).
* Main Theorem `\label{thm.xhat.realrooted}` (`reducedHypPolyUnivariate_splits`): for all
  $p, q \ge 3$ and $n \ge 3$, $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ splits over $\mathbb{R}$,
  and its coefficients are strictly ultra-log-concave and unimodal
  (`reducedHypPolyUnivariate_hasStrictUltraLogConcaveCoeffsAt`,
  `reducedHypPolyUnivariate_isUnimodalFin`).

## Main declarations

* `Papers.arxiv_2610_37931.evalOneUnivariate`: univariate specialization
  $f(x, y) \mapsto f(x, 1)$.
* `Papers.arxiv_2610_37931.evalOneUnivariate_pderiv_one_of_isHomogeneous`: Lemma
  `\label{lem.homogeneous.dy}` for homogeneous polynomials of total degree $d$.
* `Papers.arxiv_2610_37931.reducedHypPolyUnivariate`: the univariate reduced hyperbolic
  polynomial $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$.
* `Papers.arxiv_2610_37931.reducedHypPolyUnivariate_hasSimpleNegRoots`: exact degree, positive
  leading coefficient, and simple negative real roots for $p, q \ge 3$ and $n \ge 3$.
* `Papers.arxiv_2610_37931.reducedHypPolyUnivariate_splits`: Theorem `\label{thm.xhat.realrooted}`
  stating that $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ is real-rooted for all $p, q \ge 3$ and
  $n \ge 3$.
* `Papers.arxiv_2610_37931.reducedHypPolyUnivariate_hasStrictUltraLogConcaveCoeffsAt`,
  `Papers.arxiv_2610_37931.reducedHypPolyUnivariate_isUnimodalFin`: strict ultra-log-concavity
  and unimodality of the coefficients of $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$.

## Source correspondence

From `Gentrig_realrooted_v2.tex` (`arXiv:2610.37931v1`):
* Section 4, `\label{lem.homogeneous.dy}` and `\label{eq.homogeneous.dy}`:
  `Papers.arxiv_2610_37931.evalOneUnivariate_pderiv_one_of_isHomogeneous`.
* Section 4, `\label{thm.xhat.realrooted}` (also stated in Section 1):
  `Papers.arxiv_2610_37931.reducedHypPolyUnivariate_hasSimpleNegRoots`,
  `Papers.arxiv_2610_37931.reducedHypPolyUnivariate_splits`.
* Section 4, log-concavity and unimodality consequence of `\label{thm.xhat.realrooted}`:
  `Papers.arxiv_2610_37931.reducedHypPolyUnivariate_hasStrictUltraLogConcaveCoeffsAt`,
  `Papers.arxiv_2610_37931.reducedHypPolyUnivariate_isUnimodalFin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37931

open Polynomial GenHyperbolic

/-! ### Univariate specialization $f(x, y) \mapsto f(x, 1)$ and Euler's homogeneous identity -/

section UnivariateSpec

/-- Evaluate a bivariate polynomial `f : MvPolynomial (Fin 2) R` at `(X, 1)` to obtain a
univariate polynomial in `R[X]`. -/
noncomputable def evalOneUnivariate {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) : R[X] :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] f

/-- Definitional unfolding of `evalOneUnivariate`. -/
theorem evalOneUnivariate_def {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin 2) R) :
    evalOneUnivariate f = MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] f :=
  rfl

@[simp, grind =]
theorem evalOneUnivariate_C {R : Type*} [CommSemiring R] (c : R) :
    evalOneUnivariate (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalOneUnivariate_def]

@[simp, grind =]
theorem evalOneUnivariate_X_zero {R : Type*} [CommSemiring R] :
    evalOneUnivariate (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = Polynomial.X := by
  simp [evalOneUnivariate_def]

@[simp, grind =]
theorem evalOneUnivariate_X_one {R : Type*} [CommSemiring R] :
    evalOneUnivariate (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 1 := by
  simp [evalOneUnivariate_def]

@[simp, grind =]
theorem evalOneUnivariate_monomial {R : Type*} [CommSemiring R]
    (s : Fin 2 →₀ ℕ) (a : R) :
    evalOneUnivariate (MvPolynomial.monomial s a) = Polynomial.C a * Polynomial.X ^ (s 0) := by
  rw [evalOneUnivariate_def, MvPolynomial.monomial_eq, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, Finsupp.prod, MvPolynomial.eval₂_prod,
    Finset.prod_subset (Finset.subset_univ _)
      (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
    Fin.prod_univ_two]
  simp

/-- Differentiating with respect to the first variable commutes with `evalOneUnivariate`. -/
theorem evalOneUnivariate_pderiv_zero {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) :
    evalOneUnivariate (MvPolynomial.pderiv 0 f) = (evalOneUnivariate f).derivative := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [evalOneUnivariate_def, map_add, MvPolynomial.eval₂_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | monomial s a =>
    rw [MvPolynomial.pderiv_monomial, evalOneUnivariate_monomial, evalOneUnivariate_monomial,
      derivative_C_mul_X_pow]
    rcases h0 : s 0 with _ | k
    · simp [h0]
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, h0, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]

private lemma X_mul_derivative_X_pow {R : Type*} [CommSemiring R] (k : ℕ) :
    (Polynomial.X : R[X]) * ((Polynomial.X : R[X]) ^ k).derivative =
      (k : R[X]) * Polynomial.X ^ k := by
  rcases k with _ | k
  · simp
  · rw [derivative_X_pow]
    calc
      (Polynomial.X : R[X]) * ((↑(k + 1) : R[X]) * Polynomial.X ^ k) =
          (↑(k + 1) : R[X]) * (Polynomial.X * Polynomial.X ^ k) := by ring
      _ = (↑(k + 1) : R[X]) * Polynomial.X ^ (k + 1) := by rw [← pow_succ']

/-- Lemma `\label{lem.homogeneous.dy}`: for a homogeneous bivariate polynomial $f(x, y)$ of total
degree $d$, evaluating $\partial_y f(x, y)$ at $y = 1$ equals
$(d - x \frac{\partial}{\partial x}) f(x, 1)$. -/
theorem evalOneUnivariate_pderiv_one_of_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin 2) R} (hf : f.IsHomogeneous d) :
    evalOneUnivariate (MvPolynomial.pderiv 1 f) =
      (d : R[X]) * evalOneUnivariate f - Polynomial.X * (evalOneUnivariate f).derivative := by
  conv_lhs => rw [f.as_sum, map_sum, evalOneUnivariate_def, MvPolynomial.eval₂_sum]
  conv_rhs => rw [f.as_sum, evalOneUnivariate_def, MvPolynomial.eval₂_sum]
  simp only [derivative_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← evalOneUnivariate_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hw : s 0 + s 1 = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hs)
    have hsplit : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    rw [hsplit, map_add, Finsupp.weight_single, Finsupp.weight_single] at h1
    simpa using h1
  rw [MvPolynomial.pderiv_monomial, evalOneUnivariate_monomial, evalOneUnivariate_monomial,
    derivative_C_mul, mul_left_comm (Polynomial.X : R[X]) (Polynomial.C (f.coeff s)),
    X_mul_derivative_X_pow, map_mul, map_natCast]
  have hs0 : (s - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = s 0 := by simp
  have hcast : ((d : R[X]) - (s 0 : R[X])) = (s 1 : R[X]) := by
    have hd : (d : R[X]) = (s 0 : R[X]) + (s 1 : R[X]) := by rw [← hw, Nat.cast_add]
    rw [hd]; ring
  rw [hs0]
  calc
    Polynomial.C (f.coeff s) * (s 1 : R[X]) * Polynomial.X ^ (s 0) =
        ((d : R[X]) - (s 0 : R[X])) * (Polynomial.C (f.coeff s) * Polynomial.X ^ (s 0)) := by
      rw [hcast]; ring
    _ = (d : R[X]) * (Polynomial.C (f.coeff s) * Polynomial.X ^ (s 0)) -
          Polynomial.C (f.coeff s) * ((s 0 : R[X]) * Polynomial.X ^ (s 0)) := by
      ring

/-- Evaluating `evalOneUnivariate f` at `1` agrees with evaluating `f` at `(1, 1)`. -/
theorem eval_one_evalOneUnivariate {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) :
    (evalOneUnivariate f).eval 1 = MvPolynomial.aeval ![(1 : R), 1] f := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [evalOneUnivariate_def, MvPolynomial.eval₂_add, eval_add, map_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | monomial s a =>
    have hsplit : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    rw [evalOneUnivariate_monomial, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    nth_rw 1 [hsplit]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
      Fin.prod_univ_two]
    simp

/-- Degree upper bound `natDegree (evalOneUnivariate f) ≤ d` for homogeneous bivariate polynomials
of total degree `d`. -/
theorem natDegree_evalOneUnivariate_le {R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial (Fin 2) R} (hf : f.IsHomogeneous d) :
    (evalOneUnivariate f).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [f.as_sum, evalOneUnivariate_def, MvPolynomial.eval₂_sum]
  have hsub : ∀ x ∈ f.support, x ∈ f.support := fun _ h ↦ h
  generalize hS : f.support = S
  nth_rw 1 [hS] at hsub
  clear hS
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hsS ih =>
    rw [Finset.sum_insert hsS, coeff_add, ih (fun x hx ↦ hsub x (Finset.mem_insert_of_mem hx)),
      add_zero, ← evalOneUnivariate_def, evalOneUnivariate_monomial, coeff_C_mul, coeff_X_pow]
    have hw : s 0 + s 1 = d := by
      have h1 := hf (MvPolynomial.mem_support_iff.mp (hsub s (Finset.mem_insert_self s S)))
      have hsplit : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp
      rw [hsplit, map_add, Finsupp.weight_single, Finsupp.weight_single] at h1
      simpa using h1
    simp [show k ≠ s 0 by omega]

end UnivariateSpec

/-! ### Univariate reduced hyperbolic polynomials $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ -/

section ReducedUnivariate

/-- The univariate reduced hyperbolic polynomial
$\widehat{X}_n^{\langle p, q \rangle}(x, 1) \in R[X]$. -/
noncomputable def reducedHypPolyUnivariate (R : Type*) [CommSemiring R] (p q n : ℕ) : R[X] :=
  evalOneUnivariate (reducedHypPoly R p q n)

/-- Definitional unfolding of `reducedHypPolyUnivariate`. -/
theorem reducedHypPolyUnivariate_def (R : Type*) [CommSemiring R] (p q n : ℕ) :
    reducedHypPolyUnivariate R p q n = evalOneUnivariate (reducedHypPoly R p q n) :=
  rfl

@[simp, grind =]
theorem reducedHypPolyUnivariate_zero (R : Type*) [CommSemiring R] (p q : ℕ) :
    reducedHypPolyUnivariate R p q 0 = 1 := by
  simp [reducedHypPolyUnivariate_def, evalOneUnivariate_def]

/-- Explicit formula $\widehat{X}_3^{\langle p, q \rangle}(x, 1) =
(q - 1)((q - 2) x + (p - 1))$ for $3 \le p$ and $3 \le q$. -/
theorem reducedHypPolyUnivariate_three (R : Type*) [CommRing R] {p q : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) :
    reducedHypPolyUnivariate R p q 3 =
      ((q : R[X]) - 1) * (((q : R[X]) - 2) * Polynomial.X + ((p : R[X]) - 1)) := by
  rw [reducedHypPolyUnivariate_def, reducedHypPoly_three hp hq, evalOneUnivariate_def]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_natCast,
    MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one]
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q),
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_ofNat]

/-- Over an ordered commutative semiring, all coefficients of
$\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ are non-negative. -/
theorem reducedHypPolyUnivariate_coeff_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (p q n k : ℕ) :
    0 ≤ (reducedHypPolyUnivariate R p q n).coeff k := by
  rw [reducedHypPolyUnivariate_def, (reducedHypPoly R p q n).as_sum, evalOneUnivariate_def,
    MvPolynomial.eval₂_sum]
  induction (reducedHypPoly R p q n).support using Finset.induction_on with
  | empty => simp
  | insert s S hsS ih =>
    rw [Finset.sum_insert hsS, coeff_add]
    refine add_nonneg ?_ ih
    rw [← evalOneUnivariate_def, evalOneUnivariate_monomial, coeff_C_mul, coeff_X_pow]
    split
    · simp [reducedHypPoly_coeff_nonneg (R := R) p q n s]
    · simp

/-- Evaluating a polynomial with non-negative coefficients at any `r ≥ 0` is bounded below by its
constant term `P.eval 0`. -/
private lemma eval_zero_le_eval_of_coeff_nonneg {P : ℝ[X]}
    (hcoeff : ∀ k : ℕ, 0 ≤ P.coeff k) {r : ℝ} (hr : 0 ≤ r) :
    P.eval 0 ≤ P.eval r := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, eval_eq_sum_range]
  rcases Nat.eq_zero_or_pos (P.natDegree + 1) with h0 | hpos
  · omega
  · have hmem : 0 ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr hpos
    calc
      P.coeff 0 = P.coeff 0 * r ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * r ^ i :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hcoeff i) (pow_nonneg hr i)) hmem

/-- Case 1 recurrence ($r_n > 0, s_n > 0$):
$\widehat{X}_{n + 1}(x, 1) = (r_n + (s_n + q d_n) x) \widehat{X}_n(x, 1) +
x(p - q x) \widehat{X}_n'(x, 1)$. -/
theorem reducedHypPolyUnivariate_succ_pos_pos {R : Type*} [CommRing R] {p q n : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 0 < remR p n) (hs : 0 < remS q n) :
    reducedHypPolyUnivariate R p q (n + 1) =
      ((remR p n : R[X]) + ((remS q n : R[X]) + (q : R[X]) * (reducedDeg p q n : R[X])) *
          Polynomial.X) * reducedHypPolyUnivariate R p q n +
        Polynomial.X * ((p : R[X]) - (q : R[X]) * Polynomial.X) *
          (reducedHypPolyUnivariate R p q n).derivative := by
  have hhom := isHomogeneous_reducedHypPoly (R := R) hp hq n
  simp only [reducedHypPolyUnivariate_def, reducedHypPoly_succ_pos_pos p q n hr hs,
    scaleOp_apply, evalOneUnivariate_def, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_natCast, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [← evalOneUnivariate_def, evalOneUnivariate_pderiv_zero,
    evalOneUnivariate_pderiv_one_of_isHomogeneous hhom]
  ring

/-- Case 2 recurrence ($r_n > 0, s_n = 0$):
$\widehat{X}_{n + 1}(x, 1) = (r_n + q d_n x) \widehat{X}_n(x, 1) +
x(p - q x) \widehat{X}_n'(x, 1)$. -/
theorem reducedHypPolyUnivariate_succ_pos_zero {R : Type*} [CommRing R] {p q n : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 0 < remR p n) (hs : remS q n = 0) :
    reducedHypPolyUnivariate R p q (n + 1) =
      ((remR p n : R[X]) + (q : R[X]) * (reducedDeg p q n : R[X]) * Polynomial.X) *
          reducedHypPolyUnivariate R p q n +
        Polynomial.X * ((p : R[X]) - (q : R[X]) * Polynomial.X) *
          (reducedHypPolyUnivariate R p q n).derivative := by
  have hhom := isHomogeneous_reducedHypPoly (R := R) hp hq n
  simp only [reducedHypPolyUnivariate_def, reducedHypPoly_succ_pos_zero p q n hr hs,
    scaleOp_apply, evalOneUnivariate_def, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_natCast, MvPolynomial.eval₂_X, Matrix.cons_val_zero]
  simp only [← evalOneUnivariate_def, evalOneUnivariate_pderiv_zero,
    evalOneUnivariate_pderiv_one_of_isHomogeneous hhom]
  ring

/-- Case 3 recurrence ($r_n = 0, s_n > 0$):
$\widehat{X}_{n + 1}(x, 1) = (s_n + q d_n) \widehat{X}_n(x, 1) +
(p - q x) \widehat{X}_n'(x, 1)$. -/
theorem reducedHypPolyUnivariate_succ_zero_pos {R : Type*} [CommRing R] {p q n : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : remR p n = 0) (hs : 0 < remS q n) :
    reducedHypPolyUnivariate R p q (n + 1) =
      ((remS q n : R[X]) + (q : R[X]) * (reducedDeg p q n : R[X])) *
          reducedHypPolyUnivariate R p q n +
        ((p : R[X]) - (q : R[X]) * Polynomial.X) *
          (reducedHypPolyUnivariate R p q n).derivative := by
  have hhom := isHomogeneous_reducedHypPoly (R := R) hp hq n
  simp only [reducedHypPolyUnivariate_def, reducedHypPoly_succ_zero_pos p q n hr hs,
    scaleOp_apply, evalOneUnivariate_def, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_natCast, MvPolynomial.eval₂_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [← evalOneUnivariate_def, evalOneUnivariate_pderiv_zero,
    evalOneUnivariate_pderiv_one_of_isHomogeneous hhom]
  ring

/-- Case 4 recurrence ($r_n = 0, s_n = 0$):
$\widehat{X}_{n + 1}(x, 1) = q d_n \widehat{X}_n(x, 1) +
(p - q x) \widehat{X}_n'(x, 1)$. -/
theorem reducedHypPolyUnivariate_succ_zero_zero {R : Type*} [CommRing R] {p q n : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : remR p n = 0) (hs : remS q n = 0) :
    reducedHypPolyUnivariate R p q (n + 1) =
      ((q : R[X]) * (reducedDeg p q n : R[X])) * reducedHypPolyUnivariate R p q n +
        ((p : R[X]) - (q : R[X]) * Polynomial.X) *
          (reducedHypPolyUnivariate R p q n).derivative := by
  have hhom := isHomogeneous_reducedHypPoly (R := R) hp hq n
  simp only [reducedHypPolyUnivariate_def, reducedHypPoly_succ_zero_zero p q n hr hs,
    scaleOp_apply, evalOneUnivariate_def, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_natCast]
  simp only [← evalOneUnivariate_def, evalOneUnivariate_pderiv_zero,
    evalOneUnivariate_pderiv_one_of_isHomogeneous hhom]
  ring

end ReducedUnivariate

/-! ### Main Theorem `\label{thm.xhat.realrooted}`: Real-rootedness for $p, q \ge 3, n \ge 3$ -/

section MainRealRooted

private lemma coeff_top_succ_of_s_pos {p q d r s : ℕ} {f : ℝ[X]}
    (hf_deg : f.natDegree = d) (hf_lead : 0 < f.leadingCoeff)
    (hs : 0 < s) :
    0 < (((r : ℝ[X]) + ((s : ℝ[X]) + (q : ℝ[X]) * (d : ℝ[X])) * Polynomial.X) * f +
      (Polynomial.X * ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X)) * f.derivative).coeff (d + 1) := by
  have hlead_eq : f.coeff d = f.leadingCoeff := hf_deg ▸ rfl
  have hf_gt : ∀ k, d < k → f.coeff k = 0 := fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hfd_gt : ∀ k, d ≤ k → f.derivative.coeff k = 0 := fun k hk ↦ by
    rw [coeff_derivative, hf_gt (k + 1) (by omega), zero_mul]
  have hpoly : (((r : ℝ[X]) + ((s : ℝ[X]) + (q : ℝ[X]) * (d : ℝ[X])) * Polynomial.X) * f +
      (Polynomial.X * ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X)) * f.derivative) =
      Polynomial.C (r : ℝ) * f +
        Polynomial.C ((s : ℝ) + (q : ℝ) * (d : ℝ)) * (Polynomial.X * f) +
        Polynomial.C (p : ℝ) * (Polynomial.X * f.derivative) -
        Polynomial.C (q : ℝ) * (Polynomial.X ^ 2 * f.derivative) := by
    simp only [map_add, map_mul, map_natCast]; ring
  rw [hpoly, coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_X_mul, coeff_X_mul, hf_gt (d + 1) (by omega), hlead_eq, hfd_gt d le_rfl]
  rcases d with _ | m
  · have hsq0 : (Polynomial.X ^ 2 * f.derivative).coeff 1 = 0 := by
      rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
    rw [hsq0]
    simp [Nat.cast_pos.mpr hs, hf_lead]
  · have hsq : (Polynomial.X ^ 2 * f.derivative).coeff (m + 1 + 1) = f.derivative.coeff m := by
      rw [show m + 1 + 1 = m + 2 by omega, coeff_X_pow_mul]
    rw [hsq, coeff_derivative, hlead_eq]
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hcalc : (r : ℝ) * 0 + ((s : ℝ) + (q : ℝ) * ((m + 1 : ℕ) : ℝ)) * f.leadingCoeff +
        (p : ℝ) * 0 - (q : ℝ) * (f.leadingCoeff * ((m : ℝ) + 1)) =
        (s : ℝ) * f.leadingCoeff := by push_cast; ring
    rw [hcalc]
    exact mul_pos hs_pos hf_lead

private lemma coeff_top_succ_of_s_zero {p q d r : ℕ} {f : ℝ[X]}
    (hf : f.HasSimpleNegRoots) (hf_deg : f.natDegree = d) (hd1 : 1 ≤ d)
    (hp : 3 ≤ p) :
    0 < (((r : ℝ[X]) + (q : ℝ[X]) * (d : ℝ[X]) * Polynomial.X) * f +
      (Polynomial.X * ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X)) * f.derivative).coeff d := by
  have hlead_eq : f.coeff d = f.leadingCoeff := hf_deg ▸ rfl
  have hpoly : (((r : ℝ[X]) + (q : ℝ[X]) * (d : ℝ[X]) * Polynomial.X) * f +
      (Polynomial.X * ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X)) * f.derivative) =
      Polynomial.C (r : ℝ) * f + Polynomial.C ((q : ℝ) * (d : ℝ)) * (Polynomial.X * f) +
        Polynomial.C (p : ℝ) * (Polynomial.X * f.derivative) -
        Polynomial.C (q : ℝ) * (Polynomial.X ^ 2 * f.derivative) := by
    simp only [map_mul, map_natCast]; ring
  rw [hpoly, coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd1
  have hc_m : 0 ≤ f.coeff m := (hf.coeff_pos (by omega : m ≤ f.natDegree)).le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [coeff_X_mul, coeff_X_mul, coeff_derivative, hlead_eq]
  rcases m with _ | m
  · have hsq0 : (Polynomial.X ^ 2 * f.derivative).coeff (0 + 1) = 0 := by
      rw [zero_add, sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
    rw [hsq0]
    have hcalc : (r : ℝ) * f.leadingCoeff +
        (q : ℝ) * ((0 + 1 : ℕ) : ℝ) * f.coeff 0 +
        (p : ℝ) * (f.leadingCoeff * (((0 : ℕ) : ℝ) + 1)) - (q : ℝ) * 0 =
        ((r : ℝ) + (p : ℝ) * ((0 + 1 : ℕ) : ℝ)) * f.leadingCoeff +
          (q : ℝ) * f.coeff 0 := by
      simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]; ring
    rw [hcalc]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (add_pos_of_nonneg_of_pos hr_nonneg (mul_pos hp_pos hd_pos)) hf.leadingCoeff_pos)
      (mul_nonneg hq_nonneg hc_m)
  · have hsq : (Polynomial.X ^ 2 * f.derivative).coeff (m + 1 + 1) = f.derivative.coeff m := by
      rw [show m + 1 + 1 = m + 2 by omega, coeff_X_pow_mul]
    rw [hsq, coeff_derivative]
    have hcalc : (r : ℝ) * f.leadingCoeff +
        (q : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) * f.coeff (m + 1) +
        (p : ℝ) * (f.leadingCoeff * (((m + 1 : ℕ) : ℝ) + 1)) -
        (q : ℝ) * (f.coeff (m + 1) * ((m : ℝ) + 1)) =
        ((r : ℝ) + (p : ℝ) * ((m + 1 + 1 : ℕ) : ℝ)) * f.leadingCoeff +
          (q : ℝ) * f.coeff (m + 1) := by push_cast; ring
    rw [hcalc]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (add_pos_of_nonneg_of_pos hr_nonneg (mul_pos hp_pos hd_pos)) hf.leadingCoeff_pos)
      (mul_nonneg hq_nonneg hc_m)

private lemma coeff_d_succ_zero_pos {p q d s : ℕ} {f : ℝ[X]}
    (hf_deg : f.natDegree = d) (hf_lead : 0 < f.leadingCoeff)
    (hs : 0 < s) :
    0 < (((s : ℝ[X]) + (q : ℝ[X]) * (d : ℝ[X])) * f +
      ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X) * f.derivative).coeff d := by
  have hlead_eq : f.coeff d = f.leadingCoeff := hf_deg ▸ rfl
  have hf_gt : ∀ k, d < k → f.coeff k = 0 := fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hfd_gt : ∀ k, d ≤ k → f.derivative.coeff k = 0 := fun k hk ↦ by
    rw [coeff_derivative, hf_gt (k + 1) (by omega), zero_mul]
  have hpoly : (((s : ℝ[X]) + (q : ℝ[X]) * (d : ℝ[X])) * f +
      ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X) * f.derivative) =
      Polynomial.C ((s : ℝ) + (q : ℝ) * (d : ℝ)) * f + Polynomial.C (p : ℝ) * f.derivative -
        Polynomial.C (q : ℝ) * (Polynomial.X * f.derivative) := by
    simp only [map_add, map_mul, map_natCast]; ring
  rw [hpoly, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, hlead_eq,
    hfd_gt d le_rfl, mul_zero, add_zero]
  rcases d with _ | m
  · simp [Nat.cast_pos.mpr hs, hf_lead]
  · rw [coeff_X_mul, coeff_derivative, hlead_eq]
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hcalc : ((s : ℝ) + (q : ℝ) * ((m + 1 : ℕ) : ℝ)) * f.leadingCoeff -
        (q : ℝ) * (f.leadingCoeff * ((m : ℝ) + 1)) = (s : ℝ) * f.leadingCoeff := by
      push_cast; ring
    rw [hcalc]
    exact mul_pos hs_pos hf_lead

private lemma coeff_pred_succ_zero_zero {p q d : ℕ} {f : ℝ[X]}
    (hf : f.HasSimpleNegRoots) (hf_deg : f.natDegree = d) (hd1 : 1 ≤ d)
    (hp : 3 ≤ p) :
    0 < (((q : ℝ[X]) * (d : ℝ[X])) * f +
      ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X) * f.derivative).coeff (d - 1) := by
  have hlead_eq : f.coeff d = f.leadingCoeff := hf_deg ▸ rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd1
  have hpoly : (((q : ℝ[X]) * ((m + 1 : ℕ) : ℝ[X])) * f +
      ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X) * f.derivative) =
      Polynomial.C ((q : ℝ) * ((m + 1 : ℕ) : ℝ)) * f + Polynomial.C (p : ℝ) * f.derivative -
        Polynomial.C (q : ℝ) * (Polynomial.X * f.derivative) := by
    simp only [map_mul, map_natCast]; ring
  rw [hpoly, show m + 1 - 1 = m by omega, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, coeff_derivative, hlead_eq]
  have hc_m : 0 ≤ f.coeff m := (hf.coeff_pos (by omega : m ≤ f.natDegree)).le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rcases m with _ | m
  · rw [coeff_X_mul_zero]
    have hcalc : (q : ℝ) * ((0 + 1 : ℕ) : ℝ) * f.coeff 0 +
        (p : ℝ) * (f.leadingCoeff * (((0 : ℕ) : ℝ) + 1)) - (q : ℝ) * 0 =
        (p : ℝ) * ((0 + 1 : ℕ) : ℝ) * f.leadingCoeff + (q : ℝ) * f.coeff 0 := by
      simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]; ring
    rw [hcalc]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos hp_pos hd_pos) hf.leadingCoeff_pos)
      (mul_nonneg hq_nonneg hc_m)
  · rw [coeff_X_mul, coeff_derivative]
    have hcalc : (q : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) * f.coeff (m + 1) +
        (p : ℝ) * (f.leadingCoeff * (((m + 1 : ℕ) : ℝ) + 1)) -
        (q : ℝ) * (f.coeff (m + 1) * ((m : ℝ) + 1)) =
        (p : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) * f.leadingCoeff + (q : ℝ) * f.coeff (m + 1) := by
      push_cast; ring
    rw [hcalc]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos hp_pos hd_pos) hf.leadingCoeff_pos)
      (mul_nonneg hq_nonneg hc_m)

private lemma reducedHypPolyUnivariate_eval_zero_pos {p q n : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hn : 3 ≤ n)
    (ih : (reducedHypPolyUnivariate ℝ p q n).HasSimpleNegRoots)
    (ih_deg : (reducedHypPolyUnivariate ℝ p q n).natDegree = reducedDeg p q n) :
    0 < (reducedHypPolyUnivariate ℝ p q (n + 1)).eval 0 := by
  have hd1 : 1 ≤ (reducedHypPolyUnivariate ℝ p q n).natDegree := by
    rw [ih_deg]; exact one_le_reducedDeg_of_ge_three hp hq hn
  have hc0 : 0 < (reducedHypPolyUnivariate ℝ p q n).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]; exact ih.coeff_pos (Nat.zero_le _)
  have hc1 : 0 < (reducedHypPolyUnivariate ℝ p q n).derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero,
      zero_add, mul_one]
    exact ih.coeff_pos hd1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd_pos : (0 : ℝ) < (reducedDeg p q n : ℝ) :=
    Nat.cast_pos.mpr (one_le_reducedDeg_of_ge_three hp hq hn)
  rcases Nat.eq_zero_or_pos (remR p n) with hr | hr <;>
    rcases Nat.eq_zero_or_pos (remS q n) with hs | hs
  · rw [reducedHypPolyUnivariate_succ_zero_zero (by omega) (by omega) hr hs]
    simp only [eval_add, eval_mul, eval_sub, eval_natCast, eval_X, mul_zero, sub_zero]
    exact add_pos (mul_pos (mul_pos hq_pos hd_pos) hc0) (mul_pos hp_pos hc1)
  · rw [reducedHypPolyUnivariate_succ_zero_pos (by omega) (by omega) hr hs]
    simp only [eval_add, eval_mul, eval_sub, eval_natCast, eval_X, mul_zero, sub_zero]
    have hs_pos : (0 : ℝ) < (remS q n : ℝ) := Nat.cast_pos.mpr hs
    exact add_pos (mul_pos (add_pos hs_pos (mul_pos hq_pos hd_pos)) hc0) (mul_pos hp_pos hc1)
  · rw [reducedHypPolyUnivariate_succ_pos_zero (by omega) (by omega) hr hs]
    simp only [eval_add, eval_mul, eval_natCast, eval_X, mul_zero, add_zero, zero_mul]
    exact mul_pos (Nat.cast_pos.mpr hr) hc0
  · rw [reducedHypPolyUnivariate_succ_pos_pos (by omega) (by omega) hr hs]
    simp only [eval_add, eval_mul, eval_natCast, eval_X, mul_zero, add_zero, zero_mul]
    exact mul_pos (Nat.cast_pos.mpr hr) hc0

/-- Stronger inductive form of Theorem `\label{thm.xhat.realrooted}`: for all $p, q \ge 3$ and
$n \ge 3$, $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ has exact degree
`reducedDeg p q n` and `HasSimpleNegRoots` (splits over $\mathbb{R}$, positive leading
coefficient, simple roots, all strictly negative). -/
theorem reducedHypPolyUnivariate_hasSimpleNegRoots {p q n : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hn : 3 ≤ n) :
    (reducedHypPolyUnivariate ℝ p q n).HasSimpleNegRoots ∧
      (reducedHypPolyUnivariate ℝ p q n).natDegree = reducedDeg p q n := by
  induction n, hn using Nat.le_induction with
  | base =>
    set P3 := reducedHypPolyUnivariate ℝ p q 3
    have hP3_eq : P3 = Polynomial.C (((q : ℝ) - 1) * ((q : ℝ) - 2)) * Polynomial.X +
        Polynomial.C (((q : ℝ) - 1) * ((p : ℝ) - 1)) := by
      rw [show P3 = reducedHypPolyUnivariate ℝ p q 3 from rfl,
        reducedHypPolyUnivariate_three ℝ hp hq]
      simp only [map_mul, map_sub, map_natCast, map_one, Polynomial.C_ofNat]; ring
    have ha : 0 < ((q : ℝ) - 1) * ((q : ℝ) - 2) := by
      have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    have hb : 0 < ((q : ℝ) - 1) * ((p : ℝ) - 1) := by
      have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    have hdeg3 : P3.natDegree = 1 := by
      rw [hP3_eq, natDegree_add_C, natDegree_C_mul_X _ ha.ne']
    have hlead3 : 0 < P3.leadingCoeff := by
      rw [leadingCoeff, hdeg3, hP3_eq, coeff_add, coeff_C_mul_X, coeff_C]; simp [ha]
    have hsp3 : P3.Splits := Splits.of_natDegree_le_one (by omega)
    have hroots3 : P3.roots = {-((((q : ℝ) - 1) * ((p : ℝ) - 1)) /
        (((q : ℝ) - 1) * ((q : ℝ) - 2)))} := by
      rw [hP3_eq, Polynomial.roots_C_mul_X_add_C _ ha.ne', inv_mul_eq_div]
    have hd_red3 : reducedDeg p q 3 = 1 := by
      have hcd1 : ceilDiv 2 p = 1 := by
        have hrew : 2 + p - 1 = 1 + p := by omega
        rw [ceilDiv_def, hrew, Nat.add_div_right _ (by omega : 0 < p),
          Nat.div_eq_of_lt (by omega : 1 < p)]
      have hcd2 : ceilDiv 3 q = 1 := by
        have hrew : 3 + q - 1 = 2 + q := by omega
        rw [ceilDiv_def, hrew, Nat.add_div_right _ (by omega : 0 < q),
          Nat.div_eq_of_lt (by omega : 2 < q)]
      rw [reducedDeg_def, show 3 - 1 = 2 by rfl, hcd1, hcd2]
    refine ⟨⟨⟨hsp3, hlead3⟩, ?_, ?_⟩, by omega⟩
    · rw [hroots3]; exact Multiset.nodup_singleton _
    · intro r hr
      rw [hroots3, Multiset.mem_singleton] at hr
      rw [hr]; exact neg_lt_zero.mpr (div_pos hb ha)
  | succ n hn ih =>
    rcases ih with ⟨ih_neg, ih_deg⟩
    set f := reducedHypPolyUnivariate ℝ p q n
    set F := reducedHypPolyUnivariate ℝ p q (n + 1)
    have hf_deg1 : 1 ≤ f.natDegree := by
      rw [ih_deg]; exact one_le_reducedDeg_of_ge_three hp hq hn
    obtain ⟨hg_neg, hg_deg⟩ := ih_neg.derivative hf_deg1
    have hgf_strict : HasStrictInterlacingRoots f.derivative f :=
      derivative_hasStrictInterlacingRoots ih_neg hf_deg1
    have hF0_pos : 0 < F.eval 0 :=
      reducedHypPolyUnivariate_eval_zero_pos hp hq hn ih_neg ih_deg
    have hF_roots_neg : ∀ r ∈ F.roots, r < 0 := fun r hr ↦ by
      by_contra hge
      push Not at hge
      have hev := eval_zero_le_eval_of_coeff_nonneg
        (reducedHypPolyUnivariate_coeff_nonneg (R := ℝ) p q (n + 1)) hge
      have hfr : F.eval r = 0 := isRoot_of_mem_roots hr
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rcases Nat.eq_zero_or_pos (remR p n) with hr | hr <;>
      rcases Nat.eq_zero_or_pos (remS q n) with hs | hs
    · have hd1_red : 1 ≤ reducedDeg p q n :=
        one_le_reducedDeg_of_remR_zero_remS_zero (by omega) (by omega) hr hs
      have hF_eq : F = ((q : ℝ[X]) * (reducedDeg p q n : ℝ[X])) * f +
          ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X) * f.derivative :=
        reducedHypPolyUnivariate_succ_zero_zero (by omega) (by omega) hr hs
      have hcoeff_pos : 0 < F.coeff (reducedDeg p q n - 1) := by
        rw [hF_eq]; exact coeff_pred_succ_zero_zero ih_neg ih_deg hd1_red hp
      have hdeg_le : F.natDegree ≤ reducedDeg p q n - 1 := by
        rw [← reducedDeg_succ_zero_zero (by omega) (by omega) hr hs]
        exact natDegree_evalOneUnivariate_le
          (isHomogeneous_reducedHypPoly (R := ℝ) (by omega) (by omega) (n + 1))
      have hF_deg : F.natDegree = reducedDeg p q n - 1 :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_pos.ne')
      have hF_lead : 0 < F.leadingCoeff := by rwa [leadingCoeff, hF_deg]
      obtain ⟨_, _, hF_sp, hFf_strict⟩ := liuWang_strict_interlacing_of_pos_natDegree hF_eq
        (Or.inr hF_lead) (Or.inr ih_neg.leadingCoeff_pos) (Or.inr hg_neg.leadingCoeff_pos)
        ih_neg.splits hg_neg.splits hgf_strict (by omega) hf_deg1 fun x hx ↦ by
          have hx_neg : x < 0 := ih_neg.root_lt_zero ((mem_roots ih_neg.ne_zero).mpr hx)
          simp only [eval_sub, eval_mul, eval_natCast, eval_X]
          have hqx : (q : ℝ) * x ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) q) hx_neg.le
          linarith
      exact ⟨⟨⟨hF_sp, hF_lead⟩, ((hasStrictInterlacingRoots_iff F f).mp hFf_strict).2.2.2.2.1,
        hF_roots_neg⟩, by rw [hF_deg, reducedDeg_succ_zero_zero (by omega) (by omega) hr hs]⟩
    · have hF_eq : F = ((remS q n : ℝ[X]) + (q : ℝ[X]) * (reducedDeg p q n : ℝ[X])) * f +
          ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X) * f.derivative :=
        reducedHypPolyUnivariate_succ_zero_pos (by omega) (by omega) hr hs
      have hcoeff_pos : 0 < F.coeff (reducedDeg p q n) := by
        rw [hF_eq]; exact coeff_d_succ_zero_pos ih_deg ih_neg.leadingCoeff_pos hs
      have hdeg_le : F.natDegree ≤ reducedDeg p q n := by
        rw [← reducedDeg_succ_zero_pos (by omega) (by omega) hr hs]
        exact natDegree_evalOneUnivariate_le
          (isHomogeneous_reducedHypPoly (R := ℝ) (by omega) (by omega) (n + 1))
      have hF_deg : F.natDegree = reducedDeg p q n :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_pos.ne')
      have hF_lead : 0 < F.leadingCoeff := by rwa [leadingCoeff, hF_deg]
      obtain ⟨_, _, hF_sp, hFf_strict⟩ := liuWang_strict_interlacing_of_pos_natDegree hF_eq
        (Or.inr hF_lead) (Or.inr ih_neg.leadingCoeff_pos) (Or.inr hg_neg.leadingCoeff_pos)
        ih_neg.splits hg_neg.splits hgf_strict (by omega) hf_deg1 fun x hx ↦ by
          have hx_neg : x < 0 := ih_neg.root_lt_zero ((mem_roots ih_neg.ne_zero).mpr hx)
          simp only [eval_sub, eval_mul, eval_natCast, eval_X]
          have hqx : (q : ℝ) * x ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) q) hx_neg.le
          linarith
      exact ⟨⟨⟨hF_sp, hF_lead⟩, ((hasStrictInterlacingRoots_iff F f).mp hFf_strict).2.2.2.2.1,
        hF_roots_neg⟩, by rw [hF_deg, reducedDeg_succ_zero_pos (by omega) (by omega) hr hs]⟩
    · have hF_eq : F = ((remR p n : ℝ[X]) +
          (q : ℝ[X]) * (reducedDeg p q n : ℝ[X]) * Polynomial.X) * f +
          (Polynomial.X * ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X)) * f.derivative :=
        reducedHypPolyUnivariate_succ_pos_zero (by omega) (by omega) hr hs
      have hcoeff_pos : 0 < F.coeff (reducedDeg p q n) := by
        rw [hF_eq]
        exact coeff_top_succ_of_s_zero ih_neg ih_deg (one_le_reducedDeg_of_ge_three hp hq hn) hp
      have hdeg_le : F.natDegree ≤ reducedDeg p q n := by
        rw [← reducedDeg_succ_pos_zero (by omega) (by omega) hr hs]
        exact natDegree_evalOneUnivariate_le
          (isHomogeneous_reducedHypPoly (R := ℝ) (by omega) (by omega) (n + 1))
      have hF_deg : F.natDegree = reducedDeg p q n :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_pos.ne')
      have hF_lead : 0 < F.leadingCoeff := by rwa [leadingCoeff, hF_deg]
      have hF_ne : F ≠ 0 := leadingCoeff_ne_zero.mp hF_lead.ne'
      obtain ⟨hF_sp, hfF_weak⟩ := splits_and_hasInterlacingRoots_of_linearCombination_nonpos hF_eq
        (Or.inl (by omega)) ih_neg.ne_zero ih_neg.splits hg_neg.splits
        hgf_strict.hasInterlacingRoots
        (mul_pos hF_lead hg_neg.leadingCoeff_pos) fun x hx ↦ by
          have hx_neg : x < 0 := ih_neg.root_lt_zero ((mem_roots ih_neg.ne_zero).mpr hx)
          simp only [eval_mul, eval_sub, eval_natCast, eval_X]
          have hqx : (q : ℝ) * x ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) q) hx_neg.le
          have hpx : 0 < (p : ℝ) - (q : ℝ) * x := by linarith
          exact (mul_neg_of_neg_of_pos hx_neg hpx).le
      have hcop : IsCoprime f F := by
        refine (hasStrictInterlacingRoots_iff_isCoprime_and_hasInterlacingRoots
          ih_neg.ne_zero hF_ne ih_neg.splits hF_sp).mp ?_ |>.1
        have hdisj : ∀ r : ℝ, f.eval r = 0 → F.eval r ≠ 0 := fun r hfr hFr ↦ by
          have hx_neg : r < 0 := ih_neg.root_lt_zero ((mem_roots ih_neg.ne_zero).mpr hfr)
          have hb_neg : (Polynomial.X * ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X)).eval r < 0 := by
            simp only [eval_mul, eval_sub, eval_natCast, eval_X]
            have hqr : (q : ℝ) * r ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) q) hx_neg.le
            have hpr : 0 < (p : ℝ) - (q : ℝ) * r := by linarith
            exact mul_neg_of_neg_of_pos hx_neg hpr
          rw [eval_mul] at hb_neg
          have hg_ne : f.derivative.eval r ≠ 0 := fun hgr ↦ by
            rcases hgf_strict.isCoprime with ⟨u, v, huv⟩
            have hev := congrArg (fun P : ℝ[X] ↦ P.eval r) huv
            simp [hfr, hgr] at hev
          have hevF := congrArg (fun P : ℝ[X] ↦ P.eval r) hF_eq
          simp only [eval_add, eval_mul, hfr, mul_zero, zero_add] at hevF
          rw [hFr] at hevF
          exact mul_ne_zero hb_neg.ne hg_ne hevF.symm
        have hint' := hfF_weak.strict_lt_of_isCoprime ih_neg.ne_zero hF_ne
          (by
            classical
            set d := EuclideanDomain.gcd f F
            have hd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f F
            have hd_F : d ∣ F := EuclideanDomain.gcd_dvd_right f F
            have hd0 : d ≠ 0 := fun h0 ↦
              ih_neg.ne_zero (by rcases hd_f with ⟨u, hu⟩; rw [hu, h0, zero_mul])
            have hd_deg : d.natDegree = 0 := by
              by_contra hne
              have hd_sp : d.Splits := ih_neg.splits.of_dvd ih_neg.ne_zero hd_f
              have hcard : 0 < d.roots.card := by rw [← hd_sp.natDegree_eq_card_roots]; omega
              rcases Multiset.card_pos_iff_exists_mem.mp hcard with ⟨r, hr⟩
              have hdr : d.eval r = 0 := (mem_roots hd0).mp hr
              exact hdisj r (by rcases hd_f with ⟨u, hu⟩; rw [hu, eval_mul, hdr, zero_mul])
                (by rcases hd_F with ⟨u, hu⟩; rw [hu, eval_mul, hdr, zero_mul])
            have hdu : IsUnit d := by
              rw [eq_C_of_natDegree_eq_zero hd_deg]
              exact isUnit_C.mpr (Ne.isUnit fun hc ↦
                hd0 (by rw [eq_C_of_natDegree_eq_zero hd_deg, hc, C_0]))
            rcases hdu.exists_right_inv with ⟨u, hu⟩
            exact ⟨u * EuclideanDomain.gcdA f F, u * EuclideanDomain.gcdB f F, by
              have hbez := EuclideanDomain.gcd_eq_gcd_ab f F
              calc (u * EuclideanDomain.gcdA f F) * f + (u * EuclideanDomain.gcdB f F) * F
                  = (f * EuclideanDomain.gcdA f F + F * EuclideanDomain.gcdB f F) * u := by ring
                _ = d * u := by rw [← hbez]
                _ = 1 := hu⟩)
        exact ⟨ih_neg.ne_zero, hF_ne, ih_neg.splits, hF_sp, ih_neg.nodup_roots,
          hfF_weak.nodup_right_of_isCoprime ih_neg.ne_zero hF_ne
            (by
              classical
              set d := EuclideanDomain.gcd f F
              have hd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f F
              have hd_F : d ∣ F := EuclideanDomain.gcd_dvd_right f F
              have hd0 : d ≠ 0 := fun h0 ↦
                ih_neg.ne_zero (by rcases hd_f with ⟨u, hu⟩; rw [hu, h0, zero_mul])
              have hd_deg : d.natDegree = 0 := by
                by_contra hne
                have hd_sp : d.Splits := ih_neg.splits.of_dvd ih_neg.ne_zero hd_f
                have hcard : 0 < d.roots.card := by rw [← hd_sp.natDegree_eq_card_roots]; omega
                rcases Multiset.card_pos_iff_exists_mem.mp hcard with ⟨r, hr⟩
                have hdr : d.eval r = 0 := (mem_roots hd0).mp hr
                exact hdisj r (by rcases hd_f with ⟨u, hu⟩; rw [hu, eval_mul, hdr, zero_mul])
                  (by rcases hd_F with ⟨u, hu⟩; rw [hu, eval_mul, hdr, zero_mul])
              have hdu : IsUnit d := by
                rw [eq_C_of_natDegree_eq_zero hd_deg]
                exact isUnit_C.mpr (Ne.isUnit fun hc ↦
                  hd0 (by rw [eq_C_of_natDegree_eq_zero hd_deg, hc, C_0]))
              rcases hdu.exists_right_inv with ⟨u, hu⟩
              exact ⟨u * EuclideanDomain.gcdA f F, u * EuclideanDomain.gcdB f F, by
                have hbez := EuclideanDomain.gcd_eq_gcd_ab f F
                calc (u * EuclideanDomain.gcdA f F) * f + (u * EuclideanDomain.gcdB f F) * F
                    = (f * EuclideanDomain.gcdA f F + F * EuclideanDomain.gcdB f F) * u := by ring
                  _ = d * u := by rw [← hbez]
                  _ = 1 := hu⟩),
          ((hasInterlacingRoots_iff f F).mp hfF_weak).1, hint'.1, hint'.2⟩
      exact ⟨⟨⟨hF_sp, hF_lead⟩, hfF_weak.nodup_right_of_isCoprime ih_neg.ne_zero hF_ne hcop,
        hF_roots_neg⟩, by rw [hF_deg, reducedDeg_succ_pos_zero (by omega) (by omega) hr hs]⟩
    · have hF_eq : F = ((remR p n : ℝ[X]) +
          ((remS q n : ℝ[X]) + (q : ℝ[X]) * (reducedDeg p q n : ℝ[X])) * Polynomial.X) * f +
          (Polynomial.X * ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X)) * f.derivative :=
        reducedHypPolyUnivariate_succ_pos_pos (by omega) (by omega) hr hs
      have hcoeff_pos : 0 < F.coeff (reducedDeg p q n + 1) := by
        rw [hF_eq]
        exact coeff_top_succ_of_s_pos (p := p) ih_deg ih_neg.leadingCoeff_pos hs
      have hdeg_le : F.natDegree ≤ reducedDeg p q n + 1 := by
        rw [← reducedDeg_succ_pos_pos (by omega) (by omega) hr hs]
        exact natDegree_evalOneUnivariate_le
          (isHomogeneous_reducedHypPoly (R := ℝ) (by omega) (by omega) (n + 1))
      have hF_deg : F.natDegree = reducedDeg p q n + 1 :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_pos.ne')
      have hF_lead : 0 < F.leadingCoeff := by rwa [leadingCoeff, hF_deg]
      have hF_ne : F ≠ 0 := leadingCoeff_ne_zero.mp hF_lead.ne'
      obtain ⟨hF_sp, hfF_weak⟩ := splits_and_hasInterlacingRoots_of_linearCombination_nonpos hF_eq
        (Or.inr (by omega)) ih_neg.ne_zero ih_neg.splits hg_neg.splits
        hgf_strict.hasInterlacingRoots
        (mul_pos hF_lead hg_neg.leadingCoeff_pos) fun x hx ↦ by
          have hx_neg : x < 0 := ih_neg.root_lt_zero ((mem_roots ih_neg.ne_zero).mpr hx)
          simp only [eval_mul, eval_sub, eval_natCast, eval_X]
          have hqx : (q : ℝ) * x ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) q) hx_neg.le
          have hpx : 0 < (p : ℝ) - (q : ℝ) * x := by linarith
          exact (mul_neg_of_neg_of_pos hx_neg hpx).le
      have hcop : IsCoprime f F := by
        classical
        set d := EuclideanDomain.gcd f F
        have hd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f F
        have hd_F : d ∣ F := EuclideanDomain.gcd_dvd_right f F
        have hd0 : d ≠ 0 := fun h0 ↦
          ih_neg.ne_zero (by rcases hd_f with ⟨u, hu⟩; rw [hu, h0, zero_mul])
        have hd_deg : d.natDegree = 0 := by
          by_contra hne
          have hd_sp : d.Splits := ih_neg.splits.of_dvd ih_neg.ne_zero hd_f
          have hcard : 0 < d.roots.card := by rw [← hd_sp.natDegree_eq_card_roots]; omega
          rcases Multiset.card_pos_iff_exists_mem.mp hcard with ⟨r, hr⟩
          have hdr : d.eval r = 0 := (mem_roots hd0).mp hr
          have hfr : f.eval r = 0 := by rcases hd_f with ⟨u, hu⟩; rw [hu, eval_mul, hdr, zero_mul]
          have hFr : F.eval r = 0 := by rcases hd_F with ⟨u, hu⟩; rw [hu, eval_mul, hdr, zero_mul]
          have hx_neg : r < 0 := ih_neg.root_lt_zero ((mem_roots ih_neg.ne_zero).mpr hfr)
          have hb_neg : (Polynomial.X * ((p : ℝ[X]) - (q : ℝ[X]) * Polynomial.X)).eval r < 0 := by
            simp only [eval_mul, eval_sub, eval_natCast, eval_X]
            have hqr : (q : ℝ) * r ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) q) hx_neg.le
            have hpr : 0 < (p : ℝ) - (q : ℝ) * r := by linarith
            exact mul_neg_of_neg_of_pos hx_neg hpr
          rw [eval_mul] at hb_neg
          have hg_ne : f.derivative.eval r ≠ 0 := fun hgr ↦ by
            rcases hgf_strict.isCoprime with ⟨u, v, huv⟩
            have hev := congrArg (fun P : ℝ[X] ↦ P.eval r) huv
            simp [hfr, hgr] at hev
          have hevF := congrArg (fun P : ℝ[X] ↦ P.eval r) hF_eq
          simp only [eval_add, eval_mul, hfr, mul_zero, zero_add] at hevF
          rw [hFr] at hevF
          exact mul_ne_zero hb_neg.ne hg_ne hevF.symm
        have hdu : IsUnit d := by
          rw [eq_C_of_natDegree_eq_zero hd_deg]
          exact isUnit_C.mpr (Ne.isUnit fun hc ↦
            hd0 (by rw [eq_C_of_natDegree_eq_zero hd_deg, hc, C_0]))
        rcases hdu.exists_right_inv with ⟨u, hu⟩
        exact ⟨u * EuclideanDomain.gcdA f F, u * EuclideanDomain.gcdB f F, by
          have hbez := EuclideanDomain.gcd_eq_gcd_ab f F
          calc (u * EuclideanDomain.gcdA f F) * f + (u * EuclideanDomain.gcdB f F) * F
              = (f * EuclideanDomain.gcdA f F + F * EuclideanDomain.gcdB f F) * u := by ring
            _ = d * u := by rw [← hbez]
            _ = 1 := hu⟩
      exact ⟨⟨⟨hF_sp, hF_lead⟩, hfF_weak.nodup_right_of_isCoprime ih_neg.ne_zero hF_ne hcop,
        hF_roots_neg⟩, by rw [hF_deg, reducedDeg_succ_pos_pos (by omega) (by omega) hr hs]⟩

/-- Main Theorem `\label{thm.xhat.realrooted}`: for all $p, q \ge 3$ and all $n \ge 3$, the
univariate reduced hyperbolic polynomial $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ is
real-rooted (`Splits` over $\mathbb{R}$). -/
theorem reducedHypPolyUnivariate_splits {p q n : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hn : 3 ≤ n) :
    (reducedHypPolyUnivariate ℝ p q n).Splits :=
  (reducedHypPolyUnivariate_hasSimpleNegRoots hp hq hn).1.splits

/-- Consequence of Theorem `\label{thm.xhat.realrooted}`: for all $p, q \ge 3$ and $n \ge 3$, the
coefficients of $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ are strictly Newton
ultra-log-concave. -/
theorem reducedHypPolyUnivariate_hasStrictUltraLogConcaveCoeffsAt {p q n : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hn : 3 ≤ n) :
    (reducedHypPolyUnivariate ℝ p q n).HasStrictUltraLogConcaveCoeffsAt
      (reducedDeg p q n) := by
  obtain ⟨hneg, hdeg⟩ := reducedHypPolyUnivariate_hasSimpleNegRoots hp hq hn
  exact hdeg ▸ hneg.hasStrictUltraLogConcaveCoeffsAt

/-- Consequence of Theorem `\label{thm.xhat.realrooted}`: for all $p, q \ge 3$ and $n \ge 3$, the
coefficients of $\widehat{X}_n^{\langle p, q \rangle}(x, 1)$ are unimodal. -/
theorem reducedHypPolyUnivariate_isUnimodalFin {p q n : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hn : 3 ≤ n) :
    IsUnimodalFin fun i : Fin (reducedDeg p q n + 1) ↦
      (reducedHypPolyUnivariate ℝ p q n).coeff i := by
  obtain ⟨hneg, hdeg⟩ := reducedHypPolyUnivariate_hasSimpleNegRoots hp hq hn
  exact hneg.isNonposRealRooted.isUnimodalFin hdeg.le

end MainRealRooted

end Papers.arxiv_2610_37931
