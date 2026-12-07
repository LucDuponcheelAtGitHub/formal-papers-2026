module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, "Dual Gauss--Legendre
   polynomials", arXiv:2606.11355 (v1), https://arxiv.org/abs/2606.11355. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Core Definitions for Dual Gauss--Legendre Polynomials

Defines the polynomial antiderivative normalized at `-1` (`polyAntideriv`), the Gauss--Legendre
nodes and quadrature weights (`tauNode`, `glWeight`, `glQuadrature`), the auxiliary and primary
Gauss--Legendre basis polynomials (`glAuxPoly` $G_i^n$ and `glPoly` $F_i^n$), the weighted Jacobi
inner product (`jacobiInner`), the dual basis predicate (`IsDualBasisOn`), and the explicit dual
polynomial families (`dualGLAuxPoly` $dG_j^n(\cdot; \alpha, \beta)$ and `dualGLPoly`
$dF_j^n(\cdot; \alpha, \beta)$), together with basic degree, endpoint, and linearity API lemmas.

## Main declarations

* `Papers.arxiv_2606_11355.polyAntideriv`, `Papers.arxiv_2606_11355.tauNode`,
  `Papers.arxiv_2606_11355.glWeight`, `Papers.arxiv_2606_11355.glQuadrature`,
  `Papers.arxiv_2606_11355.lagrangeNodePoly`, `Papers.arxiv_2606_11355.legendreQuotientPoly`.
* `Papers.arxiv_2606_11355.glAuxPoly`, `Papers.arxiv_2606_11355.glPoly`,
  `Papers.arxiv_2606_11355.sum_glPoly`.
* `Papers.arxiv_2606_11355.jacobiInner`, `Papers.arxiv_2606_11355.IsDualBasisOn`.
* `Papers.arxiv_2606_11355.dualGLAuxCoeff`, `Papers.arxiv_2606_11355.dualGLAuxPoly`,
  `Papers.arxiv_2606_11355.dualGLCoeff`, `Papers.arxiv_2606_11355.dualGLPoly`.

## Source correspondence

* Compiled source `GL-dual-basis.tex` (`arXiv:2606.11355v2`):
  - `\label{A:Assumption-1}`,
    `\label{E:GL-quadrature}`: `tauNode`, `glWeight`, `glQuadrature`.
  - `\label{E:Def-F^n_i}`, `\label{E:Def-G^n_i}`: `glAuxPoly`, `glPoly`.
  - `\label{S:DualBases}`: `IsDualBasisOn`.
  - `\label{E:JacobiInnerP}`, `\label{E:Def-L^n_i}`: `jacobiInner`, `lagrangeNodePoly`.
  - `\label{E:Convention}`, `\label{T:dual-F^n_i}`:
    `shiftedJacobi`, `dualGLAuxCoeff`, `dualGLAuxPoly`, `dualGLCoeff`, `dualGLPoly`.

## Formalization Notes

None in the definitions themselves; see `README.md#formalization-notes` for scaling typos
in Section 4.1 and index typos in Section 3.3 / Section 4.2.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2606_11355

section Antiderivative

/-- Term-by-term formal antiderivative of a real polynomial normalized to vanish at `-1`. -/
def polyAntideriv (p : ℝ[X]) : ℝ[X] :=
  let F := ∑ k ∈ range (p.natDegree + 1), C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)
  F - C (F.eval (-1))

/-- Definitional unfolding of `polyAntideriv`. -/
theorem polyAntideriv_def (p : ℝ[X]) :
    polyAntideriv p =
      (∑ k ∈ range (p.natDegree + 1), C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)) -
        C ((∑ k ∈ range (p.natDegree + 1),
          C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)).eval (-1)) :=
  (rfl)

/-- Formal derivative of `polyAntideriv p` equals `p`. -/
@[simp]
theorem derivative_polyAntideriv (p : ℝ[X]) : (polyAntideriv p).derivative = p := by
  rw [polyAntideriv_def, derivative_sub, derivative_C, sub_zero, derivative_sum]
  have hterm : ∀ k ∈ range (p.natDegree + 1),
      (C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)).derivative = C (p.coeff k) * X ^ k := by
    intro k _
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [derivative_C_mul, derivative_pow, derivative_X, mul_one, ← mul_assoc,
      ← map_mul, Nat.add_sub_cancel]
    push_cast
    rw [div_mul_cancel₀ _ hk]
  rw [sum_congr rfl hterm]
  simp_rw [C_mul_X_pow_eq_monomial]
  exact p.as_sum_range.symm

/-- Left-endpoint vanishing `(polyAntideriv p).eval (-1) = 0`. -/
@[simp]
theorem eval_neg_one_polyAntideriv (p : ℝ[X]) : (polyAntideriv p).eval (-1) = 0 := by
  rw [polyAntideriv_def]; simp

/-- Fundamental theorem of calculus evaluation
`(polyAntideriv p).eval t = ∫ x in (-1 : ℝ)..t, p.eval x`. -/
theorem eval_polyAntideriv_eq_integral (p : ℝ[X]) (t : ℝ) :
    (polyAntideriv p).eval t = ∫ x in (-1 : ℝ)..t, p.eval x := by
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ (polyAntideriv p).eval s) (p.eval x) x := fun x _ ↦ by
    simpa [derivative_polyAntideriv] using (polyAntideriv p).hasDerivAt x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (p.continuous.intervalIntegrable (-1) t), eval_neg_one_polyAntideriv, sub_zero]

/-- Degree bound `(polyAntideriv p).degree ≤ p.natDegree + 1`. -/
theorem degree_polyAntideriv_le (p : ℝ[X]) :
    (polyAntideriv p).degree ≤ ((p.natDegree + 1 : ℕ) : WithBot ℕ) := by
  rw [polyAntideriv_def]
  refine (degree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hkn : k ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine (degree_mul_le _ _).trans ?_
    have h1 : (C (p.coeff k / ((k : ℝ) + 1))).degree ≤ 0 := degree_C_le
    have h2 : (X ^ (k + 1) : ℝ[X]).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := degree_X_pow_le (k + 1)
    refine (add_le_add h1 h2).trans ?_
    rw [zero_add]
    exact WithBot.coe_le_coe.mpr (Nat.succ_le_succ hkn)
  · exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))

end Antiderivative

section NodesWeightsAndGLBasis

/-- The `i`-th zero $\tau_i^{(n)} \in (-1, 1)$ of the `n`-th Legendre polynomial
`jacobiPoly ℝ 0 0 n`, ordered strictly increasingly for `i : Fin n`. -/
def tauNode (n : ℕ) (i : Fin n) : ℝ :=
  jacobiZero 0 0 n i

/-- Definitional unfolding of `tauNode`. -/
theorem tauNode_def (n : ℕ) (i : Fin n) : tauNode n i = jacobiZero 0 0 n i :=
  (rfl)

/-- Strict monotonicity of the Gauss--Legendre nodes `tauNode n`. -/
theorem strictMono_tauNode (n : ℕ) : StrictMono (tauNode n) :=
  strictMono_jacobiZero (by norm_num) (by norm_num) n

/-- Every Gauss--Legendre node lies in the open interval `(-1, 1)`. -/
theorem tauNode_mem_Ioo (n : ℕ) (i : Fin n) : tauNode n i ∈ Set.Ioo (-1 : ℝ) 1 :=
  jacobiZero_mem_Ioo (by norm_num) (by norm_num) n i

/-- Each Gauss--Legendre node `tauNode n i` is a root of the `n`-th Legendre polynomial. -/
@[simp]
theorem eval_tauNode (n : ℕ) (i : Fin n) :
    (jacobiPoly ℝ 0 0 n).eval (tauNode n i) = 0 :=
  eval_jacobiZero (by norm_num) (by norm_num) n i

/-- The `i`-th Gauss--Legendre quadrature weight $\omega_i^n$ on `n` nodes. -/
def glWeight (n : ℕ) (i : Fin n) : ℝ :=
  gaussJacobiWeight 0 0 n i

/-- Definitional unfolding of `glWeight`. -/
theorem glWeight_def (n : ℕ) (i : Fin n) : glWeight n i = gaussJacobiWeight 0 0 n i :=
  (rfl)

/-- Strict positivity of every Gauss--Legendre quadrature weight `glWeight n i`. -/
theorem glWeight_pos (n : ℕ) (i : Fin n) : 0 < glWeight n i :=
  gaussJacobiWeight_pos (by norm_num) (by norm_num) n i

/-- Nonvanishing of every Gauss--Legendre quadrature weight `glWeight n i`. -/
theorem glWeight_ne_zero (n : ℕ) (i : Fin n) : glWeight n i ≠ 0 :=
  (glWeight_pos n i).ne'

/-- Sum of the `n`-point Gauss--Legendre quadrature weights equals `2` for `0 < n`. -/
theorem sum_glWeight {n : ℕ} (hn : 0 < n) : ∑ i : Fin n, glWeight n i = 2 := by
  have h := sum_gaussJacobiWeight (α := 0) (β := 0) (by norm_num) (by norm_num) hn
  rwa [jacobiNormSq_zero_zero, Nat.cast_zero, mul_zero, zero_add, div_one] at h

/-- The `n`-point Gauss--Legendre quadrature operator
$Q_n^{GL}(f) = \sum_{i=1}^n \omega_i f(\tau_i)$. -/
def glQuadrature (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, glWeight n i * f (tauNode n i)

/-- Definitional unfolding of `glQuadrature`. -/
theorem glQuadrature_def (n : ℕ) (f : ℝ → ℝ) :
    glQuadrature n f = ∑ i : Fin n, glWeight n i * f (tauNode n i) :=
  (rfl)

/-- Exactness of `n`-point Gauss--Legendre quadrature for polynomials of degree `< 2 * n`. -/
theorem integral_eq_glQuadrature (n : ℕ) {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) :
    ∫ x in (-1 : ℝ)..1, p.eval x = glQuadrature n (fun x ↦ p.eval x) := by
  have h := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight
    (α := 0) (β := 0) (by norm_num) (by norm_num) n hp
  simpa [jacobiWeight_def, glQuadrature_def, glWeight_def, tauNode_def] using h

/-- Exactness of `n`-point Gauss--Legendre quadrature for polynomials of `natDegree < 2 * n`. -/
theorem integral_eq_glQuadrature_of_natDegree_lt {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < 2 * n) :
    ∫ x in (-1 : ℝ)..1, p.eval x = glQuadrature n (fun x ↦ p.eval x) := by
  have h := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
    (α := 0) (β := 0) (by norm_num) (by norm_num) hp
  simpa [jacobiWeight_def, glQuadrature_def, glWeight_def, tauNode_def] using h

/-- The `i`-th Lagrange basis polynomial $L_i^n$ associated with the Gauss--Legendre nodes
`tauNode n`. -/
def lagrangeNodePoly (n : ℕ) (i : Fin n) : ℝ[X] :=
  Lagrange.basis univ (tauNode n) i

/-- Definitional unfolding of `lagrangeNodePoly`. -/
theorem lagrangeNodePoly_def (n : ℕ) (i : Fin n) :
    lagrangeNodePoly n i = Lagrange.basis univ (tauNode n) i :=
  (rfl)

/-- Kronecker delta evaluation of `lagrangeNodePoly n i` at `tauNode n i`. -/
@[simp]
theorem eval_lagrangeNodePoly_self (n : ℕ) (i : Fin n) :
    (lagrangeNodePoly n i).eval (tauNode n i) = 1 := by
  rw [lagrangeNodePoly_def]
  exact Lagrange.eval_basis_self (strictMono_tauNode n).injective.injOn (mem_univ i)

/-- Kronecker delta evaluation of `lagrangeNodePoly n i` at `tauNode n j` for `i ≠ j`. -/
theorem eval_lagrangeNodePoly_of_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (lagrangeNodePoly n i).eval (tauNode n j) = 0 := by
  rw [lagrangeNodePoly_def]
  exact Lagrange.eval_basis_of_ne hij (mem_univ j)

/-- Degree of `lagrangeNodePoly n i` is `n - 1`. -/
theorem degree_lagrangeNodePoly (n : ℕ) (i : Fin n) :
    (lagrangeNodePoly n i).degree = ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [lagrangeNodePoly_def]
  have hinj : Set.InjOn (tauNode n) (univ : Finset (Fin n)) :=
    (strictMono_tauNode n).injective.injOn
  simpa using Lagrange.degree_basis hinj (mem_univ i)

/-- Natural degree of `lagrangeNodePoly n i` is `n - 1`. -/
theorem natDegree_lagrangeNodePoly (n : ℕ) (i : Fin n) :
    (lagrangeNodePoly n i).natDegree = n - 1 := by
  rw [lagrangeNodePoly_def]
  have hinj : Set.InjOn (tauNode n) (univ : Finset (Fin n)) :=
    (strictMono_tauNode n).injective.injOn
  simpa using Lagrange.natDegree_basis hinj (mem_univ i)

/-- Lagrange interpolation identity on Gauss--Legendre nodes for any polynomial of degree `< n`. -/
theorem poly_eq_sum_lagrangeNodePoly {n : ℕ} {q : ℝ[X]} (hq : q.degree < (n : ℕ)) :
    q = ∑ i : Fin n, C (q.eval (tauNode n i)) * lagrangeNodePoly n i := by
  have hinj : Set.InjOn (tauNode n) (univ : Finset (Fin n)) :=
    (strictMono_tauNode n).injective.injOn
  have h := Lagrange.eq_interpolate hinj (by simpa using hq)
  rw [Lagrange.interpolate_apply] at h
  simpa [lagrangeNodePoly_def] using h

/-- Integral characterization $\omega_i = \int_{-1}^1 L_i^n(x)\,dx$ of the Gauss--Legendre
weights. -/
theorem glWeight_eq_integral_lagrangeNodePoly (n : ℕ) (i : Fin n) :
    glWeight n i = ∫ x in (-1 : ℝ)..1, (lagrangeNodePoly n i).eval x := by
  have htau : tauNode n = jacobiZero 0 0 n := funext fun k ↦ tauNode_def n k
  rw [glWeight_def, gaussJacobiWeight_def, lagrangeNodePoly_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp [jacobiWeight_def, htau]

/-- Exact polynomial quotient $P_n(X) / (X - \tau_i)$ dividing out the `i`-th Legendre root. -/
def legendreQuotientPoly (n : ℕ) (i : Fin n) : ℝ[X] :=
  jacobiPoly ℝ 0 0 n / (X - C (tauNode n i))

/-- Definitional unfolding of `legendreQuotientPoly`. -/
theorem legendreQuotientPoly_def (n : ℕ) (i : Fin n) :
    legendreQuotientPoly n i = jacobiPoly ℝ 0 0 n / (X - C (tauNode n i)) :=
  (rfl)

/-- Multiplication by `(X - C (tauNode n i))` recovers `jacobiPoly ℝ 0 0 n`. -/
theorem X_sub_tauNode_mul_legendreQuotientPoly (n : ℕ) (i : Fin n) :
    (X - C (tauNode n i)) * legendreQuotientPoly n i = jacobiPoly ℝ 0 0 n := by
  rw [legendreQuotientPoly_def]
  exact mul_div_eq_iff_isRoot.mpr (by rw [IsRoot.def, eval_tauNode])

/-- Natural degree of `legendreQuotientPoly n i` is `n - 1` for `0 < n`. -/
theorem natDegree_legendreQuotientPoly {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (legendreQuotientPoly n i).natDegree = n - 1 := by
  have hmul := X_sub_tauNode_mul_legendreQuotientPoly n i
  have hPne : jacobiPoly ℝ 0 0 n ≠ 0 := jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 n
  have hQne : legendreQuotientPoly n i ≠ 0 := fun h0 ↦ hPne (by rw [← hmul, h0, mul_zero])
  have hdeg := congrArg natDegree hmul
  rw [natDegree_mul (X_sub_C_ne_zero _) hQne, natDegree_X_sub_C,
    natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) n] at hdeg
  omega

/-- Auxiliary polynomials $G_i^n$ ($0 \le i \le n$) generating the Gauss--Legendre basis, with
$G_0^n = 1/2$ and
$G_{k+1}^n(t) = \frac{n P_{n-1}(\tau_k)}{2}\int_{-1}^t \frac{P_n(x)}{x-\tau_k} dx - \frac{1}{2}$. -/
def glAuxPoly (n : ℕ) (i : Fin (n + 1)) : ℝ[X] :=
  Fin.cases (C (1 / 2 : ℝ))
    (fun k : Fin n ↦
      C ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) / 2) *
        polyAntideriv (legendreQuotientPoly n k) - C (1 / 2 : ℝ))
    i

/-- Value of `glAuxPoly n 0` is the constant polynomial `1 / 2`. -/
@[simp]
theorem glAuxPoly_zero (n : ℕ) : glAuxPoly n 0 = C (1 / 2 : ℝ) :=
  (rfl)

/-- Value of `glAuxPoly n k.succ` for `k : Fin n`. -/
theorem glAuxPoly_succ_eq (n : ℕ) (k : Fin n) :
    glAuxPoly n k.succ =
      C ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) / 2) *
        polyAntideriv (legendreQuotientPoly n k) - C (1 / 2 : ℝ) :=
  (rfl)

/-- Integral evaluation formula for `glAuxPoly n k.succ` at any `t : ℝ`. -/
theorem glAuxPoly_succ_eval (n : ℕ) (k : Fin n) (t : ℝ) :
    (glAuxPoly n k.succ).eval t =
      ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) / 2) *
        (∫ x in (-1 : ℝ)..t, (legendreQuotientPoly n k).eval x) - 1 / 2 := by
  rw [glAuxPoly_succ_eq, eval_sub, eval_mul, eval_C, eval_C, eval_polyAntideriv_eq_integral]

/-- Derivative of `glAuxPoly n k.succ`. -/
theorem glAuxPoly_succ_derivative (n : ℕ) (k : Fin n) :
    (glAuxPoly n k.succ).derivative =
      C ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) / 2) *
        legendreQuotientPoly n k := by
  rw [glAuxPoly_succ_eq, derivative_sub, derivative_C, sub_zero, derivative_C_mul,
    derivative_polyAntideriv]

/-- Left-endpoint evaluation `(glAuxPoly n i).eval (-1)`. -/
@[simp]
theorem eval_neg_one_glAuxPoly (n : ℕ) (i : Fin (n + 1)) :
    (glAuxPoly n i).eval (-1) = if i = 0 then 1 / 2 else -(1 / 2 : ℝ) := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp
  · simp [glAuxPoly_succ_eq, sub_eq_add_neg]

/-- Degree bound `(glAuxPoly n i).degree ≤ n`. -/
theorem degree_glAuxPoly_le (n : ℕ) (i : Fin (n + 1)) :
    (glAuxPoly n i).degree ≤ (n : WithBot ℕ) := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [glAuxPoly_zero]; exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))
  · have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos k).ne'
    rw [glAuxPoly_succ_eq]
    refine (degree_sub_le _ _).trans
      (max_le ?_ (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
    refine (degree_mul_le _ _).trans ?_
    have hd1 : (C ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) / 2)).degree ≤ 0 :=
      degree_C_le
    have hd2 : (polyAntideriv (legendreQuotientPoly n k)).degree ≤ (n : WithBot ℕ) := by
      refine (degree_polyAntideriv_le _).trans ?_
      rw [natDegree_legendreQuotientPoly hn k, Nat.sub_add_cancel hn]
    simpa using add_le_add hd1 hd2

/-- Natural degree bound `(glAuxPoly n i).natDegree ≤ n`. -/
theorem natDegree_glAuxPoly_le (n : ℕ) (i : Fin (n + 1)) : (glAuxPoly n i).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_glAuxPoly_le n i)

/-- The `i`-th Gauss--Legendre polynomial $F_i^n = G_i^n - G_{i+1}^n$ ($0 \le i \le n$), with
$G_{n+1}^n = -1/2$. -/
def glPoly (n : ℕ) (i : Fin (n + 1)) : ℝ[X] :=
  glAuxPoly n i -
    if h : (i : ℕ) < n then glAuxPoly n ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩ else C (-(1 / 2 : ℝ))

/-- Definitional unfolding of `glPoly`. -/
theorem glPoly_def (n : ℕ) (i : Fin (n + 1)) :
    glPoly n i = glAuxPoly n i -
      if h : (i : ℕ) < n then
        glAuxPoly n ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩
      else C (-(1 / 2 : ℝ)) :=
  (rfl)

/-- Difference formula `glPoly n k.castSucc = glAuxPoly n k.castSucc - glAuxPoly n k.succ`
for `k : Fin n`. -/
theorem glPoly_castSucc (n : ℕ) (k : Fin n) :
    glPoly n k.castSucc = glAuxPoly n k.castSucc - glAuxPoly n k.succ := by
  rw [glPoly_def]
  simp [k.isLt, Fin.succ]

/-- Boundary formula `glPoly n (Fin.last n) = glAuxPoly n (Fin.last n) - C (-(1 / 2))`. -/
theorem glPoly_last (n : ℕ) :
    glPoly n (Fin.last n) = glAuxPoly n (Fin.last n) - C (-(1 / 2 : ℝ)) := by
  rw [glPoly_def]; simp

/-- Degree bound `(glPoly n i).degree ≤ n`. -/
theorem degree_glPoly_le (n : ℕ) (i : Fin (n + 1)) :
    (glPoly n i).degree ≤ (n : WithBot ℕ) := by
  rw [glPoly_def]
  refine (degree_sub_le _ _).trans (max_le (degree_glAuxPoly_le n i) ?_)
  split_ifs with h
  · exact degree_glAuxPoly_le n _
  · exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))

/-- Natural degree bound `(glPoly n i).natDegree ≤ n`. -/
theorem natDegree_glPoly_le (n : ℕ) (i : Fin (n + 1)) : (glPoly n i).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_glPoly_le n i)

/-- Partition of unity property $\sum_{i=0}^n F_i^n = 1$ of Gauss--Legendre polynomials. -/
theorem sum_glPoly (n : ℕ) : ∑ i : Fin (n + 1), glPoly n i = 1 := by
  rw [Fin.sum_univ_castSucc, glPoly_last]
  let f : ℕ → ℝ[X] := fun i ↦ if h : i ≤ n then glAuxPoly n ⟨i, Nat.lt_succ_of_le h⟩ else 0
  have hcast : ∑ k : Fin n, glPoly n k.castSucc = glAuxPoly n 0 - glAuxPoly n (Fin.last n) := by
    simp_rw [glPoly_castSucc]
    have hsum : ∑ k : Fin n, (glAuxPoly n k.castSucc - glAuxPoly n k.succ) =
        ∑ i ∈ range n, (f i - f (i + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f i - f (i + 1))]
      refine sum_congr rfl fun k _ ↦ ?_
      have hk1 : (k : ℕ) ≤ n := Nat.le_of_lt k.isLt
      have hk2 : (k : ℕ) + 1 ≤ n := Nat.succ_le_of_lt k.isLt
      have hc : k.castSucc = ⟨(k : ℕ), Nat.lt_succ_of_le hk1⟩ := rfl
      have hs : k.succ = ⟨(k : ℕ) + 1, Nat.lt_succ_of_le hk2⟩ := rfl
      simp [f, hk1, hk2, hc, hs]
    rw [hsum, Finset.sum_range_sub' f n]
    simp [f, Fin.zero_eta, Fin.last]
  rw [hcast, glAuxPoly_zero, C_neg]
  have hhalf : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : ℝ[X]) := by
    rw [← map_add]; norm_num
  linear_combination hhalf

end NodesWeightsAndGLBasis

section JacobiInnerAndDualBasis

/-- The weighted Jacobi inner product $\langle f, g \rangle_{\alpha,\beta} =
\int_{-1}^1 (1 - x)^\alpha (1 + x)^\beta f(x) g(x)\,dx$ on polynomials. -/
def jacobiInner (α β : ℝ) (f g : ℝ[X]) : ℝ :=
  ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * f.eval x * g.eval x

/-- Definitional unfolding of `jacobiInner`. -/
theorem jacobiInner_def (α β : ℝ) (f g : ℝ[X]) :
    jacobiInner α β f g = ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * f.eval x * g.eval x :=
  (rfl)

/-- Symmetry of `jacobiInner`. -/
theorem jacobiInner_comm (α β : ℝ) (f g : ℝ[X]) :
    jacobiInner α β f g = jacobiInner α β g f := by
  simp only [jacobiInner_def]
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma intervalIntegrable_jacobiWeight_mul_poly_mul (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (f g : ℝ[X]) :
    IntervalIntegrable (fun x ↦ jacobiWeight α β x * f.eval x * g.eval x) volume (-1) 1 := by
  simpa [jacobiWeight_def, mul_assoc] using intervalIntegrable_jacobiWeight_mul hα hβ
    (f := fun x ↦ f.eval x * g.eval x) (f.continuous.mul g.continuous).continuousOn

/-- Left additivity of `jacobiInner` for `-1 < α` and `-1 < β`. -/
theorem jacobiInner_add_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (f₁ f₂ g : ℝ[X]) :
    jacobiInner α β (f₁ + f₂) g = jacobiInner α β f₁ g + jacobiInner α β f₂ g := by
  simp only [jacobiInner_def, eval_add]
  have hfun : (fun x ↦ jacobiWeight α β x * (f₁.eval x + f₂.eval x) * g.eval x) =
      (fun x ↦ jacobiWeight α β x * f₁.eval x * g.eval x +
        jacobiWeight α β x * f₂.eval x * g.eval x) := by ext x; ring
  rw [hfun, intervalIntegral.integral_add
    (intervalIntegrable_jacobiWeight_mul_poly_mul α β hα hβ f₁ g)
    (intervalIntegrable_jacobiWeight_mul_poly_mul α β hα hβ f₂ g)]

/-- Right additivity of `jacobiInner` for `-1 < α` and `-1 < β`. -/
theorem jacobiInner_add_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (f g₁ g₂ : ℝ[X]) :
    jacobiInner α β f (g₁ + g₂) = jacobiInner α β f g₁ + jacobiInner α β f g₂ := by
  rw [jacobiInner_comm, jacobiInner_add_left hα hβ, jacobiInner_comm α β g₁ f,
    jacobiInner_comm α β g₂ f]

/-- Left scalar linearity of `jacobiInner`. -/
theorem jacobiInner_smul_left (α β c : ℝ) (f g : ℝ[X]) :
    jacobiInner α β (C c * f) g = c * jacobiInner α β f g := by
  simp only [jacobiInner_def, eval_mul, eval_C]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Right scalar linearity of `jacobiInner`. -/
theorem jacobiInner_smul_right (α β c : ℝ) (f g : ℝ[X]) :
    jacobiInner α β f (C c * g) = c * jacobiInner α β f g := by
  rw [jacobiInner_comm, jacobiInner_smul_left, jacobiInner_comm]

/-- Left finite-sum linearity of `jacobiInner`. -/
theorem jacobiInner_sum_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ[X]) (g : ℝ[X]) :
    jacobiInner α β (∑ i ∈ s, f i) g = ∑ i ∈ s, jacobiInner α β (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jacobiInner_def]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, jacobiInner_add_left hα hβ, ih]

/-- Right finite-sum linearity of `jacobiInner`. -/
theorem jacobiInner_sum_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {ι : Type*} (s : Finset ι)
    (f : ℝ[X]) (g : ι → ℝ[X]) :
    jacobiInner α β f (∑ i ∈ s, g i) = ∑ i ∈ s, jacobiInner α β f (g i) := by
  rw [jacobiInner_comm, jacobiInner_sum_left hα hβ]
  refine sum_congr rfl fun i _ ↦ jacobiInner_comm α β (g i) f

/-- Nonnegativity of `jacobiInner α β f f` on `[-1, 1]`. -/
theorem jacobiInner_self_nonneg (α β : ℝ) (f : ℝ[X]) : 0 ≤ jacobiInner α β f f := by
  rw [jacobiInner_def]
  refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
  have hsq : 0 ≤ f.eval x * f.eval x := mul_self_nonneg _
  have hw := jacobiWeight_nonneg α β hx
  have hmul : jacobiWeight α β x * f.eval x * f.eval x =
      jacobiWeight α β x * (f.eval x * f.eval x) := by ring
  rw [hmul]
  exact mul_nonneg hw hsq

/-- Dual basis predicate on a real submodule `V` with respect to a bilinear pairing `B`:
`b` is a basis of `V`, `d` is a basis of `V`, and `B (b i) (d j) = δ_{ij}`. -/
def IsDualBasisOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (B : E → E → ℝ) {ι : Type*} [DecidableEq ι]
    (b d : ι → E) : Prop :=
  LinearIndependent ℝ b ∧ Submodule.span ℝ (Set.range b) = V ∧
    (∀ i, d i ∈ V) ∧ Submodule.span ℝ (Set.range d) = V ∧
    (∀ i j, B (b i) (d j) = if i = j then 1 else 0)

/-- Definitional characterization of `IsDualBasisOn`. -/
@[simp, grind =]
theorem isDualBasisOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (B : E → E → ℝ) {ι : Type*} [DecidableEq ι]
    (b d : ι → E) :
    IsDualBasisOn V B b d ↔
      LinearIndependent ℝ b ∧ Submodule.span ℝ (Set.range b) = V ∧
        (∀ i, d i ∈ V) ∧ Submodule.span ℝ (Set.range d) = V ∧
        (∀ i j, B (b i) (d j) = if i = j then 1 else 0) :=
  Iff.rfl

end JacobiInnerAndDualBasis

section DualGLDefinitions

/-- Convention $P_{-1}^{(\alpha,\beta)} \equiv 0$, shifting the Jacobi polynomial index by `1`. -/
def shiftedJacobi (α β : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | i + 1 => jacobiPoly ℝ α β i

/-- Value of `shiftedJacobi α β 0`. -/
@[simp]
theorem shiftedJacobi_zero (α β : ℝ) : shiftedJacobi α β 0 = 0 :=
  (rfl)

/-- Value of `shiftedJacobi α β (i + 1)`. -/
@[simp]
theorem shiftedJacobi_succ (α β : ℝ) (i : ℕ) :
    shiftedJacobi α β (i + 1) = jacobiPoly ℝ α β i :=
  (rfl)

/-- Expansion coefficients $c_{ji}^{(\alpha,\beta)}$ of the Jacobi polynomials in the $G^n$ basis,
used to define the dual polynomials $dG_j^n(\cdot; \alpha, \beta)$. -/
def dualGLAuxCoeff (α β : ℝ) (n : ℕ) (j i : Fin (n + 1)) : ℝ :=
  if h : (j : ℕ) = 0 then
    ((ascPochhammer ℝ (i : ℕ)).eval (α + 1) +
      (-1 : ℝ) ^ (i : ℕ) * (ascPochhammer ℝ (i : ℕ)).eval (β + 1)) / ((i : ℕ).factorial : ℝ)
  else
    let k : Fin n := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
    glWeight n k * (((i : ℕ) + α + β + 1) / 2) *
      (shiftedJacobi (α + 1) (β + 1) (i : ℕ)).eval (tauNode n k)

/-- Value of `dualGLAuxCoeff α β n 0 i`. -/
theorem dualGLAuxCoeff_zero (α β : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    dualGLAuxCoeff α β n 0 i =
      ((ascPochhammer ℝ (i : ℕ)).eval (α + 1) +
        (-1 : ℝ) ^ (i : ℕ) * (ascPochhammer ℝ (i : ℕ)).eval (β + 1)) / ((i : ℕ).factorial : ℝ) := by
  rw [dualGLAuxCoeff]; simp

/-- Value of `dualGLAuxCoeff α β n k.succ i` for `k : Fin n`. -/
theorem dualGLAuxCoeff_succ (α β : ℝ) (n : ℕ) (k : Fin n) (i : Fin (n + 1)) :
    dualGLAuxCoeff α β n k.succ i =
      glWeight n k * (((i : ℕ) + α + β + 1) / 2) *
        (shiftedJacobi (α + 1) (β + 1) (i : ℕ)).eval (tauNode n k) := by
  rw [dualGLAuxCoeff]; simp

/-- The dual $G_j^n$ polynomial $dG_j^n(t; \alpha, \beta) =
\sum_{i=0}^n \frac{c_{ji}^{(\alpha,\beta)}}{h_i^{(\alpha,\beta)}} P_i^{(\alpha,\beta)}(t)$. -/
def dualGLAuxPoly (α β : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ[X] :=
  ∑ i : Fin (n + 1), C ((jacobiNormSq α β (i : ℕ))⁻¹ * dualGLAuxCoeff α β n j i) *
    jacobiPoly ℝ α β (i : ℕ)

/-- Definitional unfolding of `dualGLAuxPoly`. -/
theorem dualGLAuxPoly_def (α β : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    dualGLAuxPoly α β n j =
      ∑ i : Fin (n + 1), C ((jacobiNormSq α β (i : ℕ))⁻¹ * dualGLAuxCoeff α β n j i) *
        jacobiPoly ℝ α β (i : ℕ) :=
  (rfl)

/-- Degree bound `(dualGLAuxPoly α β n j).degree ≤ n`. -/
theorem degree_dualGLAuxPoly_le (α β : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    (dualGLAuxPoly α β n j).degree ≤ (n : WithBot ℕ) := by
  rw [dualGLAuxPoly_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (degree_mul_le_of_le degree_C_le (degree_jacobiPoly_le ℝ α β (i : ℕ))).trans ?_
  rw [zero_add]
  exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.isLt)

/-- Expansion coefficients $a_{ji}^{(\alpha,\beta)}$ of the Jacobi polynomials in the $F^n$ basis,
used to define the dual Gauss--Legendre polynomials $dF_j^n(\cdot; \alpha, \beta)$. -/
def dualGLCoeff (α β : ℝ) (n : ℕ) (j i : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (i : ℕ) * (ascPochhammer ℝ (i : ℕ)).eval (β + 1) / ((i : ℕ).factorial : ℝ) +
    (((i : ℕ) + α + β + 1) / 2) *
      ∑ ℓ ∈ filter (fun k : Fin n ↦ (k : ℕ) < (j : ℕ)) univ,
        glWeight n ℓ * (shiftedJacobi (α + 1) (β + 1) (i : ℕ)).eval (tauNode n ℓ)

/-- Definitional unfolding of `dualGLCoeff`. -/
theorem dualGLCoeff_def (α β : ℝ) (n : ℕ) (j i : Fin (n + 1)) :
    dualGLCoeff α β n j i =
      (-1 : ℝ) ^ (i : ℕ) * (ascPochhammer ℝ (i : ℕ)).eval (β + 1) / ((i : ℕ).factorial : ℝ) +
        (((i : ℕ) + α + β + 1) / 2) *
          ∑ ℓ ∈ filter (fun k : Fin n ↦ (k : ℕ) < (j : ℕ)) univ,
            glWeight n ℓ * (shiftedJacobi (α + 1) (β + 1) (i : ℕ)).eval (tauNode n ℓ) :=
  (rfl)

/-- The dual Gauss--Legendre polynomial $dF_j^n(t; \alpha, \beta) =
\sum_{i=0}^n \frac{a_{ji}^{(\alpha,\beta)}}{h_i^{(\alpha,\beta)}} P_i^{(\alpha,\beta)}(t)$. -/
def dualGLPoly (α β : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ[X] :=
  ∑ i : Fin (n + 1), C ((jacobiNormSq α β (i : ℕ))⁻¹ * dualGLCoeff α β n j i) *
    jacobiPoly ℝ α β (i : ℕ)

/-- Definitional unfolding of `dualGLPoly`. -/
theorem dualGLPoly_def (α β : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    dualGLPoly α β n j =
      ∑ i : Fin (n + 1), C ((jacobiNormSq α β (i : ℕ))⁻¹ * dualGLCoeff α β n j i) *
        jacobiPoly ℝ α β (i : ℕ) :=
  (rfl)

/-- Degree bound `(dualGLPoly α β n j).degree ≤ n`. -/
theorem degree_dualGLPoly_le (α β : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    (dualGLPoly α β n j).degree ≤ (n : WithBot ℕ) := by
  rw [dualGLPoly_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (degree_mul_le_of_le degree_C_le (degree_jacobiPoly_le ℝ α β (i : ℕ))).trans ?_
  rw [zero_add]
  exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.isLt)

end DualGLDefinitions

end Papers.arxiv_2606_11355
