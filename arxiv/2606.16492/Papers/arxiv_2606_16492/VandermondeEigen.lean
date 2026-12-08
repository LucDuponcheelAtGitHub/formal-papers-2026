module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Ferrante, "On the Lyapunov equation
   with the state matrix in companion form", arXiv:2606.16492 (v1),
   https://arxiv.org/abs/2606.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16492.Prerequisites.Analysis.Matrix.CompanionLyapunov
public import PaperLib.Analysis.TotalPositivity.JacobiInverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Elementary Symmetric Polynomials, Vandermonde Inverse, and Companion Eigenvectors

This module formalizes Section 3 (*Preliminaries*) of Augusto Ferrante, *"On the Lyapunov equation
with the state matrix in companion form"* (`arXiv:2606.16492v1`,
`Companion-Lyapunov.tex`).

In the paper's notation, the companion matrix $A \in \mathbb{R}^{n \times n}$ associated with a
monic polynomial $a(s) = s^n + a_{n-1}s^{n-1} + \dots + a_1 s + a_0$ has $1$ on the superdiagonal
and $-a_0, \dots, -a_{n-1}$ in its bottom row, so $A = (\mathrm{Matrix.companion}\ n\ a)^\top$ and
$A^\top = \mathrm{Matrix.companion}\ n\ a$. We develop:

1. **Integer-indexed elementary symmetric polynomials** (`elemSymm`, `elemSymmOmit`):
   $\sigma_m(x_1, \dots, x_r)$ and $\sigma_m^{(j)}(\lambda_1, \dots, \lambda_n)$ for
   $m \in \mathbb{Z}$, extending the subset-product sums on $0 \le m \le r$ by $1$ at $m = 0$
   and $0$ outside $[0, r]$, with strict positivity on positive tuples and Pascal's
   single-variable omission identity.
2. **Negated-node Vandermonde matrix and Eisinberg–Fedele inverse formula**
   (`negNodeVandermonde`, `nodeDiffProd`, `vandermondeInvFormula`):
   for pairwise distinct nodes $\lambda_1, \dots, \lambda_n \in \mathbb{R}$, the Vandermonde matrix
   $V = ((-\lambda_i)^{j})_{0 \le i,j < n}$ is invertible with explicit inverse
   $[V^{-1}]_{ij} = \sigma_{n-1-i}^{(j)} / \prod_{k \neq j} (\lambda_k - \lambda_j)$, and when
   $\lambda_1 < \dots < \lambda_n$, the denominator carries exact alternating sign $(-1)^j$.
3. **Eigenvectors and diagonalization of the transposed companion matrix**
   (`companionEigenvector`, `companion_mulVec_companionEigenvector`,
   `negNodeVandermonde_mul_companion_mul_inv`, `linearIndependent_companionEigenvector`,
   `eq_sum_smul_companionEigenvector`):
   for $a(s) = \prod_{k} (s + \lambda_k)$, each column
   $v_j = (\sigma_{n-1}^{(j)}, \dots, \sigma_0^{(j)})^\top$ satisfies $A^\top v_j = -\lambda_j v_j$,
   $V A^\top V^{-1} = \mathrm{diag}(-\lambda_1, \dots, -\lambda_n)$, and when the nodes $\lambda_j$
   are pairwise distinct, $(v_j)$ is a basis of $\mathbb{R}^n$ with explicit expansion
   coefficients $\alpha_j = (V q)_j / \prod_{k \neq j} (\lambda_k - \lambda_j)$.

## Main declarations

- `Papers.arxiv_2606_16492.elemSymm`, `Papers.arxiv_2606_16492.elemSymm_def`,
  `Papers.arxiv_2606_16492.elemSymm_zero`, `Papers.arxiv_2606_16492.elemSymm_of_neg`,
  `Papers.arxiv_2606_16492.elemSymm_of_gt`,
  `Papers.arxiv_2606_16492.elemSymm_eq_sum_powersetCard`,
  `Papers.arxiv_2606_16492.elemSymm_pos_of_pos`.
- `Papers.arxiv_2606_16492.elemSymmOmit`, `Papers.arxiv_2606_16492.elemSymmOmit_def`,
  `Papers.arxiv_2606_16492.elemSymmOmit_zero`, `Papers.arxiv_2606_16492.elemSymmOmit_of_neg`,
  `Papers.arxiv_2606_16492.elemSymmOmit_of_ge`,
  `Papers.arxiv_2606_16492.elemSymmOmit_eq_sum_powersetCard`,
  `Papers.arxiv_2606_16492.elemSymmOmit_pos_of_pos`,
  `Papers.arxiv_2606_16492.elemSymm_eq_elemSymmOmit_add_mul`.
- `Papers.arxiv_2606_16492.negNodeVandermonde`,
  `Papers.arxiv_2606_16492.negNodeVandermonde_def`,
  `Papers.arxiv_2606_16492.negNodeVandermonde_apply`,
  `Papers.arxiv_2606_16492.negNodeVandermonde_eq_vandermonde_mul_altSign`.
- `Papers.arxiv_2606_16492.nodeDiffProd`, `Papers.arxiv_2606_16492.nodeDiffProd_def`,
  `Papers.arxiv_2606_16492.nodeDiffProd_ne_zero`, `Papers.arxiv_2606_16492.sign_nodeDiffProd`,
  `Papers.arxiv_2606_16492.sign_nodeDiffProd_pos`.
- `Papers.arxiv_2606_16492.vandermondeInvFormula`,
  `Papers.arxiv_2606_16492.vandermondeInvFormula_def`,
  `Papers.arxiv_2606_16492.vandermondeInvFormula_apply`,
  `Papers.arxiv_2606_16492.companionEigenvector`,
  `Papers.arxiv_2606_16492.companionEigenvector_def`,
  `Papers.arxiv_2606_16492.companionEigenvector_apply`,
  `Papers.arxiv_2606_16492.companionEigenvector_pos_of_pos`.
- `Papers.arxiv_2606_16492.prod_X_add_C_eq_sum_elemSymm`,
  `Papers.arxiv_2606_16492.coeff_prod_X_add_C`,
  `Papers.arxiv_2606_16492.prod_erase_X_add_C_eq_sum_elemSymmOmit`,
  `Papers.arxiv_2606_16492.prod_erase_X_add_C_eq_sum_companionEigenvector`,
  `Papers.arxiv_2606_16492.negNodeVandermonde_mulVec_companionEigenvector`,
  `Papers.arxiv_2606_16492.negNodeVandermonde_mul_vandermondeInvFormula`,
  `Papers.arxiv_2606_16492.vandermondeInvFormula_mul_negNodeVandermonde`,
  `Papers.arxiv_2606_16492.isUnit_negNodeVandermonde`,
  `Papers.arxiv_2606_16492.inv_negNodeVandermonde`.
- `Papers.arxiv_2606_16492.companion_mulVec_companionEigenvector`,
  `Papers.arxiv_2606_16492.negNodeVandermonde_mul_companion`,
  `Papers.arxiv_2606_16492.negNodeVandermonde_mul_companion_mul_inv`,
  `Papers.arxiv_2606_16492.companion_eq_inv_negNodeVandermonde_mul_diagonal`,
  `Papers.arxiv_2606_16492.linearIndependent_companionEigenvector`,
  `Papers.arxiv_2606_16492.eq_sum_smul_companionEigenvector`,
  `Papers.arxiv_2606_16492.span_companionEigenvector_eq_top`,
  `Papers.arxiv_2606_16492.basisCompanionEigenvector`,
  `Papers.arxiv_2606_16492.vandermondeEigen_finTwo_witness`.

## Source correspondence

Corresponds to `Companion-Lyapunov.tex` (`arXiv:2606.16492v1`),
Section 3 (*Preliminaries*):
- Definition 3.1: `elemSymm`, `elemSymm_zero`, `elemSymm_of_neg`, `elemSymm_of_gt`,
  `elemSymm_eq_sum_powersetCard`, `elemSymmOmit`, `elemSymmOmit_zero`, `elemSymmOmit_of_neg`,
  `elemSymmOmit_of_ge`, `elemSymm_eq_elemSymmOmit_add_mul`.
- Equation (3.1): `negNodeVandermonde`, `nodeDiffProd`,
  `vandermondeInvFormula`, `negNodeVandermonde_mul_vandermondeInvFormula`,
  `vandermondeInvFormula_mul_negNodeVandermonde`, `inv_negNodeVandermonde`.
- Lemma 3.1: `companionEigenvector`,
  `companion_mulVec_companionEigenvector` (generalized to arbitrary real node tuples without
  requiring distinctness), `negNodeVandermonde_mul_companion_mul_inv`,
  `linearIndependent_companionEigenvector`, `eq_sum_smul_companionEigenvector`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open PaperLib Polynomial
open scoped Matrix BigOperators

namespace Papers.arxiv_2606_16492

/-! ### 1. Elementary Symmetric Polynomials -/

section ElemSymm

/-- The elementary symmetric polynomial `σ_m(x_1, ..., x_r)` of integer degree `m : ℤ` in `r`
real variables `x : Fin r → ℝ`, equal to `∑ t ∈ univ.powersetCard m, ∏ i ∈ t, x i` for
`0 ≤ m ≤ r`, `1` for `m = 0`, and `0` for `m < 0` or `m > r`. -/
def elemSymm {r : ℕ} (x : Fin r → ℝ) (m : ℤ) : ℝ :=
  Matrix.esymmTuple x m

/-- Definitional expansion of `elemSymm`. -/
theorem elemSymm_def {r : ℕ} (x : Fin r → ℝ) (m : ℤ) :
    elemSymm x m = Matrix.esymmTuple x m := rfl

/-- At degree `m = 0`, `elemSymm x 0` equals `1`. -/
@[simp, grind =]
theorem elemSymm_zero {r : ℕ} (x : Fin r → ℝ) :
    elemSymm x 0 = 1 :=
  Matrix.esymmTuple_zero x

/-- At any negative integer degree `m < 0`, `elemSymm x m` vanishes. -/
@[simp, grind =]
theorem elemSymm_of_neg {r : ℕ} (x : Fin r → ℝ) {m : ℤ} (hm : m < 0) :
    elemSymm x m = 0 :=
  Matrix.esymmTuple_of_neg x hm

/-- When `(r : ℤ) < m`, `elemSymm x m` vanishes. -/
theorem elemSymm_of_gt {r : ℕ} (x : Fin r → ℝ) {m : ℤ} (hm : (r : ℤ) < m) :
    elemSymm x m = 0 := by
  rw [elemSymm_def, Matrix.esymmTuple_def]
  exact Matrix.intEsymm_of_card_lt (by simpa using hm)

/-- At a natural-number degree `k : ℕ`, `elemSymm x k` equals the sum of products over all
`k`-element subsets of `Finset.univ`. -/
theorem elemSymm_eq_sum_powersetCard {r : ℕ} (x : Fin r → ℝ) (k : ℕ) :
    elemSymm x k = ∑ t ∈ (Finset.univ : Finset (Fin r)).powersetCard k, ∏ i ∈ t, x i := by
  rw [elemSymm_def, Matrix.esymmTuple_def, Matrix.intEsymm_natCast, Finset.esymm_map_val]

/-- When every entry of `x : Fin r → ℝ` is strictly positive and `0 ≤ m ≤ r`, `elemSymm x m > 0`.
-/
theorem elemSymm_pos_of_pos {r : ℕ} {x : Fin r → ℝ} (hpos : ∀ i, 0 < x i) {m : ℤ}
    (hm0 : 0 ≤ m) (hmr : m ≤ r) :
    0 < elemSymm x m :=
  Matrix.esymmTuple_pos_of_pos hpos hm0 hmr

/-- The elementary symmetric polynomial `σ_m^{(j)}(λ_1, ..., λ_n)` of degree `m : ℤ` in the
`n - 1` variables `{λ_1, ..., λ_n} \ {λ_j}` obtained by omitting the `j`-th entry of `lam`. -/
def elemSymmOmit {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) (m : ℤ) : ℝ :=
  Matrix.esymmOmit lam j m

/-- Definitional expansion of `elemSymmOmit`. -/
theorem elemSymmOmit_def {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) (m : ℤ) :
    elemSymmOmit lam j m = Matrix.esymmOmit lam j m := rfl

/-- At degree `m = 0`, `elemSymmOmit lam j 0` equals `1`. -/
@[simp, grind =]
theorem elemSymmOmit_zero {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    elemSymmOmit lam j 0 = 1 :=
  Matrix.esymmOmit_zero lam j

/-- At any negative integer degree `m < 0`, `elemSymmOmit lam j m` vanishes. -/
@[simp, grind =]
theorem elemSymmOmit_of_neg {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) {m : ℤ} (hm : m < 0) :
    elemSymmOmit lam j m = 0 :=
  Matrix.esymmOmit_eq_zero_of_lt lam j hm

/-- When `(n : ℤ) ≤ m`, `elemSymmOmit lam j m` vanishes because only `n - 1` variables remain. -/
theorem elemSymmOmit_of_ge {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) {m : ℤ} (hm : (n : ℤ) ≤ m) :
    elemSymmOmit lam j m = 0 :=
  Matrix.esymmOmit_eq_zero_of_ge lam j hm

/-- At a natural-number degree `k : ℕ`, `elemSymmOmit lam j k` equals the sum of products over all
`k`-element subsets of `Finset.univ.erase j`. -/
theorem elemSymmOmit_eq_sum_powersetCard {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) (k : ℕ) :
    elemSymmOmit lam j k = ∑ t ∈ (Finset.univ.erase j).powersetCard k, ∏ i ∈ t, lam i := by
  rw [elemSymmOmit_def, Matrix.esymmOmit_def, Matrix.intEsymm_natCast, Finset.esymm_map_val]

/-- When every entry of `lam : Fin n → ℝ` is strictly positive and `0 ≤ m < n`,
`elemSymmOmit lam j m > 0`. -/
theorem elemSymmOmit_pos_of_pos {n : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i) (j : Fin n)
    {m : ℤ} (hm0 : 0 ≤ m) (hmn : m < n) :
    0 < elemSymmOmit lam j m :=
  Matrix.esymmOmit_pos_of_pos hpos j hm0 hmn

/-- Splitting `elemSymm lam m` by isolating `lam j`:
`elemSymm lam m = elemSymmOmit lam j m + lam j * elemSymmOmit lam j (m - 1)`. -/
theorem elemSymm_eq_elemSymmOmit_add_mul {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) (m : ℤ) :
    elemSymm lam m = elemSymmOmit lam j m + lam j * elemSymmOmit lam j (m - 1) :=
  Matrix.esymmTuple_eq_esymmOmit_add_mul lam j m

end ElemSymm

/-! ### 2. Vandermonde Matrix, Inverse Formula, and Companion Eigenvectors -/

section VandermondeAndEigenvectors

/-- The `n × n` Vandermonde matrix associated with the negated nodes `i ↦ -lam i`, having
`(i, j)`-entry `(-lam i) ^ j.1`. -/
def negNodeVandermonde {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vandermonde (fun i ↦ -lam i)

/-- Definitional expansion of `negNodeVandermonde`. -/
theorem negNodeVandermonde_def {n : ℕ} (lam : Fin n → ℝ) :
    negNodeVandermonde lam = Matrix.vandermonde (fun i ↦ -lam i) := rfl

/-- Entrywise evaluation of `negNodeVandermonde`. -/
@[simp, grind =]
theorem negNodeVandermonde_apply {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    negNodeVandermonde lam i j = (-lam i) ^ j.1 := rfl

/-- Factorization of `negNodeVandermonde lam` into the positive-node Vandermonde matrix and the
alternating-sign diagonal matrix `Matrix.altSignMatrix n ℝ`. -/
theorem negNodeVandermonde_eq_vandermonde_mul_altSign {n : ℕ} (lam : Fin n → ℝ) :
    negNodeVandermonde lam = Matrix.vandermonde lam * Matrix.altSignMatrix n ℝ := by
  ext i j
  rw [negNodeVandermonde_apply, Matrix.mul_apply, Fintype.sum_eq_single j]
  · rw [Matrix.vandermonde_apply, Matrix.altSignMatrix_apply, ite_eq_left rfl, ← mul_pow,
      mul_neg_one]
  · intro k hk
    rw [Matrix.altSignMatrix_apply, ite_eq_right hk, mul_zero]

/-- The product `∏ k ∈ Finset.univ.erase j, (lam k - lam j)` appearing in the denominator of
the `j`-th column of the inverse Vandermonde matrix at negated nodes `-lam`. -/
def nodeDiffProd {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.erase j, (lam k - lam j)

/-- Definitional expansion of `nodeDiffProd`. -/
theorem nodeDiffProd_def {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    nodeDiffProd lam j = ∏ k ∈ Finset.univ.erase j, (lam k - lam j) := rfl

/-- When `lam : Fin n → ℝ` is injective, `nodeDiffProd lam j` is nonzero for every `j : Fin n`. -/
theorem nodeDiffProd_ne_zero {n : ℕ} {lam : Fin n → ℝ} (hinj : Function.Injective lam)
    (j : Fin n) :
    nodeDiffProd lam j ≠ 0 := by
  rw [nodeDiffProd_def, Finset.prod_ne_zero_iff]
  intro k hk
  exact sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hk) (hinj h)

/-- When `lam : Fin n → ℝ` is strictly increasing, multiplying `nodeDiffProd lam j` by
`(-1 : ℝ) ^ j.1` yields the product `∏ k ∈ Finset.univ.erase j, |lam k - lam j|`. -/
theorem sign_nodeDiffProd {n : ℕ} {lam : Fin n → ℝ} (hmono : StrictMono lam) (j : Fin n) :
    (-1 : ℝ) ^ j.1 * nodeDiffProd lam j = ∏ k ∈ Finset.univ.erase j, |lam k - lam j| := by
  have hunion : Finset.Iio j ∪ Finset.Ioi j = Finset.univ.erase j := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ne_iff_lt_or_gt.symm
  have hdisj : Disjoint (Finset.Iio j) (Finset.Ioi j) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦
      lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  rw [nodeDiffProd_def, ← hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]
  have hlt :
      ∏ k ∈ Finset.Iio j, |lam k - lam j| =
        (-1 : ℝ) ^ j.1 * ∏ k ∈ Finset.Iio j, (lam k - lam j) := by
    have hcongr :
        ∏ k ∈ Finset.Iio j, |lam k - lam j| =
          ∏ k ∈ Finset.Iio j, ((-1 : ℝ) * (lam k - lam j)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [abs_of_neg (sub_neg.mpr (hmono (Finset.mem_Iio.mp hk)))]
      ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
  have hgt :
      ∏ k ∈ Finset.Ioi j, |lam k - lam j| = ∏ k ∈ Finset.Ioi j, (lam k - lam j) :=
    Finset.prod_congr rfl fun k hk ↦
      abs_of_pos (sub_pos.mpr (hmono (Finset.mem_Ioi.mp hk)))
  rw [hlt, hgt, mul_assoc]

/-- When `lam : Fin n → ℝ` is strictly increasing, `(-1 : ℝ) ^ j.1 * nodeDiffProd lam j` is
strictly positive for every `j : Fin n`. -/
theorem sign_nodeDiffProd_pos {n : ℕ} {lam : Fin n → ℝ} (hmono : StrictMono lam) (j : Fin n) :
    0 < (-1 : ℝ) ^ j.1 * nodeDiffProd lam j := by
  rw [sign_nodeDiffProd hmono j]
  refine Finset.prod_pos fun k hk ↦ abs_pos.mpr ?_
  exact sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hk) (hmono.injective h)

/-- Explicit Eisinberg–Fedele formula for the inverse of `negNodeVandermonde lam`, with
`(i, j)`-entry `elemSymmOmit lam j (n - 1 - i.1) / nodeDiffProd lam j`. -/
def vandermondeInvFormula {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ elemSymmOmit lam j (n - 1 - i.1) / nodeDiffProd lam j

/-- Definitional expansion of `vandermondeInvFormula`. -/
theorem vandermondeInvFormula_def {n : ℕ} (lam : Fin n → ℝ) :
    vandermondeInvFormula lam =
      Matrix.of fun i j ↦ elemSymmOmit lam j (n - 1 - i.1) / nodeDiffProd lam j := rfl

/-- Entrywise evaluation of `vandermondeInvFormula`. -/
@[simp, grind =]
theorem vandermondeInvFormula_apply {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    vandermondeInvFormula lam i j = elemSymmOmit lam j (n - 1 - i.1) / nodeDiffProd lam j := rfl

/-- The `j`-th unnormalized eigenvector of `Matrix.companion n a`, with `i`-th entry
`elemSymmOmit lam j (n - 1 - i.1)`. -/
def companionEigenvector {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) : Fin n → ℝ :=
  fun i ↦ elemSymmOmit lam j (n - 1 - i.1)

/-- Definitional expansion of `companionEigenvector`. -/
theorem companionEigenvector_def {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    companionEigenvector lam j = fun i ↦ elemSymmOmit lam j (n - 1 - i.1) := rfl

/-- Entrywise evaluation of `companionEigenvector`. -/
@[simp, grind =]
theorem companionEigenvector_apply {n : ℕ} (lam : Fin n → ℝ) (j i : Fin n) :
    companionEigenvector lam j i = elemSymmOmit lam j (n - 1 - i.1) := rfl

/-- When every entry of `lam : Fin n → ℝ` is strictly positive, every coordinate of
`companionEigenvector lam j` is strictly positive. -/
theorem companionEigenvector_pos_of_pos {n : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i)
    (j i : Fin n) :
    0 < companionEigenvector lam j i := by
  have hidx : (n : ℤ) - 1 - (i.1 : ℤ) = ((n - 1 - i.1 : ℕ) : ℤ) := by omega
  rw [companionEigenvector_apply, hidx]
  exact elemSymmOmit_pos_of_pos hpos j (Nat.cast_nonneg _) (by omega)

/-- Monomial-basis expansion of `∏ k : Fin n, (X + C (lam k))` in terms of `elemSymm`. -/
theorem prod_X_add_C_eq_sum_elemSymm {n : ℕ} (lam : Fin n → ℝ) :
    (∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))) =
      ∑ r ∈ Finset.range (n + 1), Polynomial.C (elemSymm lam (n - r)) * Polynomial.X ^ r := by
  have hprod :
      (∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))) =
        ((Finset.univ.val.map lam).map fun t ↦ Polynomial.X + Polynomial.C t).prod := by
    rw [Multiset.map_map]
    rfl
  have hcard : (Finset.univ.val.map lam).card = n := by simp
  rw [hprod, Multiset.prod_X_add_C_eq_sum_esymm, hcard,
    ← Finset.sum_range_reflect (fun k ↦
      Polynomial.C ((Finset.univ.val.map lam).esymm k) * Polynomial.X ^ (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hsub1 : n + 1 - 1 - r = n - r := by omega
  have hsub2 : n - (n - r) = r := by omega
  have hcast : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub (by omega)
  rw [hsub1, hsub2, ← hcast, elemSymm_def, Matrix.esymmTuple_def, Matrix.intEsymm_natCast]

/-- For `r ≤ n`, the `r`-th coefficient of `∏ k : Fin n, (X + C (lam k))` equals
`elemSymm lam (n - r)`. -/
theorem coeff_prod_X_add_C {n : ℕ} (lam : Fin n → ℝ) {r : ℕ} (hr : r ≤ n) :
    (∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))).coeff r = elemSymm lam (n - r) := by
  have hprod :
      (∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))) =
        (Finset.univ.val.map fun k : Fin n ↦ Polynomial.X + Polynomial.C (lam k)).prod := rfl
  have hcast : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub hr
  rw [hprod, Multiset.prod_X_add_C_coeff' Finset.univ.val lam (by simpa using hr), ← hcast,
    elemSymm_def, Matrix.esymmTuple_def, Matrix.intEsymm_natCast]
  simp

/-- Monomial-basis expansion of `∏ k ∈ Finset.univ.erase j, (X + C (lam k))` in terms of
`elemSymmOmit`. -/
theorem prod_erase_X_add_C_eq_sum_elemSymmOmit {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam k))) =
      ∑ r ∈ Finset.range n, Polynomial.C (elemSymmOmit lam j (n - 1 - r)) * Polynomial.X ^ r := by
  have hprod :
      (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam k))) =
        (((Finset.univ.erase j).val.map lam).map fun t ↦ Polynomial.X + Polynomial.C t).prod := by
    rw [Multiset.map_map]
    rfl
  have hcard : ((Finset.univ.erase j).val.map lam).card = n - 1 := by
    rw [Multiset.card_map, ← Finset.card_def, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel j.pos
  rw [hprod, Multiset.prod_X_add_C_eq_sum_esymm, hcard, hn,
    ← Finset.sum_range_reflect (fun k ↦
      Polynomial.C (((Finset.univ.erase j).val.map lam).esymm k) *
        Polynomial.X ^ (n - 1 - k)) n]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hsub : n - 1 - (n - 1 - r) = r := by omega
  have hcast : ((n - 1 - r : ℕ) : ℤ) = (n : ℤ) - 1 - (r : ℤ) := by omega
  rw [hsub, ← hcast, elemSymmOmit_def, Matrix.esymmOmit_def, Matrix.intEsymm_natCast]

/-- Monomial-basis expansion of `∏ k ∈ Finset.univ.erase j, (X + C (lam k))` in terms of
`companionEigenvector lam j`. -/
theorem prod_erase_X_add_C_eq_sum_companionEigenvector {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam k))) =
      ∑ i : Fin n, Polynomial.C (companionEigenvector lam j i) * Polynomial.X ^ i.1 := by
  rw [prod_erase_X_add_C_eq_sum_elemSymmOmit, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Applying `negNodeVandermonde lam` to `companionEigenvector lam j` yields
`nodeDiffProd lam j • Pi.single j 1`. -/
theorem negNodeVandermonde_mulVec_companionEigenvector {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    negNodeVandermonde lam *ᵥ companionEigenvector lam j = nodeDiffProd lam j • Pi.single j 1 := by
  ext i
  have heval := congrArg (Polynomial.evalRingHom (-lam i))
    (prod_erase_X_add_C_eq_sum_companionEigenvector lam j)
  rw [map_prod, map_sum] at heval
  have hlhs :
      (∏ k ∈ Finset.univ.erase j,
          Polynomial.evalRingHom (-lam i) (Polynomial.X + Polynomial.C (lam k))) =
        ∏ k ∈ Finset.univ.erase j, (lam k - lam i) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_add, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_neg_add]
  have hrhs :
      (∑ k : Fin n,
          Polynomial.evalRingHom (-lam i)
            (Polynomial.C (companionEigenvector lam j k) * Polynomial.X ^ k.1)) =
        (negNodeVandermonde lam *ᵥ companionEigenvector lam j) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      negNodeVandermonde_apply, mul_comm]
  rw [hlhs, hrhs] at heval
  rw [← heval]
  by_cases hij : i = j
  · subst hij
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, nodeDiffProd_def]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hij, smul_eq_mul, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (sub_self _)

/-- Right-inverse identity for the Eisinberg–Fedele Vandermonde inverse formula: when
`lam : Fin n → ℝ` is injective, `negNodeVandermonde lam * vandermondeInvFormula lam = 1`. -/
theorem negNodeVandermonde_mul_vandermondeInvFormula {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) :
    negNodeVandermonde lam * vandermondeInvFormula lam = 1 := by
  ext i j
  have hcol :
      (negNodeVandermonde lam * vandermondeInvFormula lam) i j =
        (negNodeVandermonde lam *ᵥ companionEigenvector lam j) i / nodeDiffProd lam j := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [vandermondeInvFormula_apply, companionEigenvector_apply, mul_div_assoc]
  rw [hcol, negNodeVandermonde_mulVec_companionEigenvector, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ (nodeDiffProd_ne_zero hinj j), Pi.single_apply, Matrix.one_apply]

/-- Left-inverse identity for the Eisinberg–Fedele Vandermonde inverse formula: when
`lam : Fin n → ℝ` is injective, `vandermondeInvFormula lam * negNodeVandermonde lam = 1`. -/
theorem vandermondeInvFormula_mul_negNodeVandermonde {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) :
    vandermondeInvFormula lam * negNodeVandermonde lam = 1 := by
  have hdet : (negNodeVandermonde lam).det * (vandermondeInvFormula lam).det = 1 := by
    rw [← Matrix.det_mul, negNodeVandermonde_mul_vandermondeInvFormula hinj, Matrix.det_one]
  have hunit : IsUnit (negNodeVandermonde lam).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  calc
    vandermondeInvFormula lam * negNodeVandermonde lam
        = 1 * (vandermondeInvFormula lam * negNodeVandermonde lam) := (Matrix.one_mul _).symm
    _ = ((negNodeVandermonde lam)⁻¹ * negNodeVandermonde lam) *
          (vandermondeInvFormula lam * negNodeVandermonde lam) := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (negNodeVandermonde lam)⁻¹ *
          (negNodeVandermonde lam * vandermondeInvFormula lam) * negNodeVandermonde lam := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [negNodeVandermonde_mul_vandermondeInvFormula hinj, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hunit]

/-- When `lam : Fin n → ℝ` is injective, `negNodeVandermonde lam` is a unit in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_negNodeVandermonde {n : ℕ} {lam : Fin n → ℝ} (hinj : Function.Injective lam) :
    IsUnit (negNodeVandermonde lam) :=
  ⟨⟨negNodeVandermonde lam, vandermondeInvFormula lam,
    negNodeVandermonde_mul_vandermondeInvFormula hinj,
    vandermondeInvFormula_mul_negNodeVandermonde hinj⟩, rfl⟩

/-- Explicit Eisinberg–Fedele inverse formula: when `lam : Fin n → ℝ` is injective,
`(negNodeVandermonde lam)⁻¹ = vandermondeInvFormula lam`. -/
theorem inv_negNodeVandermonde {n : ℕ} {lam : Fin n → ℝ} (hinj : Function.Injective lam) :
    (negNodeVandermonde lam)⁻¹ = vandermondeInvFormula lam :=
  Matrix.inv_eq_right_inv (negNodeVandermonde_mul_vandermondeInvFormula hinj)

/-! ### 3. Eigenvectors and Diagonalization of `Matrix.companion n a` -/

/-- When `a = ∏ k : Fin n, (X + C (lam k))`, the vector `companionEigenvector lam j` is an
eigenvector of `Matrix.companion n a` with eigenvalue `-lam j`. -/
theorem companion_mulVec_companionEigenvector {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) {a : ℝ[X]}
    (ha : a = ∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))) :
    Matrix.companion n a *ᵥ companionEigenvector lam j = (-lam j) • companionEigenvector lam j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ d =>
    have hcoeff : ∀ r : Fin (d + 1), a.coeff r.1 = elemSymm lam ((d + 1 : ℕ) - (r.1 : ℤ)) :=
      fun r ↦ by rw [ha, coeff_prod_X_add_C lam (Nat.le_of_lt r.2)]
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.companion_last_apply,
      companionEigenvector_apply, Fin.val_last]
    have hlast_idx : ((d + 1 : ℕ) : ℤ) - 1 - (d : ℤ) = 0 := by omega
    rw [hlast_idx, elemSymmOmit_zero, mul_one]
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · have hsum : ∑ k : Fin d,
          Matrix.companion (d + 1) a 0 k.castSucc * companionEigenvector lam j k.castSucc = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.companion_castSucc_apply, ite_eq_right (Fin.succ_ne_zero k).symm, zero_mul]
      rw [hsum, zero_add, hcoeff 0, Fin.val_zero, Nat.cast_zero, sub_zero]
      have hpas := elemSymm_eq_elemSymmOmit_add_mul lam j ((d + 1 : ℕ) : ℤ)
      have hzero : elemSymmOmit lam j ((d + 1 : ℕ) : ℤ) = 0 :=
        elemSymmOmit_of_ge lam j (le_refl ((d + 1 : ℕ) : ℤ))
      have hsub : ((d + 1 : ℕ) : ℤ) - 1 = ((d + 1 : ℕ) : ℤ) - 1 - (0 : ℤ) := by omega
      rw [hzero, zero_add, hsub] at hpas
      rw [hpas, Pi.smul_apply, companionEigenvector_apply, Fin.val_zero, Nat.cast_zero, smul_eq_mul]
      ring
    · have hsum : ∑ k : Fin d,
          Matrix.companion (d + 1) a m.succ k.castSucc *
            companionEigenvector lam j k.castSucc =
          elemSymmOmit lam j (((d + 1 : ℕ) : ℤ) - 1 - (m.1 : ℤ)) := by
        rw [Finset.sum_eq_single m]
        · rw [Matrix.companion_castSucc_apply, ite_eq_left rfl, one_mul,
            companionEigenvector_apply, Fin.val_castSucc]
        · intro k _ hkm
          rw [Matrix.companion_castSucc_apply, ite_eq_right (Fin.succ_inj.ne.mpr hkm.symm),
            zero_mul]
        · intro hm
          exact absurd (Finset.mem_univ m) hm
      have hidx1 : ((d + 1 : ℕ) : ℤ) - (m.succ.1 : ℤ) = ((d + 1 : ℕ) : ℤ) - 1 - (m.1 : ℤ) := by
        rw [Fin.val_succ]
        omega
      have hidx2 :
          (((d + 1 : ℕ) : ℤ) - 1 - (m.1 : ℤ)) - 1 = ((d + 1 : ℕ) : ℤ) - 1 - (m.succ.1 : ℤ) := by
        rw [Fin.val_succ]
        omega
      rw [hsum, hcoeff m.succ, hidx1, elemSymm_eq_elemSymmOmit_add_mul lam j _, hidx2,
        Pi.smul_apply, companionEigenvector_apply, smul_eq_mul]
      ring

/-- Intertwining identity `negNodeVandermonde lam * Matrix.companion n a =
Matrix.diagonal (fun i ↦ -lam i) * negNodeVandermonde lam` when
`a = ∏ k : Fin n, (X + C (lam k))`. -/
theorem negNodeVandermonde_mul_companion {n : ℕ} (lam : Fin n → ℝ) {a : ℝ[X]}
    (ha : a = ∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))) :
    negNodeVandermonde lam * Matrix.companion n a =
      Matrix.diagonal (fun i ↦ -lam i) * negNodeVandermonde lam := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ d =>
    ext i j
    refine Fin.lastCases ?_ (fun m ↦ ?_) j
    · rw [Matrix.mul_apply, Matrix.diagonal_mul, negNodeVandermonde_apply, Fin.val_last]
      have hsum :
          ∑ k : Fin (d + 1),
              negNodeVandermonde lam i k * Matrix.companion (d + 1) a k (Fin.last d) =
            -(∑ k : Fin (d + 1), a.coeff k.1 * (-lam i) ^ k.1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [negNodeVandermonde_apply, Matrix.companion_last_apply]
        ring
      rw [hsum]
      have hmonic : a.Monic := by
        rw [ha]
        exact Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C (lam k)
      have hdeg : a.natDegree = d + 1 := by
        rw [ha, Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C (lam k)]
        simp
      have heval_zero : a.eval (-lam i) = 0 := by
        rw [ha, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp
      have heval_sum :
          a.eval (-lam i) =
            (∑ k : Fin (d + 1), a.coeff k.1 * (-lam i) ^ k.1) + (-lam i) ^ (d + 1) := by
        rw [Polynomial.eval_eq_sum_range' (n := d + 2) (by omega), Finset.sum_range_succ,
          ← Fin.sum_univ_eq_sum_range (fun k ↦ a.coeff k * (-lam i) ^ k), ← hdeg,
          Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul]
      rw [heval_zero] at heval_sum
      calc
        -(∑ k : Fin (d + 1), a.coeff k.1 * (-lam i) ^ k.1) = (-lam i) ^ (d + 1) := by
          linarith
        _ = (-lam i) * (-lam i) ^ d := by ring
    · rw [Matrix.mul_apply, Matrix.diagonal_mul, negNodeVandermonde_apply, Fin.val_castSucc,
        Fintype.sum_eq_single m.succ]
      · rw [negNodeVandermonde_apply, Matrix.companion_castSucc_apply, ite_eq_left rfl, mul_one,
          Fin.val_succ, pow_succ']
      · intro k hk
        rw [Matrix.companion_castSucc_apply, ite_eq_right hk, mul_zero]

/-- Similarity diagonalization of `Matrix.companion n a` by `negNodeVandermonde lam`: when
`lam : Fin n → ℝ` is injective and `a = ∏ k : Fin n, (X + C (lam k))`,
`negNodeVandermonde lam * Matrix.companion n a * (negNodeVandermonde lam)⁻¹ =
  Matrix.diagonal (fun i ↦ -lam i)`. -/
theorem negNodeVandermonde_mul_companion_mul_inv {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) {a : ℝ[X]}
    (ha : a = ∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))) :
    negNodeVandermonde lam * Matrix.companion n a * (negNodeVandermonde lam)⁻¹ =
      Matrix.diagonal (fun i ↦ -lam i) := by
  rw [negNodeVandermonde_mul_companion lam ha, Matrix.mul_assoc, inv_negNodeVandermonde hinj,
    negNodeVandermonde_mul_vandermondeInvFormula hinj, Matrix.mul_one]

/-- Eigendecomposition `Matrix.companion n a =
(negNodeVandermonde lam)⁻¹ * Matrix.diagonal (fun i ↦ -lam i) * negNodeVandermonde lam`
when `lam : Fin n → ℝ` is injective and `a = ∏ k : Fin n, (X + C (lam k))`. -/
theorem companion_eq_inv_negNodeVandermonde_mul_diagonal {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) {a : ℝ[X]}
    (ha : a = ∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))) :
    Matrix.companion n a =
      (negNodeVandermonde lam)⁻¹ * Matrix.diagonal (fun i ↦ -lam i) * negNodeVandermonde lam := by
  rw [Matrix.mul_assoc, ← negNodeVandermonde_mul_companion lam ha, ← Matrix.mul_assoc,
    inv_negNodeVandermonde hinj, vandermondeInvFormula_mul_negNodeVandermonde hinj, Matrix.one_mul]

/-- Explicit eigenbasis expansion: when `lam : Fin n → ℝ` is injective, every vector
`q : Fin n → ℝ` equals `∑ j : Fin n, α j • companionEigenvector lam j`, where
`α j = (negNodeVandermonde lam *ᵥ q) j / nodeDiffProd lam j`. -/
theorem eq_sum_smul_companionEigenvector {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) (q : Fin n → ℝ) :
    let α : Fin n → ℝ := fun j ↦ (negNodeVandermonde lam *ᵥ q) j / nodeDiffProd lam j
    q = ∑ j : Fin n, α j • companionEigenvector lam j := by
  intro α
  ext i
  have hsum :
      (∑ j : Fin n, α j • companionEigenvector lam j) i =
        (vandermondeInvFormula lam *ᵥ (negNodeVandermonde lam *ᵥ q)) i := by
    rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, vandermondeInvFormula_apply, companionEigenvector_apply]
    dsimp only [α]
    ring
  rw [hsum, Matrix.mulVec_mulVec, vandermondeInvFormula_mul_negNodeVandermonde hinj,
    Matrix.one_mulVec]

/-- When `lam : Fin n → ℝ` is injective, the eigenvectors `companionEigenvector lam j` are
linearly independent over `ℝ`. -/
theorem linearIndependent_companionEigenvector {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) :
    LinearIndependent ℝ (companionEigenvector lam) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hmul :
      negNodeVandermonde lam *ᵥ (∑ k : Fin n, g k • companionEigenvector lam k) = 0 := by
    rw [hg, Matrix.mulVec_zero]
  have hsingle :
      (negNodeVandermonde lam *ᵥ (∑ k : Fin n, g k • companionEigenvector lam k)) j =
        g j * nodeDiffProd lam j := by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    simp_rw [Matrix.mulVec_smul, negNodeVandermonde_mulVec_companionEigenvector, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hzero : g j * nodeDiffProd lam j = 0 := by
    rw [← hsingle, hmul, Pi.zero_apply]
  exact (mul_eq_zero.mp hzero).resolve_right (nodeDiffProd_ne_zero hinj j)

/-- When `lam : Fin n → ℝ` is injective, the eigenvectors `companionEigenvector lam j` span
`Fin n → ℝ`. -/
theorem span_companionEigenvector_eq_top {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) :
    Submodule.span ℝ (Set.range (companionEigenvector lam)) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  rw [eq_sum_smul_companionEigenvector hinj q]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The eigenbasis of `Fin n → ℝ` formed by `companionEigenvector lam` when `lam : Fin n → ℝ`
is injective. -/
def basisCompanionEigenvector {n : ℕ} {lam : Fin n → ℝ} (hinj : Function.Injective lam) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  Module.Basis.mk (linearIndependent_companionEigenvector hinj)
    (ge_of_eq (span_companionEigenvector_eq_top hinj))

end VandermondeAndEigenvectors

/-! ### 4. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness for `vandermondeInvFormula` and
`companion_mulVec_companionEigenvector`: for `lam = ![1, 2]` and
`a = (X + C 1) * (X + C 2)`, `negNodeVandermonde lam` has explicit inverse
`[[2, -1], [1, -1]]` and `companionEigenvector lam` gives eigenvectors `![2, 1]` and `![1, 1]`
of `Matrix.companion 2 a` with eigenvalues `-1` and `-2`. -/
theorem vandermondeEigen_finTwo_witness :
    let lam : Fin 2 → ℝ := ![1, 2]
    let a : ℝ[X] := ∏ k : Fin 2, (Polynomial.X + Polynomial.C (lam k))
    let V_inv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => -1
    Nontrivial (Fin 2) ∧ Function.Injective lam ∧
      (negNodeVandermonde lam)⁻¹ = V_inv ∧
      Matrix.companion 2 a *ᵥ companionEigenvector lam 0 =
        (-1 : ℝ) • companionEigenvector lam 0 ∧
      Matrix.companion 2 a *ᵥ companionEigenvector lam 1 =
        (-2 : ℝ) • companionEigenvector lam 1 := by
  intro lam a V_inv
  have hinj : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hinv_eq : vandermondeInvFormula lam = V_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vandermondeInvFormula_apply, nodeDiffProd_def, elemSymmOmit_def,
        Matrix.esymmOmit_def, Matrix.intEsymm_def, he0, he1, lam, V_inv,
        Multiset.esymm, Multiset.powersetCard_one] <;>
      norm_num
  have heig0 := companion_mulVec_companionEigenvector lam 0 (rfl : a = _)
  have heig1 := companion_mulVec_companionEigenvector lam 1 (rfl : a = _)
  simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one] at heig0 heig1
  exact ⟨inferInstance, hinj, (inv_negNodeVandermonde hinj).trans hinv_eq, heig0, heig1⟩

end Witnesses

end Papers.arxiv_2606_16492
