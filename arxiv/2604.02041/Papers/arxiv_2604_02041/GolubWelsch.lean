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

public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2604_02041.ParabolicCylinder
public import Papers.arxiv_2604_02041.Transform

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Golub--Welsch Algorithm for the Hermite Transform

This module formalizes Section 2.3 and Appendix A of Marcus Webb and Georg Maierhofer,
*Stable Hermite transforms via the Golub-Welsch algorithm* (`arXiv:2604.02041`), in Lean with
standard Lean axioms.

## Main declarations

* `hermiteJacobiMatrix`, `hermiteJacobiMatrix_isSymm`, `hermiteJacobiMatrix_isHermitian`:
  the symmetric tridiagonal Jacobi matrix `J ∈ ℝ^{N × N}` associated with the normalized Hermite
  functions (`\eqref{eqn:ghJacobimatrix}`, corrected from 1-based MATLAB `main.tex` line 528).
* `hermiteJacobiMatrix_mul_orthFactor`, `hermiteJacobiMatrix_eigendecomposition`:
  Lemma 2.2, proving `J Q = Q Λ` and `J = Q Λ Qᵀ` with
  `Λ = diag(x_0, ..., x_{N-1})`.
* `sign_hermiteFunction_pred_hermiteZero`, `hermiteOrthFactor_lastRow_mul_sign`,
  `golubWelschNormalizeSigns`, `golubWelschNormalizeSigns_hermiteOrthFactor`,
  `golubWelschNormalizeSigns_eq_hermiteOrthFactor_of_eigendecomp`,
  `golubWelschDiagFromNonneg`, `golubWelschDiagFromNonneg_eq_hermiteDiagVec`,
  `golubWelschAlgorithm_correct`:
  final-row alternating sign law `sign(ψ_{N-1}(x_j)) = (-1)^{N - 1 - j}`, uniqueness of the
  sign-normalized orthogonal eigenvector matrix `Q`, diagonal symmetry recovery, and end-to-end
  correctness of Algorithm 2.
* `clenshawHermiteLast`, `clenshawHermiteLast_eq_hermiteFunction`, `golubWelschHermiteEval`:
  Clenshaw's backward recurrence for `ψ_N(x)` and the hybrid evaluator switching at `N = 200`
  between Clenshaw's algorithm and `airyHermiteApprox`.
* `abs_hermiteZero_lt_sqrt`:
  Gershgorin / row-sum bound `|x_k| < √(2N - 1)` placing every Gauss--Hermite node strictly
  inside the Olver–Airy oscillatory interval `(-√(2(N-1)+1), √(2(N-1)+1))`.
* `naiveHermiteJacobiMatrix`, `naiveHermiteJacobiMatrix_two_ne`,
  `naiveSignOrthFactor`, `naiveSignOrthFactor_two_ne`:
  counterexamples at `N = 2` documenting the two 1-based to 0-based indexing slips in
  `\eqref{eqn:ghJacobimatrix}` and Algorithm 2 (`main.tex` lines 299–305 and 374).

## Source correspondence

* `main.tex`, Section 2.3 (lines 295–400) and Appendix A
  (lines 521–576).

## Formalization Notes

1. `\eqref{eqn:ghJacobimatrix}` (`main.tex` lines 299–305): 0-based entries `J_{i,i+1} = √(i / 2)`
   set `J_{0,1} = J_{1,0} = 0` (`J = 0` for `N = 2`); repaired to `√((i + 1) / 2)` matching
   MATLAB (`main.tex` line 528). Proved false at `N = 2` in `naiveHermiteJacobiMatrix_two_ne`.
2. Algorithm 2 (`main.tex` line 374): 0-based sign factor `(-1)^{N + j}` negates all columns of
   `Q` (`diag(d) Qᵀ = -T`); repaired to `(-1)^{N - 1 - j}` using final row `N - 1`, matching
   MATLAB (`main.tex` line 530). Proved false at `N = 2` in `naiveSignOrthFactor_two_ne`.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Matrix

namespace Papers.arxiv_2604_02041

/-! ### Section 2.3: Hermite Jacobi Matrix and Lemma 2.2 -/

/-- The symmetric tridiagonal Jacobi matrix `J ∈ ℝ^{N × N}` associated with the three-term
recurrence of the normalized Hermite functions (`\eqref{eqn:ghJacobimatrix}`, matching MATLAB
`main.tex` line 528), with `J_{i,i+1} = J_{i+1,i} = √((i + 1) / 2)`. -/
def hermiteJacobiMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if (j : ℕ) = (i : ℕ) + 1 then Real.sqrt (((i : ℝ) + 1) / 2)
    else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (((j : ℝ) + 1) / 2)
    else 0

/-- Definitional equation for `hermiteJacobiMatrix`. -/
theorem hermiteJacobiMatrix_def (N : ℕ) :
    hermiteJacobiMatrix N =
      Matrix.of fun i j : Fin N ↦
        if (j : ℕ) = (i : ℕ) + 1 then Real.sqrt (((i : ℝ) + 1) / 2)
        else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (((j : ℝ) + 1) / 2)
        else 0 :=
  hermiteJacobiMatrix.eq_1 N

/-- Entrywise formula for `hermiteJacobiMatrix`. -/
theorem hermiteJacobiMatrix_apply (N : ℕ) (i j : Fin N) :
    hermiteJacobiMatrix N i j =
      if (j : ℕ) = (i : ℕ) + 1 then Real.sqrt (((i : ℝ) + 1) / 2)
      else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (((j : ℝ) + 1) / 2)
      else 0 := by
  rw [hermiteJacobiMatrix_def, Matrix.of_apply]

/-- Superdiagonal entry of `hermiteJacobiMatrix`: `J_{i,i+1} = √((i + 1) / 2)`. -/
@[simp]
theorem hermiteJacobiMatrix_apply_succ_right (N : ℕ) {i j : Fin N}
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    hermiteJacobiMatrix N i j = Real.sqrt (((i : ℝ) + 1) / 2) := by
  rw [hermiteJacobiMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]

/-- Subdiagonal entry of `hermiteJacobiMatrix`: `J_{j+1,j} = √((j + 1) / 2)`. -/
@[simp]
theorem hermiteJacobiMatrix_apply_succ_left (N : ℕ) {i j : Fin N}
    (hij : (i : ℕ) = (j : ℕ) + 1) :
    hermiteJacobiMatrix N i j = Real.sqrt (((j : ℝ) + 1) / 2) := by
  have hne : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [hermiteJacobiMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_left_iff.mpr fun h ↦ absurd hij h]

/-- Off-tridiagonal entry of `hermiteJacobiMatrix` vanishes. -/
@[simp]
theorem hermiteJacobiMatrix_apply_of_ne (N : ℕ) {i j : Fin N}
    (h1 : (j : ℕ) ≠ (i : ℕ) + 1) (h2 : (i : ℕ) ≠ (j : ℕ) + 1) :
    hermiteJacobiMatrix N i j = 0 := by
  rw [hermiteJacobiMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- The Hermite Jacobi matrix is symmetric: `Jᵀ = J`. -/
theorem hermiteJacobiMatrix_isSymm (N : ℕ) : (hermiteJacobiMatrix N).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases h1 : (j : ℕ) = (i : ℕ) + 1
  · rw [hermiteJacobiMatrix_apply_succ_left N h1, hermiteJacobiMatrix_apply_succ_right N h1]
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · rw [hermiteJacobiMatrix_apply_succ_right N h2, hermiteJacobiMatrix_apply_succ_left N h2]
    · rw [hermiteJacobiMatrix_apply_of_ne N h2 h1, hermiteJacobiMatrix_apply_of_ne N h1 h2]

/-- The Hermite Jacobi matrix is Hermitian over `ℝ`. -/
theorem hermiteJacobiMatrix_isHermitian (N : ℕ) : (hermiteJacobiMatrix N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact congrFun (congrFun (hermiteJacobiMatrix_isSymm N) i) j

private lemma sum_hermiteJacobiMatrix_mul_apply (N : ℕ) (k : Fin N) (f : ℕ → ℝ) :
    ∑ i : Fin N, hermiteJacobiMatrix N k i * f i =
      (if k.val + 1 < N then Real.sqrt (((k : ℝ) + 1) / 2) * f (k.val + 1) else 0) +
      (if 0 < k.val then Real.sqrt ((k : ℝ) / 2) * f (k.val - 1) else 0) := by
  have hsplit : ∀ i : Fin N,
      hermiteJacobiMatrix N k i * f i =
        (if i.val = k.val + 1 then Real.sqrt (((k : ℝ) + 1) / 2) * f (k.val + 1) else 0) +
        (if k.val = i.val + 1 then Real.sqrt ((k : ℝ) / 2) * f (k.val - 1) else 0) := by
    intro i
    by_cases h1 : i.val = k.val + 1
    · have h2 : k.val ≠ i.val + 1 := by omega
      rw [hermiteJacobiMatrix_apply_succ_right N h1, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, h1, add_zero]
    · by_cases h2 : k.val = i.val + 1
      · have hk_sub : k.val - 1 = i.val := by omega
        have hk_cast : ((i : ℝ) + 1) / 2 = (k : ℝ) / 2 := by
          have : (k : ℝ) = (i : ℝ) + 1 := by exact_mod_cast h2
          rw [this]
        rw [hermiteJacobiMatrix_apply_succ_left N h2, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h, zero_add, hk_sub, hk_cast]
      · rw [hermiteJacobiMatrix_apply_of_ne N h1 h2, zero_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases hk1 : k.val + 1 < N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
      refine (Finset.sum_eq_single ⟨k.val + 1, hk1⟩ ?_ ?_).trans (by simp)
      · intro i _ hi
        have hne : i.val ≠ k.val + 1 := fun h ↦ hi (Fin.ext h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.val ≠ k.val + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · by_cases hk0 : 0 < k.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
      have hk_lt : k.val - 1 < N := by omega
      refine (Finset.sum_eq_single ⟨k.val - 1, hk_lt⟩ ?_ ?_).trans ?_
      · intro i _ hi
        have hne : k.val ≠ i.val + 1 := fun h ↦ hi (Fin.ext (by dsimp; omega))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have heq : k.val = k.val - 1 + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : k.val ≠ i.val + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- **Lemma 2.2 (`\label{lem:jacobi}`, eigenvector relation)**: `J Q = Q Λ`, where `Λ = diag(x)`
is the diagonal matrix of Gauss--Hermite quadrature nodes. -/
theorem hermiteJacobiMatrix_mul_orthFactor (N : ℕ) :
    hermiteJacobiMatrix N * hermiteOrthFactor N =
      hermiteOrthFactor N * Matrix.diagonal (Polynomial.hermiteZero N) := by
  ext k j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [hermiteOrthFactor_apply, ← hermiteDiagVec_def, ← mul_div_assoc]
  rw [← Finset.sum_div, div_mul_eq_mul_div, div_left_inj₀ (hermiteDiagVec_pos N j).ne']
  have hrow := sum_hermiteJacobiMatrix_mul_apply N k
    (fun m ↦ TauCeti.hermiteFunction m (Polynomial.hermiteZero N j))
  have hrec := TauCeti.mul_hermiteFunction k.val (Polynomial.hermiteZero N j)
  have h1 :
      (if k.val + 1 < N then
          Real.sqrt (((k : ℝ) + 1) / 2) *
            TauCeti.hermiteFunction (k.val + 1) (Polynomial.hermiteZero N j)
        else 0) =
      Real.sqrt (((k : ℝ) + 1) / 2) *
        TauCeti.hermiteFunction (k.val + 1) (Polynomial.hermiteZero N j) := by
    by_cases hk1 : k.val + 1 < N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
      have hkN : k.val + 1 = N := by omega
      rw [hkN, hermiteFunction_hermiteZero, mul_zero]
  have h2 :
      (if 0 < k.val then
          Real.sqrt ((k : ℝ) / 2) *
            TauCeti.hermiteFunction (k.val - 1) (Polynomial.hermiteZero N j)
        else 0) =
      Real.sqrt ((k : ℝ) / 2) *
        TauCeti.hermiteFunction (k.val - 1) (Polynomial.hermiteZero N j) := by
    by_cases hk0 : 0 < k.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      have hk0' : k.val = 0 := by omega
      rw [hk0', Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul]
  calc
    ∑ i : Fin N, hermiteJacobiMatrix N k i *
        TauCeti.hermiteFunction i (Polynomial.hermiteZero N j)
      = (if k.val + 1 < N then
            Real.sqrt (((k : ℝ) + 1) / 2) *
              TauCeti.hermiteFunction (k.val + 1) (Polynomial.hermiteZero N j)
          else 0) +
        (if 0 < k.val then
            Real.sqrt ((k : ℝ) / 2) *
              TauCeti.hermiteFunction (k.val - 1) (Polynomial.hermiteZero N j)
          else 0) := hrow
    _ = Real.sqrt (((k : ℝ) + 1) / 2) *
          TauCeti.hermiteFunction (k.val + 1) (Polynomial.hermiteZero N j) +
        Real.sqrt ((k : ℝ) / 2) *
          TauCeti.hermiteFunction (k.val - 1) (Polynomial.hermiteZero N j) := by rw [h1, h2]
    _ = TauCeti.hermiteFunction k (Polynomial.hermiteZero N j) *
          Polynomial.hermiteZero N j := by rw [← hrec, mul_comm]

/-- **Lemma 2.2 (`\label{lem:jacobi}`, eigendecomposition)**: the symmetric Jacobi matrix `J`
factorizes as `J = Q Λ Qᵀ` with orthogonal `Q = hermiteOrthFactor N` and `Λ = diag(x)`. -/
theorem hermiteJacobiMatrix_eigendecomposition (N : ℕ) :
    hermiteJacobiMatrix N =
      hermiteOrthFactor N * Matrix.diagonal (Polynomial.hermiteZero N) *
        (hermiteOrthFactor N)ᵀ := by
  calc
    hermiteJacobiMatrix N
      = hermiteJacobiMatrix N * 1 := (Matrix.mul_one _).symm
    _ = hermiteJacobiMatrix N * (hermiteOrthFactor N * (hermiteOrthFactor N)ᵀ) := by
          rw [hermiteOrthFactor_mul_transpose_self]
    _ = (hermiteJacobiMatrix N * hermiteOrthFactor N) * (hermiteOrthFactor N)ᵀ := by
          rw [Matrix.mul_assoc]
    _ = hermiteOrthFactor N * Matrix.diagonal (Polynomial.hermiteZero N) *
          (hermiteOrthFactor N)ᵀ := by
          rw [hermiteJacobiMatrix_mul_orthFactor]

/-! ### Algorithm 2: Final-Row Sign Law, Uniqueness, and Diagonal Symmetry -/

private lemma deriv_physicistsHermiteR_eval_hermiteZero (m : ℕ) (j : Fin (m + 1)) :
    (Polynomial.physicistsHermiteR (m + 1)).derivative.eval (Polynomial.hermiteZero (m + 1) j) =
      (2 : ℝ) ^ (m + 1) *
        ∏ i ∈ Finset.univ.erase j,
          (Polynomial.hermiteZero (m + 1) j - Polynomial.hermiteZero (m + 1) i) := by
  let x := Polynomial.hermiteZero (m + 1)
  have hsub : Finset.univ.image x ⊆ (Polynomial.physicistsHermiteR (m + 1)).roots.toFinset := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.physicistsHermiteR_ne_zero (m + 1)),
      Polynomial.IsRoot.def]
    exact Polynomial.eval_hermiteZero (m + 1) k
  have himg_card : (Finset.univ.image x).card = m + 1 := by
    rw [Finset.card_image_of_injective _ (Polynomial.strictMono_hermiteZero (m + 1)).injective,
      Finset.card_fin]
  have heq_set : Finset.univ.image x = (Polynomial.physicistsHermiteR (m + 1)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Polynomial.card_roots_toFinset_physicistsHermiteR (m + 1), himg_card])
  have hval : (Polynomial.physicistsHermiteR (m + 1)).roots.toFinset.val =
      (Polynomial.physicistsHermiteR (m + 1)).roots :=
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots_physicistsHermiteR (m + 1))
  have hfac : Polynomial.physicistsHermiteR (m + 1) =
      C ((2 : ℝ) ^ (m + 1)) * Lagrange.nodal Finset.univ x := by
    conv_lhs => rw [(Polynomial.splits_physicistsHermiteR (m + 1)).eq_prod_roots, ← hval]
    rw [Polynomial.leadingCoeff_physicistsHermiteR, ← heq_set, Lagrange.nodal]
    congr 1
    exact Finset.prod_image fun i _ k _ hik ↦
      (Polynomial.strictMono_hermiteZero (m + 1)).injective hik
  rw [hfac, Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ j),
    Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
    one_mul, Polynomial.eval_C_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    Lagrange.nodal, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, x]

private lemma sign_neg_one_pow_mul_pos {k : ℕ} {r : ℝ} (hr : 0 < r) :
    Real.sign ((-1 : ℝ) ^ k * r) = (-1 : ℝ) ^ k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_mul, Real.sign_of_pos hr]
  · rw [hk.neg_one_pow, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hr)]

/-- **Final-row sign law**: at the `j`-th Gauss--Hermite quadrature node `x_j`, the Hermite
function `ψ_{N-1}(x_j)` has alternating sign `(-1)^{N - 1 - j}`. -/
theorem sign_hermiteFunction_pred_hermiteZero (N : ℕ) (j : Fin N) :
    Real.sign (TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j)) =
      (-1 : ℝ) ^ (N - 1 - j.val) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  rw [Nat.succ_sub_one]
  let x := Polynomial.hermiteZero (m + 1)
  let sLt := Finset.univ.filter fun i : Fin (m + 1) ↦ i < j
  let sGt := Finset.univ.filter fun i : Fin (m + 1) ↦ j < i
  have herase_eq : Finset.univ.erase j = sLt ∪ sGt := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, sLt, sGt,
      Finset.mem_filter, true_and]
    omega
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hprod_lt : 0 < ∏ i ∈ sLt, (x j - x i) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    exact sub_pos.mpr (Polynomial.strictMono_hermiteZero (m + 1) (Finset.mem_filter.mp hi).2)
  have hprod_gt_pos : 0 < ∏ i ∈ sGt, (x i - x j) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    exact sub_pos.mpr (Polynomial.strictMono_hermiteZero (m + 1) (Finset.mem_filter.mp hi).2)
  have hprod_gt : ∏ i ∈ sGt, (x j - x i) = (-1 : ℝ) ^ sGt.card * ∏ i ∈ sGt, (x i - x j) := by
    have hneg : ∀ i ∈ sGt, x j - x i = (-1 : ℝ) * (x i - x j) := fun i _ ↦ by ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard_gt : sGt.card = m - j.val := by
    have hbij : sGt.card = (Finset.Ioc j.val m).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hi).2, by omega⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro v hv
        obtain ⟨hjv, hvm⟩ := Finset.mem_Ioc.mp hv
        exact ⟨⟨v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv⟩, rfl⟩
    rw [hbij, Nat.card_Ioc]
  have hder : (Polynomial.physicistsHermiteR (m + 1)).derivative.eval (x j) =
      (-1 : ℝ) ^ (m - j.val) *
        ((2 : ℝ) ^ (m + 1) * (∏ i ∈ sLt, (x j - x i)) * ∏ i ∈ sGt, (x i - x j)) := by
    rw [deriv_physicistsHermiteR_eval_hermiteZero, herase_eq, Finset.prod_union hdisj,
      hprod_gt, hcard_gt]
    ring
  have hH_rel : (Polynomial.physicistsHermiteR (m + 1)).derivative.eval (x j) =
      (2 * ((m : ℝ) + 1)) * (Polynomial.physicistsHermiteR m).eval (x j) := by
    rw [Polynomial.derivative_physicistsHermiteR_succ m, Polynomial.eval_mul, Polynomial.eval_C]
  have hψ : TauCeti.hermiteFunction m (x j) =
      (-1 : ℝ) ^ (m - j.val) *
        ((((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x j ^ 2 / 2)) / (2 * ((m : ℝ) + 1))) *
          ((2 : ℝ) ^ (m + 1) * (∏ i ∈ sLt, (x j - x i)) * ∏ i ∈ sGt, (x i - x j))) := by
    rw [hermiteFunction_eq_physicistsHermiteR]
    have hm1 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
    have hHm : (Polynomial.physicistsHermiteR m).eval (x j) =
        (Polynomial.physicistsHermiteR (m + 1)).derivative.eval (x j) / (2 * ((m : ℝ) + 1)) := by
      rw [hH_rel, mul_div_cancel_left₀ _ hm1]
    rw [hHm, hder]; ring
  rw [hψ]
  exact sign_neg_one_pow_mul_pos (by positivity)

/-- Multiplying the final row `(N - 1)` of `hermiteOrthFactor N` by the alternating sign
`(-1)^{N - 1 - j}` yields the constant `(√N)⁻¹`. -/
theorem hermiteOrthFactor_lastRow_mul_sign {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    hermiteOrthFactor N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j * (-1 : ℝ) ^ (N - 1 - j.val) =
      (Real.sqrt N)⁻¹ := by
  rw [hermiteOrthFactor_apply, Fin.val_mk, ← sign_hermiteFunction_pred_hermiteZero N j]
  set y := TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j)
  have hy : y ≠ 0 := hermiteFunction_pred_hermiteZero_ne_zero N j
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  rcases lt_trichotomy y 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; field_simp
  · exact absurd hzero hy
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; field_simp

/-- Column-sign normalization of an eigenvector matrix `U ∈ ℝ^{N × N}` of `hermiteJacobiMatrix N`
so that its final row `(N - 1)` has alternating signs `(-1)^{N - 1 - j}` (Algorithm 2,
`main.tex` line 374, corrected from 1-based MATLAB `main.tex` line 530). -/
def golubWelschNormalizeSigns {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    U i j * Real.sign (U ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j) * (-1 : ℝ) ^ (N - 1 - j.val)

/-- Definitional equation for `golubWelschNormalizeSigns`. -/
theorem golubWelschNormalizeSigns_def {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin N) (Fin N) ℝ) :
    golubWelschNormalizeSigns hN U =
      Matrix.of fun i j : Fin N ↦
        U i j * Real.sign (U ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j) * (-1 : ℝ) ^ (N - 1 - j.val) :=
  golubWelschNormalizeSigns.eq_1 hN U

/-- Entrywise formula for `golubWelschNormalizeSigns`. -/
@[simp, grind =]
theorem golubWelschNormalizeSigns_apply {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    golubWelschNormalizeSigns hN U i j =
      U i j * Real.sign (U ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j) * (-1 : ℝ) ^ (N - 1 - j.val) := by
  rw [golubWelschNormalizeSigns_def, Matrix.of_apply]

private lemma hermiteOrthFactor_lastRow_eq {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    hermiteOrthFactor N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j =
      (-1 : ℝ) ^ (N - 1 - j.val) * (Real.sqrt N)⁻¹ := by
  have hmul := hermiteOrthFactor_lastRow_mul_sign hN j
  calc
    hermiteOrthFactor N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j
      = (hermiteOrthFactor N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j *
          (-1 : ℝ) ^ (N - 1 - j.val)) * (-1 : ℝ) ^ (N - 1 - j.val) := by
            rw [mul_assoc, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : ℝ) ^ (N - 1 - j.val) * (Real.sqrt N)⁻¹ := by rw [hmul, mul_comm]

/-- `hermiteOrthFactor N` is fixed by `golubWelschNormalizeSigns`. -/
theorem golubWelschNormalizeSigns_hermiteOrthFactor {N : ℕ} (hN : 1 ≤ N) :
    golubWelschNormalizeSigns hN (hermiteOrthFactor N) = hermiteOrthFactor N := by
  ext i j
  rw [golubWelschNormalizeSigns_apply, hermiteOrthFactor_lastRow_eq hN j,
    sign_neg_one_pow_mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))),
    mul_assoc, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Uniqueness of sign-normalized eigenvectors**: any orthogonal eigenvector matrix `U` of
`hermiteJacobiMatrix N` ordered by `Polynomial.hermiteZero N` satisfies
`golubWelschNormalizeSigns hN U = hermiteOrthFactor N`. -/
theorem golubWelschNormalizeSigns_eq_hermiteOrthFactor_of_eigendecomp {N : ℕ} (hN : 1 ≤ N)
    {U : Matrix (Fin N) (Fin N) ℝ} (hU_orth : Uᵀ * U = 1)
    (hU_eig : hermiteJacobiMatrix N * U = U * Matrix.diagonal (Polynomial.hermiteZero N)) :
    golubWelschNormalizeSigns hN U = hermiteOrthFactor N := by
  let Q := hermiteOrthFactor N
  let M : Matrix (Fin N) (Fin N) ℝ := Qᵀ * U
  have hQ_comm : Matrix.diagonal (Polynomial.hermiteZero N) * Qᵀ = Qᵀ * hermiteJacobiMatrix N := by
    have ht := congrArg Matrix.transpose (hermiteJacobiMatrix_mul_orthFactor N)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      hermiteJacobiMatrix_isSymm N] at ht
    exact ht.symm
  have hM_comm : Matrix.diagonal (Polynomial.hermiteZero N) * M =
      M * Matrix.diagonal (Polynomial.hermiteZero N) := by
    calc
      Matrix.diagonal (Polynomial.hermiteZero N) * (Qᵀ * U)
        = (Matrix.diagonal (Polynomial.hermiteZero N) * Qᵀ) * U := by rw [Matrix.mul_assoc]
      _ = (Qᵀ * hermiteJacobiMatrix N) * U := by rw [hQ_comm]
      _ = Qᵀ * (hermiteJacobiMatrix N * U) := by rw [Matrix.mul_assoc]
      _ = (Qᵀ * U) * Matrix.diagonal (Polynomial.hermiteZero N) := by
            rw [hU_eig, Matrix.mul_assoc]
  have hM_off : ∀ k j : Fin N, k ≠ j → M k j = 0 := by
    intro k j hkj
    have hent := congrFun (congrFun hM_comm k) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
    have hdiff : Polynomial.hermiteZero N k - Polynomial.hermiteZero N j ≠ 0 :=
      sub_ne_zero.mpr ((Polynomial.strictMono_hermiteZero N).injective.ne hkj)
    exact mul_left_cancel₀ hdiff (by linear_combination hent)
  have hM_orth : Mᵀ * M = 1 := by
    calc
      (Qᵀ * U)ᵀ * (Qᵀ * U)
        = Uᵀ * (Q * Qᵀ) * U := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hermiteOrthFactor_mul_transpose_self, Matrix.mul_one]
      _ = 1 := hU_orth
  have hM_sq : ∀ j : Fin N, M j j ^ 2 = 1 := by
    intro j
    have hent := congrFun (congrFun hM_orth j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j] at hent
    · simpa [sq] using hent
    · intro k _ hkj; rw [Matrix.transpose_apply, hM_off k j hkj, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hU_eq : U = Q * M := by
    calc
      U = 1 * U := (Matrix.one_mul U).symm
      _ = (Q * Qᵀ) * U := by rw [hermiteOrthFactor_mul_transpose_self]
      _ = Q * (Qᵀ * U) := Matrix.mul_assoc Q Qᵀ U
  have hU_entry : ∀ i j : Fin N, U i j = Q i j * M j j := by
    intro i j
    rw [hU_eq, Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hkj; rw [hM_off k j hkj, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  ext i j
  have hQ_last : Q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j =
      (-1 : ℝ) ^ (N - 1 - j.val) * (Real.sqrt N)⁻¹ :=
    hermiteOrthFactor_lastRow_eq hN j
  rw [golubWelschNormalizeSigns_apply, hU_entry i j,
    hU_entry ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j, hQ_last]
  have hM_pm : M j j = 1 ∨ M j j = -1 := sq_eq_one_iff.mp (hM_sq j)
  have hsqrt_pos : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  rcases hM_pm with h1 | hm1
  · rw [h1, mul_one, mul_one, sign_neg_one_pow_mul_pos hsqrt_pos, mul_assoc, ← sq, ← pow_mul,
      mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]
  · rw [hm1,
      show (-1 : ℝ) ^ (N - 1 - j.val) * (Real.sqrt N)⁻¹ * -1 =
        (-1 : ℝ) ^ (N - 1 - j.val + 1) * (Real.sqrt N)⁻¹ by rw [pow_succ]; ring,
      sign_neg_one_pow_mul_pos hsqrt_pos, pow_succ]
    calc
      Q i j * -1 * ((-1 : ℝ) ^ (N - 1 - j.val) * -1) * (-1 : ℝ) ^ (N - 1 - j.val)
        = Q i j * (((-1 : ℝ) ^ (N - 1 - j.val)) ^ 2) := by ring
      _ = Q i j := by rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Reconstructs the full diagonal vector `d ∈ ℝ^N` from its values on the nonnegative-node
indices `N / 2 ≤ j` by reflection symmetry across `Fin.rev` (`main.tex` lines 350 and 533). -/
def golubWelschDiagFromNonneg (N : ℕ) (dPos : {j : Fin N // N / 2 ≤ j.val} → ℝ) (j : Fin N) : ℝ :=
  if hj : N / 2 ≤ j.val then dPos ⟨j, hj⟩
  else dPos ⟨Fin.rev j, by simp only [Fin.val_rev]; omega⟩

/-- Definitional equation for `golubWelschDiagFromNonneg`. -/
theorem golubWelschDiagFromNonneg_def (N : ℕ) (dPos : {j : Fin N // N / 2 ≤ j.val} → ℝ)
    (j : Fin N) :
    golubWelschDiagFromNonneg N dPos j =
      if hj : N / 2 ≤ j.val then dPos ⟨j, hj⟩
      else dPos ⟨Fin.rev j, by simp only [Fin.val_rev]; omega⟩ :=
  golubWelschDiagFromNonneg.eq_1 N dPos j

/-- Mirroring nonnegative-node diagonal entries recovers `hermiteDiagVec N`. -/
theorem golubWelschDiagFromNonneg_eq_hermiteDiagVec (N : ℕ)
    (dPos : {j : Fin N // N / 2 ≤ j.val} → ℝ)
    (hdPos : ∀ j : {j : Fin N // N / 2 ≤ j.val},
      dPos j = Real.sqrt N * |TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j.val)|) :
    golubWelschDiagFromNonneg N dPos = hermiteDiagVec N := by
  ext j
  rw [golubWelschDiagFromNonneg_def]
  split_ifs with hj
  · rw [hdPos ⟨j, hj⟩, hermiteDiagVec_def]
  · rw [hdPos ⟨Fin.rev j, _⟩, ← hermiteDiagVec_def, hermiteDiagVec_rev]

/-- **Correctness of Algorithm 2 (`\label{alg:GolubWelschHermiteTransform}`,
`main.tex` lines 368–400 & 521–534)**: from any orthogonal eigenvector matrix `U` of
`hermiteJacobiMatrix N` ordered by `Polynomial.hermiteZero N` and any vector `dPos` matching
`√N |ψ_{N-1}(x_j)|` on `N / 2 ≤ j`, the normalized factor `Q = golubWelschNormalizeSigns hN U`
and symmetric diagonal `d = golubWelschDiagFromNonneg N dPos` satisfy `T = diag(d) Qᵀ` and
`T⁻¹ = Q diag(d)⁻¹`. -/
theorem golubWelschAlgorithm_correct {N : ℕ} (hN : 1 ≤ N)
    {U : Matrix (Fin N) (Fin N) ℝ} (hU_orth : Uᵀ * U = 1)
    (hU_eig : hermiteJacobiMatrix N * U = U * Matrix.diagonal (Polynomial.hermiteZero N))
    {dPos : {j : Fin N // N / 2 ≤ j.val} → ℝ}
    (hdPos : ∀ j : {j : Fin N // N / 2 ≤ j.val},
      dPos j = Real.sqrt N * |TauCeti.hermiteFunction (N - 1) (Polynomial.hermiteZero N j.val)|) :
    let Q := golubWelschNormalizeSigns hN U
    let d := golubWelschDiagFromNonneg N dPos
    Matrix.diagonal d * Qᵀ = hermiteTransformMatrix N ∧
      Q * (Matrix.diagonal d)⁻¹ = (hermiteTransformMatrix N)⁻¹ := by
  dsimp only
  rw [golubWelschNormalizeSigns_eq_hermiteOrthFactor_of_eigendecomp hN hU_orth hU_eig,
    golubWelschDiagFromNonneg_eq_hermiteDiagVec N dPos hdPos, ← hermiteDiagFactor_def,
    ← hermiteTransformMatrix_eq_diagFactor_mul_transpose_orthFactor,
    ← hermiteTransformMatrix_inv_eq_orthFactor_mul_inv_diagFactor]
  exact ⟨rfl, rfl⟩

/-! ### Clenshaw's Algorithm and Hybrid Hermite Function Evaluator -/

/-- Evaluates `ψ_N(x)` via Clenshaw's backward recurrence (`main.tex` lines 321 and 538–544),
initializing `v_N = exp(-x^2 / 2) / π^{1/4}`, `v_{N+1} = 0`, and iterating
`v_{k-1} = x * √(2 / k) * v_k - v_{k+1} / √(1 + 1 / k)` for `k = N` down to `1`. -/
def clenshawHermiteLast (N : ℕ) (x : ℝ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℝ × ℝ)
    (Real.exp (-(x ^ 2 / 2)) / Real.pi ^ (1 / 4 : ℝ), 0)
    (fun s prev ↦
      let k : ℝ := ((N - s : ℕ) : ℝ)
      (x * prev.1 * Real.sqrt (2 / k) - prev.2 / Real.sqrt (1 + 1 / k), prev.1)) N).1

/-- Definitional equation for `clenshawHermiteLast`. -/
theorem clenshawHermiteLast_def (N : ℕ) (x : ℝ) :
    clenshawHermiteLast N x =
      (Nat.rec (motive := fun _ ↦ ℝ × ℝ)
        (Real.exp (-(x ^ 2 / 2)) / Real.pi ^ (1 / 4 : ℝ), 0)
        (fun s prev ↦
          let k : ℝ := ((N - s : ℕ) : ℝ)
          (x * prev.1 * Real.sqrt (2 / k) - prev.2 / Real.sqrt (1 + 1 / k), prev.1)) N).1 :=
  clenshawHermiteLast.eq_1 N x

/-- **Exactness of Clenshaw's algorithm**: for all `N : ℕ` and `x : ℝ`,
`clenshawHermiteLast N x = TauCeti.hermiteFunction N x`. -/
theorem clenshawHermiteLast_eq_hermiteFunction (N : ℕ) (x : ℝ) :
    clenshawHermiteLast N x = TauCeti.hermiteFunction N x := by
  let aux : ℕ → ℝ × ℝ := Nat.rec (motive := fun _ ↦ ℝ × ℝ)
    (Real.exp (-(x ^ 2 / 2)) / Real.pi ^ (1 / 4 : ℝ), 0)
    (fun s prev ↦
      let k : ℝ := ((N - s : ℕ) : ℝ)
      (x * prev.1 * Real.sqrt (2 / k) - prev.2 / Real.sqrt (1 + 1 / k), prev.1))
  have haux_zero : aux 0 = (Real.exp (-(x ^ 2 / 2)) / Real.pi ^ (1 / 4 : ℝ), 0) := rfl
  have haux_succ : ∀ s : ℕ, aux (s + 1) =
      (x * (aux s).1 * Real.sqrt (2 / ((N - s : ℕ) : ℝ)) -
        (aux s).2 / Real.sqrt (1 + 1 / ((N - s : ℕ) : ℝ)), (aux s).1) := fun _ ↦ rfl
  let v : ℕ → ℝ := fun j ↦ if j ≤ N then (aux (N - j)).1 else 0
  have hv0 : v 0 = clenshawHermiteLast N x := by
    dsimp only [v, aux]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le N) h, Nat.sub_zero,
      clenshawHermiteLast_def]
  have hvN : v N = TauCeti.hermiteFunction 0 x := by
    have hpi : Real.pi ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt Real.pi) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    dsimp only [v]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self, haux_zero, hpi,
      TauCeti.hermiteFunction_zero]
  have hvN1 : v (N + 1) = 0 := by
    dsimp only [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hv_rec : ∀ r < N,
      v r = x * v (r + 1) * Real.sqrt (2 / ((r : ℝ) + 1)) -
        v (r + 2) / Real.sqrt (1 + 1 / ((r : ℝ) + 1)) := by
    intro r hr
    have hsub : N - r = (N - (r + 1)) + 1 := by omega
    have hk_eq : ((N - (N - (r + 1)) : ℕ) : ℝ) = (r : ℝ) + 1 := by
      have : N - (N - (r + 1)) = r + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    dsimp only [v]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.le h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r + 1 ≤ N) h,
      hsub, haux_succ, hk_eq]
    by_cases hr2 : r + 2 ≤ N
    · have hsub2 : N - (r + 1) = (N - (r + 2)) + 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr2 h, hsub2, haux_succ]
    · have htop : N - (r + 1) = 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr2, htop, haux_zero]
  let S : ℕ → ℝ := fun r ↦
    TauCeti.hermiteFunction r x * v r -
      if hr : 0 < r then
        Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) * TauCeti.hermiteFunction (r - 1) x * v (r + 1)
      else 0
  have hS_step : ∀ r < N, S r = S (r + 1) := by
    intro r hr
    dsimp only [S]
    have hcoeff : (Real.sqrt (1 + 1 / ((r : ℝ) + 1)))⁻¹ =
        Real.sqrt (((r : ℝ) + 1) / ((r : ℝ) + 2)) := by
      rw [← Real.sqrt_inv,
        show (1 + 1 / ((r : ℝ) + 1))⁻¹ = ((r : ℝ) + 1) / ((r : ℝ) + 2) by field_simp; ring]
    rw [dite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_pos r) h, Nat.add_sub_cancel]
    push_cast
    rw [hv_rec r hr, div_eq_mul_inv (v (r + 2)) _, hcoeff,
      show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), sub_zero]
      have hrec0 := hermiteFunction_succ_recurrence 0 x
      simp only [Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, zero_mul, sub_zero] at hrec0 ⊢
      rw [hrec0]; ring
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd hr0 h]
      have hrec := hermiteFunction_succ_recurrence r x
      calc
        TauCeti.hermiteFunction r x *
              (x * v (r + 1) * Real.sqrt (2 / ((r : ℝ) + 1)) -
                v (r + 2) * Real.sqrt (((r : ℝ) + 1) / ((r : ℝ) + 2))) -
            Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) * TauCeti.hermiteFunction (r - 1) x * v (r + 1)
          = (Real.sqrt (2 / ((r : ℝ) + 1)) * x * TauCeti.hermiteFunction r x -
                Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) * TauCeti.hermiteFunction (r - 1) x) *
              v (r + 1) -
            Real.sqrt (((r : ℝ) + 1) / ((r : ℝ) + 2)) *
              TauCeti.hermiteFunction r x * v (r + 2) := by ring
        _ = TauCeti.hermiteFunction (r + 1) x * v (r + 1) -
              Real.sqrt (((r : ℝ) + 1) / ((r : ℝ) + 2)) *
                TauCeti.hermiteFunction r x * v (r + 2) := by rw [← hrec]
  have hS_eq : ∀ r ≤ N, S 0 = S r := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih => exact (ih (Nat.le_of_succ_le hr)).trans (hS_step r hr)
  have h0N := hS_eq N le_rfl
  dsimp only [S] at h0N
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), sub_zero, hv0, hvN, hvN1] at h0N
  have htail :
      (if hr : 0 < N then
        Real.sqrt ((N : ℝ) / ((N : ℝ) + 1)) * TauCeti.hermiteFunction (N - 1) x * 0
      else 0) = 0 := by split_ifs <;> ring
  rw [htail, sub_zero, mul_comm (TauCeti.hermiteFunction N x)] at h0N
  have hψ0_ne : TauCeti.hermiteFunction 0 x ≠ 0 := by
    rw [TauCeti.hermiteFunction_zero]; positivity
  exact mul_left_cancel₀ hψ0_ne h0N

/-- Hybrid Hermite function evaluator from Appendix A (`main.tex` lines 536–576, `herm_func`):
uses Clenshaw's backward recurrence for `N ≤ 200` and the two-term Olver–Airy asymptotic
expansion `airyHermiteApprox` for `N > 200`. -/
def golubWelschHermiteEval (N : ℕ) (x : ℝ) : ℝ :=
  if N ≤ 200 then clenshawHermiteLast N x else airyHermiteApprox N x

/-- Definitional equation for `golubWelschHermiteEval`. -/
theorem golubWelschHermiteEval_def (N : ℕ) (x : ℝ) :
    golubWelschHermiteEval N x =
      if N ≤ 200 then clenshawHermiteLast N x else airyHermiteApprox N x :=
  golubWelschHermiteEval.eq_1 N x

/-- For `N ≤ 200`, `golubWelschHermiteEval` evaluates via Clenshaw's algorithm. -/
@[simp]
theorem golubWelschHermiteEval_of_le {N : ℕ} (hN : N ≤ 200) (x : ℝ) :
    golubWelschHermiteEval N x = clenshawHermiteLast N x := by
  rw [golubWelschHermiteEval_def, ite_eq_left_iff.mpr fun h ↦ absurd hN h]

/-- For `200 < N`, `golubWelschHermiteEval` evaluates via the Olver–Airy approximation. -/
@[simp]
theorem golubWelschHermiteEval_of_gt {N : ℕ} (hN : 200 < N) (x : ℝ) :
    golubWelschHermiteEval N x = airyHermiteApprox N x := by
  rw [golubWelschHermiteEval_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr hN)]

/-! ### Gershgorin / Row-Sum Bound on Gauss--Hermite Nodes -/

private lemma sqrt_half_succ_add_sqrt_half_lt (m : ℕ) :
    Real.sqrt (((m : ℝ) + 1) / 2) + Real.sqrt ((m : ℝ) / 2) <
      Real.sqrt (2 * (m : ℝ) + 1) := by
  have h1 : 0 < ((m : ℝ) + 1) / 2 := by positivity
  have h2 : 0 ≤ (m : ℝ) / 2 := by positivity
  have h3 : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hprod_lt : Real.sqrt (((m : ℝ) + 1) / 2 * ((m : ℝ) / 2)) <
      ((m : ℝ) + 1 / 2) / 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hsq : (Real.sqrt (((m : ℝ) + 1) / 2) + Real.sqrt ((m : ℝ) / 2)) ^ 2 <
      2 * (m : ℝ) + 1 := by
    calc
      (Real.sqrt (((m : ℝ) + 1) / 2) + Real.sqrt ((m : ℝ) / 2)) ^ 2
        = Real.sqrt (((m : ℝ) + 1) / 2) ^ 2 + Real.sqrt ((m : ℝ) / 2) ^ 2 +
            2 * (Real.sqrt (((m : ℝ) + 1) / 2) * Real.sqrt ((m : ℝ) / 2)) := by ring
      _ = ((m : ℝ) + 1) / 2 + (m : ℝ) / 2 +
            2 * Real.sqrt (((m : ℝ) + 1) / 2 * ((m : ℝ) / 2)) := by
            rw [Real.sq_sqrt h1.le, Real.sq_sqrt h2, ← Real.sqrt_mul h1.le]
      _ < ((m : ℝ) + 1) / 2 + (m : ℝ) / 2 + 2 * (((m : ℝ) + 1 / 2) / 2) := by linarith
      _ = 2 * (m : ℝ) + 1 := by ring
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (((m : ℝ) + 1) / 2) + Real.sqrt ((m : ℝ) / 2))]
  exact Real.sqrt_lt_sqrt (by positivity) hsq

/-- **Gershgorin / row-sum node bound (`main.tex` lines 327 and 537)**: every `N`-point
Gauss--Hermite quadrature node `x_k` satisfies `|x_k| < √(2N - 1)`. In particular, when
`N = n + 1`, `x_k ∈ (-√(2n + 1), √(2n + 1))`, so `t = x_k / √(2n + 1) ∈ (-1, 1)`. -/
theorem abs_hermiteZero_lt_sqrt {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    |Polynomial.hermiteZero N k| < Real.sqrt (2 * (N : ℝ) - 1) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let q : Fin N → ℝ := fun i ↦ hermiteOrthFactor N i k
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |q i|) Finset.univ_nonempty
  have hsum_sq : ∑ i : Fin N, q i ^ 2 = 1 := by
    have hent := congrFun (congrFun (transpose_hermiteOrthFactor_mul_self N) k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hent
    simpa [q, sq] using hent
  have hM_pos : 0 < |q i₀| := by
    by_contra hle
    push Not at hle
    have hzero : ∑ i : Fin N, q i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi_zero : |q i| = 0 := le_antisymm ((hi₀ i (Finset.mem_univ i)).trans hle) (abs_nonneg _)
      rw [abs_eq_zero.mp hi_zero]; ring
    linarith
  have heig : ∑ j : Fin N, hermiteJacobiMatrix N i₀ j * q j =
      Polynomial.hermiteZero N k * q i₀ := by
    have hent := congrFun (congrFun (hermiteJacobiMatrix_mul_orthFactor N) i₀) k
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hent
    simpa [q, mul_comm] using hent
  have hgersh : |Polynomial.hermiteZero N k| * |q i₀| ≤
      (∑ j : Fin N, |hermiteJacobiMatrix N i₀ j|) * |q i₀| := by
    calc
      |Polynomial.hermiteZero N k| * |q i₀|
        = |Polynomial.hermiteZero N k * q i₀| := (abs_mul _ _).symm
      _ = |∑ j : Fin N, hermiteJacobiMatrix N i₀ j * q j| := by rw [heig]
      _ ≤ ∑ j : Fin N, |hermiteJacobiMatrix N i₀ j * q j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, |hermiteJacobiMatrix N i₀ j| * |q j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin N, |hermiteJacobiMatrix N i₀ j| * |q i₀| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin N, |hermiteJacobiMatrix N i₀ j|) * |q i₀| := (Finset.sum_mul _ _ _).symm
  have hle_row : |Polynomial.hermiteZero N k| ≤ ∑ j : Fin N, |hermiteJacobiMatrix N i₀ j| :=
    le_of_mul_le_mul_right hgersh hM_pos
  have hnonneg : ∀ j : Fin N, 0 ≤ hermiteJacobiMatrix N i₀ j := by
    intro j; rw [hermiteJacobiMatrix_apply]; split_ifs <;> positivity
  have habs_row : ∑ j : Fin N, |hermiteJacobiMatrix N i₀ j| =
      (if i₀.val + 1 < N then Real.sqrt (((i₀ : ℝ) + 1) / 2) else 0) +
      (if 0 < i₀.val then Real.sqrt ((i₀ : ℝ) / 2) else 0) := by
    calc
      ∑ j : Fin N, |hermiteJacobiMatrix N i₀ j|
        = ∑ j : Fin N, hermiteJacobiMatrix N i₀ j * (fun _ ↦ (1 : ℝ)) j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_of_nonneg (hnonneg j), mul_one]
      _ = (if i₀.val + 1 < N then Real.sqrt (((i₀ : ℝ) + 1) / 2) * (1 : ℝ) else 0) +
          (if 0 < i₀.val then Real.sqrt ((i₀ : ℝ) / 2) * (1 : ℝ) else 0) :=
            sum_hermiteJacobiMatrix_mul_apply N i₀ (fun _ ↦ (1 : ℝ))
      _ = (if i₀.val + 1 < N then Real.sqrt (((i₀ : ℝ) + 1) / 2) else 0) +
          (if 0 < i₀.val then Real.sqrt ((i₀ : ℝ) / 2) else 0) := by simp only [mul_one]
  have hrow_le :
      (if i₀.val + 1 < N then Real.sqrt (((i₀ : ℝ) + 1) / 2) else 0) +
        (if 0 < i₀.val then Real.sqrt ((i₀ : ℝ) / 2) else 0) ≤
      Real.sqrt (((i₀ : ℝ) + 1) / 2) + Real.sqrt ((i₀ : ℝ) / 2) := by
    refine add_le_add ?_ ?_
    · split_ifs
      · exact le_rfl
      · positivity
    · split_ifs
      · exact le_rfl
      · positivity
  have hi₀_le : 2 * (i₀ : ℝ) + 1 ≤ 2 * (N : ℝ) - 1 := by
    have : (i₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i₀.isLt
    linarith
  exact (hle_row.trans (habs_row.le.trans hrow_le)).trans_lt
    ((sqrt_half_succ_add_sqrt_half_lt i₀.val).trans_le (Real.sqrt_le_sqrt hi₀_le))

/-! ### Source Discrepancy Counterexamples (`N = 2`) -/

/-- Uncorrected Jacobi matrix from `\eqref{eqn:ghJacobimatrix}` (`main.tex` lines 299–305),
using `√(i / 2)` on the superdiagonal `(i, i + 1)` and `√(j / 2)` on the subdiagonal
`(j + 1, j)` (a 1-based to 0-based indexing slip that makes `J = 0` at `N = 2`). -/
def naiveHermiteJacobiMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if (j : ℕ) = (i : ℕ) + 1 then Real.sqrt ((i : ℝ) / 2)
    else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt ((j : ℝ) / 2)
    else 0

/-- Definitional equation for `naiveHermiteJacobiMatrix`. -/
theorem naiveHermiteJacobiMatrix_def (N : ℕ) :
    naiveHermiteJacobiMatrix N =
      Matrix.of fun i j : Fin N ↦
        if (j : ℕ) = (i : ℕ) + 1 then Real.sqrt ((i : ℝ) / 2)
        else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt ((j : ℝ) / 2)
        else 0 :=
  naiveHermiteJacobiMatrix.eq_1 N

/-- **Erratum 1 counterexample (`N = 2`)**: the 0-based formula `J_{i,i+1} = √(i / 2)` in
`\eqref{eqn:ghJacobimatrix}` (`main.tex` lines 299–305) fails `J = Q Λ Qᵀ` at `N = 2` because
its `(0, 1)` entry vanishes while `(Q Λ Qᵀ)_{0,1} = √(1 / 2) ≠ 0`. -/
theorem naiveHermiteJacobiMatrix_two_ne :
    naiveHermiteJacobiMatrix 2 ≠
      hermiteOrthFactor 2 * Matrix.diagonal (Polynomial.hermiteZero 2) *
        (hermiteOrthFactor 2)ᵀ := by
  rw [← hermiteJacobiMatrix_eigendecomposition 2]
  intro h
  have hent := congrFun (congrFun h 0) 1
  rw [naiveHermiteJacobiMatrix_def, Matrix.of_apply, hermiteJacobiMatrix_apply_succ_right 2 rfl]
    at hent
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, ↓reduceIte, Nat.cast_zero, zero_div,
    Real.sqrt_zero] at hent
  have hpos : (0 : ℝ) < Real.sqrt (((0 : ℝ) + 1) / 2) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Uncorrected sign-adjusted orthogonal factor from Algorithm 2 (`main.tex` line 374),
multiplying column `j` of `hermiteOrthFactor N` by `sign(Q_{N-1,j}) * (-1)^{N + j}` instead of
`sign(Q_{N-1,j}) * (-1)^{N - 1 - j}`, which flips the sign of every column. -/
def naiveSignOrthFactor (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if hN : 1 ≤ N then
      hermiteOrthFactor N i j *
        Real.sign (hermiteOrthFactor N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j) *
        (-1 : ℝ) ^ (N + j.val)
    else 0

/-- Definitional equation for `naiveSignOrthFactor`. -/
theorem naiveSignOrthFactor_def (N : ℕ) :
    naiveSignOrthFactor N =
      Matrix.of fun i j : Fin N ↦
        if hN : 1 ≤ N then
          hermiteOrthFactor N i j *
            Real.sign (hermiteOrthFactor N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j) *
            (-1 : ℝ) ^ (N + j.val)
        else 0 :=
  naiveSignOrthFactor.eq_1 N

/-- **Erratum 2 counterexample (`N = 2`)**: the 0-based sign multiplier `(-1)^{N + j}` in
Algorithm 2 (`main.tex` line 374) yields `D (naiveSignOrthFactor 2)ᵀ = -T ≠ T`. -/
theorem naiveSignOrthFactor_two_ne :
    hermiteDiagFactor 2 * (naiveSignOrthFactor 2)ᵀ ≠ hermiteTransformMatrix 2 := by
  have hneg : naiveSignOrthFactor 2 = -hermiteOrthFactor 2 := by
    ext i j
    rw [naiveSignOrthFactor_def, Matrix.of_apply, Matrix.neg_apply]
    split_ifs with h
    · have hlast : hermiteOrthFactor 2 ⟨2 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ j =
          (-1 : ℝ) ^ (2 - 1 - j.val) * (Real.sqrt 2)⁻¹ := by
        have hmul := hermiteOrthFactor_lastRow_mul_sign (by decide : 1 ≤ 2) j
        calc
          hermiteOrthFactor 2 ⟨2 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ j
            = hermiteOrthFactor 2 ⟨2 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ j *
                ((-1 : ℝ) ^ (2 - 1 - j.val) * (-1 : ℝ) ^ (2 - 1 - j.val)) := by
                  rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]
          _ = (hermiteOrthFactor 2 ⟨2 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ j *
                (-1 : ℝ) ^ (2 - 1 - j.val)) * (-1 : ℝ) ^ (2 - 1 - j.val) := by ring
          _ = (-1 : ℝ) ^ (2 - 1 - j.val) * (Real.sqrt 2)⁻¹ := by
                rw [hmul, Nat.cast_ofNat, mul_comm]
      rw [hlast, sign_neg_one_pow_mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)),
        mul_assoc, ← pow_add]
      have hodd : Odd (2 - 1 - j.val + (2 + j.val)) := by
        have hj : j.val < 2 := j.isLt
        refine ⟨1, by omega⟩
      rw [hodd.neg_one_pow, mul_neg_one]
    · omega
  rw [hneg, Matrix.transpose_neg, Matrix.mul_neg,
    ← hermiteTransformMatrix_eq_diagFactor_mul_transpose_orthFactor]
  intro h
  have hent := congrFun (congrFun h 0) 0
  rw [Matrix.neg_apply, hermiteTransformMatrix_apply, Fin.val_zero,
    TauCeti.hermiteFunction_zero] at hent
  have hpos :
      0 < Real.exp (-(Polynomial.hermiteZero 2 0 ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) := by
    positivity
  linarith

end Papers.arxiv_2604_02041

end
