module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Demin and Fabrice Rouillier,
   "Fast Rational Univariate Representation via Gaussian Elimination", arXiv:2607.06397 (v2),
   https://arxiv.org/abs/2607.06397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Minpoly.Field
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
public import Papers.arxiv_2607_06397.MultiplicationMatrices
public import Papers.arxiv_2607_06397.IncrementalEchelon
import Mathlib.Tactic.Ring

/-!
# Minimal Polynomial Computation, Bivariate Kernels, and Echelon Reuse

This module formalizes Step 4 and Step 5 of Algorithm 1, Section 4.2, Section 4.3, and
Section 5.3 ("Amortizing the cost of Gaussian elimination") of Demin and Rouillier,
*Fast Rational Univariate Representation via Gaussian Elimination* (`arXiv:2607.06397v2`),
proved under standard Lean axioms. All declarations live in `Papers.arxiv_2607_06397`.
Concrete instantiations (`shapeExampleIdeal`, `nilpotentIdeal1`) and the bivariate lexicographic
Gröbner / echelon initialization theorems appear in `Papers.arxiv_2607_06397.BivariateEchelon`.

Given a field `k`, a monomial order `m : MonomialOrder σ`, an ideal
`I : Ideal (MvPolynomial σ k)` with finite standard monomial basis
$\mathcal{B} = \mathrm{standardMonomials}(m, I)$, and a linear form $t = \sum_i a_i x_i$:

1. **Krylov Sequence and Minimal Polynomial via Algorithm 2 (Section 3 Step 4 & Section 4.2)**:
   * `krylovReprSeq` defines the sequence $v(t^r) \in k^{\mathcal{B}}$ of coordinate vectors of
     powers of $t$ in the standard monomial basis, satisfying $v(t^0) = v(1)$,
     $v(t^{r+1}) = M_T v(t^r)$, and $v(t^r) = M_T^r v(1)$.
   * `linearFormQuotientAeval` evaluates univariate polynomials $p \in k[T]$ at
     $[t] \in k[x_1, \dots, x_n]/I$, proving $v(p(t)) = \sum_r p_r v(t^r)$ and
     $p(t) \in I \iff \sum_r p_r v(t^r) = 0$.
   * Connecting to `IsIncrementalEchelonDecomp` and Algorithm 2 (`alg2ReducedVec`,
     `alg2RelationCoeffs`), `alg2MinPoly` extracts the monic polynomial of degree $d$ at
     termination, proving it equals `minpoly k (Ideal.Quotient.mk I t)` (`alg2MinPoly_eq_minpoly`).

2. **Bivariate Elimination Ideals via Linear Dependencies (Section 3 Step 5 & Section 4.3)**:
   * `bivarMonomialRepr` defines $v(t^{e_1} x_i^{e_0})$ for $e \in \mathbb{N}^2$ (matching
     $T \prec_{\mathrm{lex}} x_i$), with multiplication-matrix recurrences for $M_{x_i}$ and $M_T$.
   * `bivarSubst`, `bivarKernelIdeal`, and `mem_bivarKernelIdeal_iff` prove that bivariate
     polynomials in $I_T \cap k[T, x_i]$ correspond precisely to linear relations among
     $v(t^{e_1} x_i^{e_0})$.

3. **Amortizing Gaussian Elimination by Echelon Reuse (Section 5.3)**:
   * `alg2CoordPoly` reuses Step 4's $(L^{(d)}, U^{(d)}, \mathrm{pivot})$ on $v(x_i)$ to detect
     shape position (`alg2ReducedVec_quotientReprFinVec_X_eq_zero_iff`) and extract the unique
     $g_i(T)$ with $\deg g_i < d$ and $x_i - g_i(t) \in I$
     (`existsUnique_degree_lt_and_X_sub_aeval_mem`).

## Main declarations

* `krylovReprSeq`, `krylovReprSeq_succ`, `krylovReprSeq_eq_pow_mulVec`,
  `linearFormQuotientAeval`, `quotientReprVec_aeval_linearForm`,
  `linearFormQuotientAeval_eq_zero_iff`
* `quotientReprFinVec`, `krylovReprFinSeq`, `alg2MinPoly`, `degree_alg2MinPoly`,
  `natDegree_alg2MinPoly`, `monic_alg2MinPoly`, `quotientReprFinVec_aeval_alg2MinPoly`,
  `linearFormQuotientAeval_alg2MinPoly_eq_zero`, `aeval_linearForm_alg2MinPoly_mem`,
  `eq_zero_of_degree_lt_of_linearFormQuotientAeval_eq_zero`,
  `linearFormQuotientAeval_ne_zero_of_natDegree_lt`, `alg2MinPoly_eq_minpoly`,
  `le_card_standardMonomials_of_isIncrementalEchelonDecomp`, `one_le_of_alg2ReducedVec_eq_zero`
* `bivarMonomialRepr`, `bivarMonomialRepr_single_one`, `bivarMonomialRepr_single_zero`,
  `bivarMonomialRepr_add_single_zero`, `bivarMonomialRepr_add_single_one`, `bivarSubst`,
  `bivarKernelIdeal`, `quotientReprVec_bivarSubst`, `mem_bivarKernelIdeal_iff`
* `alg2CoordPoly`, `degree_alg2CoordPoly_lt`, `natDegree_alg2CoordPoly_lt`,
  `quotientReprFinVec_X_sub_aeval_alg2CoordPoly`,
  `X_sub_aeval_alg2CoordPoly_mem_of_alg2ReducedVec_eq_zero`,
  `X_zero_sub_aeval_X_one_alg2CoordPoly_mem_bivarKernelIdeal`,
  `alg2ReducedVec_quotientReprFinVec_X_eq_zero_iff`,
  `degree_lt_and_X_sub_aeval_mem_iff_eq_alg2CoordPoly`,
  `existsUnique_degree_lt_and_X_sub_aeval_mem`

## Source correspondence

* Algorithm 1, Step 4 (ll. 174–180, 209) & Section 4.2 (ll. 255–312): `krylovReprSeq`,
  `linearFormQuotientAeval`, `alg2MinPoly`, `alg2MinPoly_eq_minpoly`.
* Algorithm 1, Step 5 (ll. 182–185, 211–212) & Section 4.3 (ll. 319–327): `bivarMonomialRepr`,
  `bivarSubst`, `bivarKernelIdeal`, `mem_bivarKernelIdeal_iff`.
* Section 5.3 ("Amortizing the cost of Gaussian elimination", ll. 389–397): `alg2CoordPoly`,
  `alg2ReducedVec_quotientReprFinVec_X_eq_zero_iff`, `existsUnique_degree_lt_and_X_sub_aeval_mem`.
-/

public section

namespace Papers.arxiv_2607_06397

open scoped Matrix MonomialOrder
open MvPolynomial MonomialOrder Matrix

/-! ### 1. Section 3 Step 4 & Section 4.2: Minimal Polynomial via Incremental Elimination -/

section KrylovAndMinPoly

variable {σ k : Type*} [Field k] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))

/-- The Krylov sequence $v(t^r) : \mathcal{B} \to k$ of quotient coordinate representation vectors
of powers of the linear form $t = \sum_{i} a_i x_i$ in `quotientMonomialBasis m I`. -/
noncomputable def krylovReprSeq [Fintype σ] (a : σ → k) (r : ℕ) :
    m.standardMonomials I → k :=
  quotientReprVec m I ((∑ i : σ, C (a i) * X i) ^ r)

theorem krylovReprSeq_def [Fintype σ] (a : σ → k) (r : ℕ) :
    krylovReprSeq m I a r = quotientReprVec m I ((∑ i : σ, C (a i) * X i) ^ r) := by
  rfl

theorem krylovReprSeq_apply [Fintype σ] (a : σ → k) (r : ℕ) (w : m.standardMonomials I) :
    krylovReprSeq m I a r w = quotientReprVec m I ((∑ i : σ, C (a i) * X i) ^ r) w := by
  rfl

/-- At $r = 0$, the Krylov vector $v(t^0)$ is $v(1)$. -/
@[simp]
theorem krylovReprSeq_zero [Fintype σ] (a : σ → k) :
    krylovReprSeq m I a 0 = quotientReprVec m I 1 := by
  simp [krylovReprSeq]

/-- Matrix-vector recurrence for the Krylov sequence (Algorithm 1 Step 4(a)):
$v(t^{r+1}) = M_T v(t^r)$. -/
theorem krylovReprSeq_succ [Fintype (m.standardMonomials I)]
    [DecidableEq (m.standardMonomials I)] [Fintype σ] (a : σ → k) (r : ℕ) :
    krylovReprSeq m I a (r + 1) =
      (linearFormMulMatrix m I a).mulVec (krylovReprSeq m I a r) := by
  rw [krylovReprSeq_def, krylovReprSeq_def]
  exact quotientReprVec_linearForm_pow_succ m I a r

/-- Closed-form matrix power formula for the Krylov sequence: $v(t^r) = M_T^r v(1)$. -/
theorem krylovReprSeq_eq_pow_mulVec [Fintype (m.standardMonomials I)]
    [DecidableEq (m.standardMonomials I)] [Fintype σ] (a : σ → k) (r : ℕ) :
    krylovReprSeq m I a r =
      (linearFormMulMatrix m I a ^ r).mulVec (quotientReprVec m I 1) := by
  rw [krylovReprSeq_def]
  exact quotientReprVec_linearForm_pow m I a r

variable {m} in
/-- The univariate evaluation algebra homomorphism $k[T] \to k[x_1, \dots, x_n]/I$ sending $T$ to
the residue class $[t]$ of the linear form $t = \sum_{i} a_i x_i$. -/
noncomputable def linearFormQuotientAeval [Fintype σ] (a : σ → k) :
    Polynomial k →ₐ[k] (MvPolynomial σ k ⧸ I) :=
  Polynomial.aeval (Ideal.Quotient.mk I (∑ i : σ, C (a i) * X i))

variable {m} in
theorem linearFormQuotientAeval_def [Fintype σ] (a : σ → k) :
    linearFormQuotientAeval I a =
      Polynomial.aeval (Ideal.Quotient.mk I (∑ i : σ, C (a i) * X i)) := by
  rfl

variable {m} in
/-- Evaluating `p : Polynomial k` in the quotient algebra via `linearFormQuotientAeval I a` equals
the quotient residue class of `Polynomial.aeval (∑ i, C (a i) * X i) p`. -/
theorem linearFormQuotientAeval_eq_mk_aeval [Fintype σ] (a : σ → k) (p : Polynomial k) :
    linearFormQuotientAeval I a p =
      Ideal.Quotient.mk I (Polynomial.aeval (∑ i : σ, C (a i) * X i) p) := by
  have h := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k I)
    (∑ i : σ, C (a i) * X i) p
  simpa [linearFormQuotientAeval, Ideal.Quotient.mkₐ_eq_mk] using h

variable {m} in
/-- A univariate polynomial `p : Polynomial k` lies in the kernel of `linearFormQuotientAeval I a`
if and only if `p(t) ∈ I`. -/
theorem linearFormQuotientAeval_eq_zero_iff_mem [Fintype σ] (a : σ → k) (p : Polynomial k) :
    linearFormQuotientAeval I a p = 0 ↔
      Polynomial.aeval (∑ i : σ, C (a i) * X i) p ∈ I := by
  rw [linearFormQuotientAeval_eq_mk_aeval, Ideal.Quotient.eq_zero_iff_mem]

/-- **Fundamental linear-algebra bridge for Step 4**: for any univariate polynomial
`p : Polynomial k`, the coordinate vector $v(p(t))$ in the standard monomial basis is
$\sum_{r \in \mathrm{supp}(p)} p_r v(t^r)$. -/
theorem quotientReprVec_aeval_linearForm [Fintype σ] (a : σ → k) (p : Polynomial k) :
    quotientReprVec m I (Polynomial.aeval (∑ i : σ, C (a i) * X i) p) =
      ∑ r ∈ p.support, p.coeff r • krylovReprSeq m I a r := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum, quotientReprVec_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
    smul_mul_assoc, one_mul, quotientReprVec_smul, krylovReprSeq]

/-- Substituting $t = \sum_i a_i x_i$ into `p : Polynomial k` yields an element of `I` if and only
if $\sum_{r \in \mathrm{supp}(p)} p_r v(t^r) = 0$. -/
theorem aeval_linearForm_mem_iff_sum_krylovReprSeq_eq_zero [Fintype σ] (a : σ → k)
    (p : Polynomial k) :
    Polynomial.aeval (∑ i : σ, C (a i) * X i) p ∈ I ↔
      ∑ r ∈ p.support, p.coeff r • krylovReprSeq m I a r = 0 := by
  rw [← quotientReprVec_eq_zero_iff (m := m) (I := I), quotientReprVec_aeval_linearForm]

/-- A univariate polynomial `p : Polynomial k` annihilates $[t] \in k[x_1, \dots, x_n]/I$ if and
only if its coefficients form a linear relation $\sum_{r \in \mathrm{supp}(p)} p_r v(t^r) = 0$. -/
theorem linearFormQuotientAeval_eq_zero_iff [Fintype σ] (a : σ → k) (p : Polynomial k) :
    linearFormQuotientAeval I a p = 0 ↔
      ∑ r ∈ p.support, p.coeff r • krylovReprSeq m I a r = 0 := by
  rw [linearFormQuotientAeval_eq_zero_iff_mem,
    aeval_linearForm_mem_iff_sum_krylovReprSeq_eq_zero]

/-! #### Connection to Algorithm 2 (`IncrementalEchelon.lean`) -/

/-- The coordinate vector $v(p) \in k^D$ (`Fin D → k`) of `p : MvPolynomial σ k` with respect to an
enumeration `e : Fin D ≃ m.standardMonomials I` of the standard monomial basis $\mathcal{B}$. -/
noncomputable def quotientReprFinVec {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (p : MvPolynomial σ k) : Fin D → k :=
  fun j ↦ quotientReprVec m I p (e j)

theorem quotientReprFinVec_def {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (p : MvPolynomial σ k) :
    quotientReprFinVec m I e p = fun j ↦ quotientReprVec m I p (e j) := by
  rfl

theorem quotientReprFinVec_apply {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (p : MvPolynomial σ k) (j : Fin D) :
    quotientReprFinVec m I e p j = quotientReprVec m I p (e j) := by
  rfl

@[simp]
theorem quotientReprFinVec_zero {D : ℕ} (e : Fin D ≃ m.standardMonomials I) :
    quotientReprFinVec m I e 0 = 0 := by
  ext j; simp [quotientReprFinVec]

@[simp]
theorem quotientReprFinVec_add {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (p q : MvPolynomial σ k) :
    quotientReprFinVec m I e (p + q) =
      quotientReprFinVec m I e p + quotientReprFinVec m I e q := by
  ext j; simp [quotientReprFinVec]

@[simp]
theorem quotientReprFinVec_sub {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (p q : MvPolynomial σ k) :
    quotientReprFinVec m I e (p - q) =
      quotientReprFinVec m I e p - quotientReprFinVec m I e q := by
  ext j; simp [quotientReprFinVec]

@[simp]
theorem quotientReprFinVec_neg {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (p : MvPolynomial σ k) :
    quotientReprFinVec m I e (-p) = -quotientReprFinVec m I e p := by
  ext j; simp [quotientReprFinVec]

@[simp]
theorem quotientReprFinVec_smul {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (c : k) (p : MvPolynomial σ k) :
    quotientReprFinVec m I e (c • p) = c • quotientReprFinVec m I e p := by
  ext j; simp [quotientReprFinVec]

theorem quotientReprFinVec_sum {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k) :
    quotientReprFinVec m I e (∑ r ∈ s, f r) =
      ∑ r ∈ s, quotientReprFinVec m I e (f r) := by
  ext j; simp [quotientReprFinVec]

@[simp, grind =]
theorem quotientReprFinVec_eq_zero_iff {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    {p : MvPolynomial σ k} :
    quotientReprFinVec m I e p = 0 ↔ p ∈ I := by
  rw [← quotientReprVec_eq_zero_iff (m := m) (I := I)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext w; simpa [quotientReprFinVec] using congrFun h (e.symm w)
  · ext j; exact congrFun h (e j)

/-- The Krylov sequence $v(t^r) \in k^D$ (`Fin D → k`) indexed by `Fin D` via `e`, matching the
input format `ℕ → (Fin D → k)` of `IsIncrementalEchelonDecomp`. -/
noncomputable def krylovReprFinSeq {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    [Fintype σ] (a : σ → k) (r : ℕ) : Fin D → k :=
  quotientReprFinVec m I e ((∑ i : σ, C (a i) * X i) ^ r)

theorem krylovReprFinSeq_def {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    [Fintype σ] (a : σ → k) (r : ℕ) :
    krylovReprFinSeq m I e a r =
      quotientReprFinVec m I e ((∑ i : σ, C (a i) * X i) ^ r) := by
  rfl

theorem krylovReprFinSeq_apply {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    [Fintype σ] (a : σ → k) (r : ℕ) (j : Fin D) :
    krylovReprFinSeq m I e a r j = krylovReprSeq m I a r (e j) := by
  rfl

/-- The candidate minimal polynomial $f(T) = T^d + \sum_{j < d} c_j T^j \in k[T]$ produced by
Step 3 of Algorithm 2 (and Step 4(b) of Algorithm 1) when reducing $v(t^d)$ against
$(L^{(d)}, U^{(d)}, \mathrm{pivot})$. -/
noncomputable def alg2MinPoly {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) : Polynomial k :=
  Polynomial.C 1 * Polynomial.X ^ d +
    ∑ j : Fin d,
      Polynomial.C (alg2RelationCoeffs L U pivot (krylovReprFinSeq m I e a d) j) *
        Polynomial.X ^ (j : ℕ)

theorem alg2MinPoly_def {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) :
    alg2MinPoly m I e L U pivot a =
      Polynomial.C 1 * Polynomial.X ^ d +
        ∑ j : Fin d,
          Polynomial.C (alg2RelationCoeffs L U pivot (krylovReprFinSeq m I e a d) j) *
            Polynomial.X ^ (j : ℕ) := by
  rfl

private theorem degree_sum_fin_C_mul_X_pow_lt {d : ℕ} (c : Fin d → k) :
    (∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).degree < (d : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun j _ ↦ ?_
  exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (c j))
    (WithBot.coe_lt_coe.2 j.2)

/-- The polynomial `alg2MinPoly` has degree `d`. -/
@[simp]
theorem degree_alg2MinPoly {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) :
    (alg2MinPoly m I e L U pivot a).degree = d := by
  rw [alg2MinPoly, map_one, one_mul,
    Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact degree_sum_fin_C_mul_X_pow_lt _

/-- The polynomial `alg2MinPoly` has `natDegree` equal to `d`. -/
@[simp]
theorem natDegree_alg2MinPoly {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) :
    (alg2MinPoly m I e L U pivot a).natDegree = d :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_alg2MinPoly m I e L U pivot a)

/-- The polynomial `alg2MinPoly` is monic. -/
theorem monic_alg2MinPoly {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) :
    (alg2MinPoly m I e L U pivot a).Monic := by
  rw [Polynomial.Monic.def, alg2MinPoly, map_one, one_mul, add_comm,
    Polynomial.leadingCoeff_add_of_degree_lt, (Polynomial.monic_X_pow d).leadingCoeff]
  rw [Polynomial.degree_X_pow]
  exact degree_sum_fin_C_mul_X_pow_lt _

/-- Evaluating `alg2MinPoly m I e L U pivot a` at the linear form $t = \sum_i a_i x_i$ produces
the reduced vector `alg2ReducedVec U pivot (krylovReprFinSeq m I e a d)` whenever
`L * prefixRowMatrix (krylovReprFinSeq m I e a) d = U`. -/
theorem quotientReprFinVec_aeval_alg2MinPoly {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k)
    (hLU : L * prefixRowMatrix (krylovReprFinSeq m I e a) d = U) :
    quotientReprFinVec m I e
        (Polynomial.aeval (∑ i : σ, C (a i) * X i) (alg2MinPoly m I e L U pivot a)) =
      alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) := by
  rw [alg2MinPoly, map_add, map_mul, Polynomial.aeval_C, map_one, one_mul, map_pow,
    Polynomial.aeval_X, map_sum, quotientReprFinVec_add, quotientReprFinVec_sum,
    alg2ReducedVec_eq_sum_add hLU pivot (krylovReprFinSeq m I e a d), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
    smul_mul_assoc, one_mul, quotientReprFinVec_smul]
  rfl

/-- **Algorithm 2 Minimal Polynomial Correctness (Part 1 — Annihilation)**: if
`hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot` and Algorithm 2
reduces $v(t^d)$ to zero (`hZero`), then `alg2MinPoly m I e L U pivot a` annihilates $[t]$ in
`MvPolynomial σ k ⧸ I`. -/
theorem linearFormQuotientAeval_alg2MinPoly_eq_zero {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hZero : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0) :
    linearFormQuotientAeval I a (alg2MinPoly m I e L U pivot a) = 0 := by
  rw [linearFormQuotientAeval_eq_zero_iff_mem, ← quotientReprFinVec_eq_zero_iff m I e,
    quotientReprFinVec_aeval_alg2MinPoly m I e pivot a hDecomp.mul_prefixRowMatrix, hZero]

/-- Under the hypotheses of `linearFormQuotientAeval_alg2MinPoly_eq_zero`, evaluating
`alg2MinPoly m I e L U pivot a` at $t = \sum_i a_i x_i$ yields an element of `I`. -/
theorem aeval_linearForm_alg2MinPoly_mem {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hZero : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0) :
    Polynomial.aeval (∑ i : σ, C (a i) * X i) (alg2MinPoly m I e L U pivot a) ∈ I :=
  (linearFormQuotientAeval_eq_zero_iff_mem I a _).1
    (linearFormQuotientAeval_alg2MinPoly_eq_zero m I e hDecomp hZero)

private theorem eq_sum_fin_of_degree_lt {d : ℕ} {p : Polynomial k}
    (hp : p.degree < (d : WithBot ℕ)) :
    p = ∑ j : Fin d, Polynomial.C (p.coeff j.1) * Polynomial.X ^ (j : ℕ) := by
  ext r
  change p.coeff r =
    Polynomial.lcoeff k r (∑ j : Fin d, Polynomial.C (p.coeff j.1) * Polynomial.X ^ (j : ℕ))
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hr : r < d
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro j _ hj
      have hne : r ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · have hnot_supp : r ∉ p.support := fun hmem ↦
      hr (WithBot.coe_lt_coe.1 (lt_of_le_of_lt (Polynomial.le_degree_of_mem_supp r hmem) hp))
    rw [Polynomial.notMem_support_iff.1 hnot_supp, eq_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : r ≠ j.1 := by omega
    simp [hne]

/-- **Algorithm 2 Minimal Polynomial Correctness (Part 2 — Minimality of Degree)**: under
`IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot`, any polynomial `p` of degree
`< d` satisfying `linearFormQuotientAeval I a p = 0` is zero. -/
theorem eq_zero_of_degree_lt_of_linearFormQuotientAeval_eq_zero {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    {p : Polynomial k} (hp : p.degree < (d : WithBot ℕ))
    (heval : linearFormQuotientAeval I a p = 0) :
    p = 0 := by
  have hp_sum : p = ∑ j : Fin d, Polynomial.C (p.coeff j.1) * Polynomial.X ^ (j : ℕ) :=
    eq_sum_fin_of_degree_lt hp
  have hvec : ∑ j : Fin d, p.coeff j.1 • krylovReprFinSeq m I e a j.1 = 0 := by
    have hmem : Polynomial.aeval (∑ i : σ, C (a i) * X i) p ∈ I :=
      (linearFormQuotientAeval_eq_zero_iff_mem I a p).1 heval
    have h0 : quotientReprFinVec m I e (Polynomial.aeval (∑ i : σ, C (a i) * X i) p) = 0 :=
      (quotientReprFinVec_eq_zero_iff m I e).2 hmem
    rw [hp_sum, map_sum, quotientReprFinVec_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
      smul_mul_assoc, one_mul, quotientReprFinVec_smul, ← krylovReprFinSeq_def]
  have hcoeff : ∀ j : Fin d, p.coeff j.1 = 0 :=
    Fintype.linearIndependent_iff.mp hDecomp.linearIndependent_prefix
      (fun j : Fin d ↦ p.coeff j.1) hvec
  rw [hp_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [hcoeff j]

/-- Equivalent `natDegree` form of degree minimality: under
`IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot`, no nonzero polynomial
`p : Polynomial k` with `p.natDegree < d` satisfies `linearFormQuotientAeval I a p = 0`. -/
theorem linearFormQuotientAeval_ne_zero_of_natDegree_lt {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    {p : Polynomial k} (hp0 : p ≠ 0) (hp : p.natDegree < d) :
    linearFormQuotientAeval I a p ≠ 0 := by
  intro heval
  have hdeg : p.degree < (d : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp0]
    exact WithBot.coe_lt_coe.2 hp
  exact hp0 (eq_zero_of_degree_lt_of_linearFormQuotientAeval_eq_zero m I e hDecomp hdeg heval)

/-- **Algorithm 2 Minimal Polynomial Correctness (Part 3 — Equality with `minpoly`)**: when
`hDecomp` and `hZero : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0` hold,
`alg2MinPoly m I e L U pivot a` equals `minpoly k (Ideal.Quotient.mk I t)`. -/
theorem alg2MinPoly_eq_minpoly {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hZero : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0) :
    alg2MinPoly m I e L U pivot a =
      minpoly k (Ideal.Quotient.mk I (∑ i : σ, C (a i) * X i)) := by
  refine minpoly.unique k (Ideal.Quotient.mk I (∑ i : σ, C (a i) * X i))
    (monic_alg2MinPoly m I e L U pivot a)
    (linearFormQuotientAeval_alg2MinPoly_eq_zero m I e hDecomp hZero) ?_
  intro q hq heval
  rw [degree_alg2MinPoly m I e L U pivot a]
  by_contra! hlt
  exact hq.ne_zero
    (eq_zero_of_degree_lt_of_linearFormQuotientAeval_eq_zero m I e hDecomp hlt heval)

/-- **Algorithm 2 Minimal Polynomial Correctness (Part 4a — Dimension Upper Bound)**: under
`IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot`, `d` is at most
`Fintype.card (m.standardMonomials I)`. -/
theorem le_card_standardMonomials_of_isIncrementalEchelonDecomp {d D : ℕ}
    [Fintype (m.standardMonomials I)]
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot) :
    d ≤ Fintype.card (m.standardMonomials I) := by
  have hcard : Fintype.card (m.standardMonomials I) = D := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [hcard]
  exact hDecomp.isMonicPivotEchelon.le_dim

/-- **Algorithm 2 Minimal Polynomial Correctness (Part 4b — Positivity in Nontrivial Quotients)**:
when `MvPolynomial σ k ⧸ I` is nontrivial and Algorithm 2 terminates at step `d` with
`hZero : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0`, we have `1 ≤ d`. -/
theorem one_le_of_alg2ReducedVec_eq_zero [Nontrivial (MvPolynomial σ k ⧸ I)] {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hZero : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0) :
    1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  have hmin : alg2MinPoly m I e L U pivot a = 1 := by simp [alg2MinPoly]
  have heval := linearFormQuotientAeval_alg2MinPoly_eq_zero m I e hDecomp hZero
  rw [hmin, map_one] at heval
  exact one_ne_zero heval

end KrylovAndMinPoly

/-! ### 2. Section 3 Step 5 & Section 4.3: Bivariate Elimination Ideals -/

section BivariateElimination

variable {σ k : Type*} [Field k] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))

/-- The bivariate monomial representation vector array $v(t^{e_1} x_i^{e_0}) : \mathcal{B} \to k$
for $e \in \mathbb{N}^2$ (`Fin 2 →₀ ℕ`), where coordinate `0` is the exponent of $x_i$ and
coordinate `1` is the exponent of $T$, matching $T \prec_{\mathrm{lex}} x_i$ in Section 4.3. -/
noncomputable def bivarMonomialRepr [Fintype σ] (a : σ → k) (i : σ) (e : Fin 2 →₀ ℕ) :
    m.standardMonomials I → k :=
  quotientReprVec m I ((∑ j : σ, C (a j) * X j) ^ (e 1) * X i ^ (e 0))

theorem bivarMonomialRepr_def [Fintype σ] (a : σ → k) (i : σ) (e : Fin 2 →₀ ℕ) :
    bivarMonomialRepr m I a i e =
      quotientReprVec m I ((∑ j : σ, C (a j) * X j) ^ (e 1) * X i ^ (e 0)) := by
  rfl

theorem bivarMonomialRepr_apply [Fintype σ] (a : σ → k) (i : σ) (e : Fin 2 →₀ ℕ)
    (w : m.standardMonomials I) :
    bivarMonomialRepr m I a i e w =
      quotientReprVec m I ((∑ j : σ, C (a j) * X j) ^ (e 1) * X i ^ (e 0)) w := by
  rfl

@[simp]
theorem bivarMonomialRepr_zero [Fintype σ] (a : σ → k) (i : σ) :
    bivarMonomialRepr m I a i 0 = quotientReprVec m I 1 := by
  simp [bivarMonomialRepr]

/-- On pure powers of $T$ (`Finsupp.single 1 r`), `bivarMonomialRepr m I a i` coincides with
`krylovReprSeq m I a r`. -/
@[simp]
theorem bivarMonomialRepr_single_one [Fintype σ] (a : σ → k) (i : σ) (r : ℕ) :
    bivarMonomialRepr m I a i (Finsupp.single 1 r) = krylovReprSeq m I a r := by
  have h0 : (Finsupp.single (1 : Fin 2) r) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  rw [bivarMonomialRepr, Finsupp.single_eq_same, h0, pow_zero, mul_one, krylovReprSeq]

/-- On pure powers of $x_i$ (`Finsupp.single 0 r`), `bivarMonomialRepr m I a i` equals
`quotientReprVec m I (X i ^ r)`. -/
@[simp]
theorem bivarMonomialRepr_single_zero [Fintype σ] (a : σ → k) (i : σ) (r : ℕ) :
    bivarMonomialRepr m I a i (Finsupp.single 0 r) = quotientReprVec m I (X i ^ r) := by
  have h1 : (Finsupp.single (0 : Fin 2) r) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
  rw [bivarMonomialRepr, Finsupp.single_eq_same, h1, pow_zero, one_mul]

/-- Advancing the $x_i$-exponent by $1$ multiplies by $M_{x_i}$:
$v(t^{e_1} x_i^{e_0 + 1}) = M_{x_i} v(t^{e_1} x_i^{e_0})$. -/
theorem bivarMonomialRepr_add_single_zero [Fintype (m.standardMonomials I)]
    [DecidableEq (m.standardMonomials I)] [Fintype σ] (a : σ → k) (i : σ) (e : Fin 2 →₀ ℕ) :
    bivarMonomialRepr m I a i (e + Finsupp.single 0 1) =
      (varMulMatrix m I i).mulVec (bivarMonomialRepr m I a i e) := by
  have h1 : (Finsupp.single (0 : Fin 2) 1) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
  rw [bivarMonomialRepr, bivarMonomialRepr, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_same, h1, add_zero, varMulMatrix_mulVec_quotientReprVec, pow_succ]
  congr 1
  ring

/-- Advancing the $T$-exponent by $1$ multiplies by $M_T$:
$v(t^{e_1 + 1} x_i^{e_0}) = M_T v(t^{e_1} x_i^{e_0})$. -/
theorem bivarMonomialRepr_add_single_one [Fintype (m.standardMonomials I)]
    [DecidableEq (m.standardMonomials I)] [Fintype σ] (a : σ → k) (i : σ) (e : Fin 2 →₀ ℕ) :
    bivarMonomialRepr m I a i (e + Finsupp.single 1 1) =
      (linearFormMulMatrix m I a).mulVec (bivarMonomialRepr m I a i e) := by
  have h0 : (Finsupp.single (1 : Fin 2) 1) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  rw [bivarMonomialRepr, bivarMonomialRepr, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_same, h0, add_zero, linearFormMulMatrix_def,
    quotientMulMatrix_mulVec_quotientReprVec, pow_succ']
  congr 1
  ring

variable {m I} in
/-- The bivariate substitution homomorphism $k[x_i, T] \to k[x_1, \dots, x_n]$ sending `X 0` to
$x_i$ and `X 1` to $t = \sum_j a_j x_j$ (so under `MonomialOrder.lex`, `X 1 < X 0`, i.e.,
$T \prec_{\mathrm{lex}} x_i$). -/
noncomputable def bivarSubst [Fintype σ] (a : σ → k) (i : σ) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval ![X i, ∑ j : σ, C (a j) * X j]

variable {m I} in
theorem bivarSubst_def [Fintype σ] (a : σ → k) (i : σ) :
    bivarSubst a i = MvPolynomial.aeval ![X i, ∑ j : σ, C (a j) * X j] := by
  rfl

variable {m I} in
@[simp]
theorem bivarSubst_X_zero [Fintype σ] (a : σ → k) (i : σ) :
    bivarSubst a i (X 0) = X i := by
  simp [bivarSubst]

variable {m I} in
@[simp]
theorem bivarSubst_X_one [Fintype σ] (a : σ → k) (i : σ) :
    bivarSubst a i (X 1) = ∑ j : σ, C (a j) * X j := by
  simp [bivarSubst]

variable {m I} in
/-- Action of `bivarSubst a i` on a bivariate monomial `monomial e c`. -/
theorem bivarSubst_monomial [Fintype σ] (a : σ → k) (i : σ) (e : Fin 2 →₀ ℕ) (c : k) :
    bivarSubst a i (monomial e c) =
      c • ((∑ j : σ, C (a j) * X j) ^ (e 1) * X i ^ (e 0)) := by
  rw [bivarSubst, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp [mul_comm]

variable {m} in
/-- The bivariate elimination kernel ideal $I_T \cap k[T, x_i] \subseteq k[x_i, T]$, defined as
the preimage of $I \subseteq k[x_1, \dots, x_n]$ under `bivarSubst a i`. -/
noncomputable def bivarKernelIdeal [Fintype σ] (a : σ → k) (i : σ) :
    Ideal (MvPolynomial (Fin 2) k) :=
  I.comap (bivarSubst a i).toRingHom

variable {m} in
theorem bivarKernelIdeal_def [Fintype σ] (a : σ → k) (i : σ) :
    bivarKernelIdeal I a i = I.comap (bivarSubst a i).toRingHom := by
  rfl

variable {m} in
@[simp, grind =]
theorem mem_bivarKernelIdeal_iff_bivarSubst_mem [Fintype σ] (a : σ → k) (i : σ)
    {P : MvPolynomial (Fin 2) k} :
    P ∈ bivarKernelIdeal I a i ↔ bivarSubst a i P ∈ I :=
  Iff.rfl

/-- **Fundamental bivariate linear-dependence bridge (Section 4.3)**: for any bivariate polynomial
`P : MvPolynomial (Fin 2) k`, the coordinate vector of `bivarSubst a i P` expands as
$\sum_{e \in \mathrm{supp}(P)} P_e v(t^{e_1} x_i^{e_0})$. -/
theorem quotientReprVec_bivarSubst [Fintype σ] (a : σ → k) (i : σ)
    (P : MvPolynomial (Fin 2) k) :
    quotientReprVec m I (bivarSubst a i P) =
      ∑ e ∈ P.support, P.coeff e • bivarMonomialRepr m I a i e := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, quotientReprVec_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [bivarSubst_monomial, quotientReprVec_smul, bivarMonomialRepr]

/-- **Bivariate elimination ideal membership via linear dependencies (Section 4.3)**: `P` belongs
to `bivarKernelIdeal I a i` ($I_T \cap k[T, x_i]$) if and only if
$\sum_{e \in \mathrm{supp}(P)} P_e v(t^{e_1} x_i^{e_0}) = 0$. -/
theorem mem_bivarKernelIdeal_iff [Fintype σ] (a : σ → k) (i : σ)
    (P : MvPolynomial (Fin 2) k) :
    P ∈ bivarKernelIdeal I a i ↔
      ∑ e ∈ P.support, P.coeff e • bivarMonomialRepr m I a i e = 0 := by
  rw [mem_bivarKernelIdeal_iff_bivarSubst_mem, ← quotientReprVec_eq_zero_iff (m := m) (I := I),
    quotientReprVec_bivarSubst]

end BivariateElimination

/-! ### 3. Section 5.3: Amortizing Gaussian Elimination by Echelon Reuse -/

section EchelonReuse

variable {σ k : Type*} [Field k] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))

/-- The candidate univariate coordinate polynomial $g_i(T) = -\sum_{j < d} c_j T^j \in k[T]$
obtained in Section 5.3 by reusing $(L^{(d)}, U^{(d)}, \mathrm{pivot})$ of
$[v(1), v(t), \dots, v(t^{d-1})]^T$ to reduce $v(x_i)$. -/
noncomputable def alg2CoordPoly {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) (i : σ) : Polynomial k :=
  - ∑ j : Fin d,
      Polynomial.C (alg2RelationCoeffs L U pivot (quotientReprFinVec m I e (X i)) j) *
        Polynomial.X ^ (j : ℕ)

theorem alg2CoordPoly_def {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) (i : σ) :
    alg2CoordPoly m I e L U pivot i =
      - ∑ j : Fin d,
          Polynomial.C (alg2RelationCoeffs L U pivot (quotientReprFinVec m I e (X i)) j) *
            Polynomial.X ^ (j : ℕ) := by
  rfl

/-- **Echelon-Reuse Coordinate Extraction (Part 1a — Degree Bound)**: `alg2CoordPoly` has degree
strictly less than `d`. -/
theorem degree_alg2CoordPoly_lt {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) (i : σ) :
    (alg2CoordPoly m I e L U pivot i).degree < (d : WithBot ℕ) := by
  rw [alg2CoordPoly, Polynomial.degree_neg]
  exact degree_sum_fin_C_mul_X_pow_lt _

/-- **Echelon-Reuse Coordinate Extraction (Part 1b — `natDegree` Bound)**: when `0 < d`,
`alg2CoordPoly` has `natDegree < d`. -/
theorem natDegree_alg2CoordPoly_lt {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) (i : σ) (hd : 0 < d) :
    (alg2CoordPoly m I e L U pivot i).natDegree < d := by
  have hdeg := degree_alg2CoordPoly_lt m I e L U pivot i
  by_cases hp0 : alg2CoordPoly m I e L U pivot i = 0
  · rw [hp0, Polynomial.natDegree_zero]
    exact hd
  · rw [Polynomial.degree_eq_natDegree hp0] at hdeg
    exact WithBot.coe_lt_coe.1 hdeg

/-- **Echelon-Reuse Reduction Identity**: whenever
`hLU : L * prefixRowMatrix (krylovReprFinSeq m I e a) d = U`, the coordinate vector of
$x_i - g_i(t)$ for $g_i = \mathrm{alg2CoordPoly}$ equals
`alg2ReducedVec U pivot (quotientReprFinVec m I e (X i))`. -/
theorem quotientReprFinVec_X_sub_aeval_alg2CoordPoly {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) (i : σ)
    (hLU : L * prefixRowMatrix (krylovReprFinSeq m I e a) d = U) :
    quotientReprFinVec m I e
        (X i - Polynomial.aeval (∑ j : σ, C (a j) * X j)
          (alg2CoordPoly m I e L U pivot i)) =
      alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) := by
  rw [alg2CoordPoly, map_neg, sub_neg_eq_add, map_sum, quotientReprFinVec_add,
    quotientReprFinVec_sum,
    alg2ReducedVec_eq_sum_add hLU pivot (quotientReprFinVec m I e (X i)), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
    smul_mul_assoc, one_mul, quotientReprFinVec_smul]
  rfl

/-- When reducing $v(x_i)$ against $(L^{(d)}, U^{(d)}, \mathrm{pivot})$ yields zero,
$x_i - g_i(t) \in I$ for $g_i = \mathrm{alg2CoordPoly}$. -/
theorem X_sub_aeval_alg2CoordPoly_mem_of_alg2ReducedVec_eq_zero {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k} {i : σ}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hZero : alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0) :
    X i - Polynomial.aeval (∑ j : σ, C (a j) * X j)
      (alg2CoordPoly m I e L U pivot i) ∈ I := by
  rw [← quotientReprFinVec_eq_zero_iff m I e,
    quotientReprFinVec_X_sub_aeval_alg2CoordPoly m I e pivot a i hDecomp.mul_prefixRowMatrix,
    hZero]

/-- Equivalently, when reducing $v(x_i)$ against $(L^{(d)}, U^{(d)}, \mathrm{pivot})$ yields zero,
the monic linear relation $x_i - g_i(T)$ belongs to `bivarKernelIdeal I a i`. -/
theorem X_zero_sub_aeval_X_one_alg2CoordPoly_mem_bivarKernelIdeal {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k} {i : σ}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hZero : alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0) :
    X 0 - Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k)
      (alg2CoordPoly m I e L U pivot i) ∈ bivarKernelIdeal I a i := by
  rw [mem_bivarKernelIdeal_iff_bivarSubst_mem, map_sub, bivarSubst_X_zero]
  have haeval :
      bivarSubst a i (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k)
        (alg2CoordPoly m I e L U pivot i)) =
      Polynomial.aeval (∑ j : σ, C (a j) * X j) (alg2CoordPoly m I e L U pivot i) := by
    rw [← Polynomial.aeval_algHom_apply, bivarSubst_X_one]
  rw [haeval]
  exact X_sub_aeval_alg2CoordPoly_mem_of_alg2ReducedVec_eq_zero m I e hDecomp hZero

/-- **Section 5.3 Echelon-Reuse Shape Detection Theorem (Part 2)**: given `hDecomp`, reducing
$v(x_i)$ against $(U^{(d)}, \mathrm{pivot})$ produces zero if and only if there exists
$g_i \in k[T]$ of degree $< d$ such that $x_i - g_i(t) \in I$. -/
theorem alg2ReducedVec_quotientReprFinVec_X_eq_zero_iff {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k} (i : σ)
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot) :
    alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0 ↔
      ∃ g_i : Polynomial k,
        g_i.degree < (d : WithBot ℕ) ∧
          X i - Polynomial.aeval (∑ j : σ, C (a j) * X j) g_i ∈ I := by
  constructor
  · intro hZero
    exact ⟨alg2CoordPoly m I e L U pivot i,
      degree_alg2CoordPoly_lt m I e L U pivot i,
      X_sub_aeval_alg2CoordPoly_mem_of_alg2ReducedVec_eq_zero m I e hDecomp hZero⟩
  · rintro ⟨g_i, hdeg, hmem⟩
    rw [hDecomp.alg2ReducedVec_eq_zero_iff_mem_span]
    have hgi_sum : g_i = ∑ j : Fin d, Polynomial.C (g_i.coeff j.1) * Polynomial.X ^ (j : ℕ) :=
      eq_sum_fin_of_degree_lt hdeg
    have hvec_eq :
        quotientReprFinVec m I e (X i) =
          quotientReprFinVec m I e (Polynomial.aeval (∑ j : σ, C (a j) * X j) g_i) := by
      rw [← sub_eq_zero, ← quotientReprFinVec_sub, quotientReprFinVec_eq_zero_iff]
      exact hmem
    rw [hvec_eq, hgi_sum, map_sum, quotientReprFinVec_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
      smul_mul_assoc, one_mul, quotientReprFinVec_smul, ← krylovReprFinSeq_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Section 5.3 Echelon-Reuse Coordinate Extraction Theorem (Part 3a — Uniqueness)**: when
`hDecomp` and `hZero` hold, `g_i` satisfies `g_i.degree < d` and `X i - g_i(t) ∈ I` if and only
if `g_i = alg2CoordPoly m I e L U pivot i`. -/
theorem degree_lt_and_X_sub_aeval_mem_iff_eq_alg2CoordPoly {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k} {i : σ}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hZero : alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0)
    (g_i : Polynomial k) :
    (g_i.degree < (d : WithBot ℕ) ∧
        X i - Polynomial.aeval (∑ j : σ, C (a j) * X j) g_i ∈ I) ↔
      g_i = alg2CoordPoly m I e L U pivot i := by
  constructor
  · rintro ⟨hdeg, hmem⟩
    have hcoord_mem :=
      X_sub_aeval_alg2CoordPoly_mem_of_alg2ReducedVec_eq_zero m I e hDecomp hZero
    have hdiff_mem :
        Polynomial.aeval (∑ j : σ, C (a j) * X j)
          (g_i - alg2CoordPoly m I e L U pivot i) ∈ I := by
      have hsub := I.sub_mem hcoord_mem hmem
      have heq :
          (X i - Polynomial.aeval (∑ j : σ, C (a j) * X j) (alg2CoordPoly m I e L U pivot i)) -
            (X i - Polynomial.aeval (∑ j : σ, C (a j) * X j) g_i) =
          Polynomial.aeval (∑ j : σ, C (a j) * X j)
            (g_i - alg2CoordPoly m I e L U pivot i) := by
        rw [map_sub]
        ring
      rwa [heq] at hsub
    have hdiff_deg :
        (g_i - alg2CoordPoly m I e L U pivot i).degree < (d : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt hdeg (degree_alg2CoordPoly_lt m I e L U pivot i))
    have hdiff_eval :
        linearFormQuotientAeval I a (g_i - alg2CoordPoly m I e L U pivot i) = 0 :=
      (linearFormQuotientAeval_eq_zero_iff_mem I a _).2 hdiff_mem
    exact sub_eq_zero.1
      (eq_zero_of_degree_lt_of_linearFormQuotientAeval_eq_zero m I e hDecomp hdiff_deg hdiff_eval)
  · rintro rfl
    exact ⟨degree_alg2CoordPoly_lt m I e L U pivot i,
      X_sub_aeval_alg2CoordPoly_mem_of_alg2ReducedVec_eq_zero m I e hDecomp hZero⟩

/-- **Section 5.3 Echelon-Reuse Coordinate Extraction Theorem (Part 3b — Unique Existence)**: when
`hDecomp` and `hZero` hold, there exists a unique polynomial `g_i : Polynomial k` of degree `< d`
such that `X i - g_i(t) ∈ I`. -/
theorem existsUnique_degree_lt_and_X_sub_aeval_mem {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k} {i : σ}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hZero : alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0) :
    ∃! g_i : Polynomial k,
      g_i.degree < (d : WithBot ℕ) ∧
        X i - Polynomial.aeval (∑ j : σ, C (a j) * X j) g_i ∈ I :=
  ⟨alg2CoordPoly m I e L U pivot i,
    ⟨degree_alg2CoordPoly_lt m I e L U pivot i,
      X_sub_aeval_alg2CoordPoly_mem_of_alg2ReducedVec_eq_zero m I e hDecomp hZero⟩,
    fun g_i hg ↦
      (degree_lt_and_X_sub_aeval_mem_iff_eq_alg2CoordPoly m I e hDecomp hZero g_i).1 hg⟩

end EchelonReuse

end Papers.arxiv_2607_06397
