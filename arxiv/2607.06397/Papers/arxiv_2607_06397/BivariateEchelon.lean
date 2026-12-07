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

public import Papers.arxiv_2607_06397.MinPolyAndBivariate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bivariate Lex Gröbner Criterion, Echelon Initialization Reuse, and Concrete Instances

This module formalizes Section 4.3 (lines 319–329) of Demin and
Rouillier, *Fast Rational Univariate Representation via Gaussian Elimination*
(`arXiv:2607.06397v2`), together with concrete instantiations of Algorithm 2, echelon reuse, and
bivariate Gröbner reduction on `shapeExampleIdeal` and `nilpotentIdeal1`, proved under standard
Lean axioms. All declarations live in `Papers.arxiv_2607_06397`.

1. **Concrete Instantiation on `shapeExampleIdeal` with $t = x_0 + 2 x_1$**:
   * `shapeExampleBasisEnum`, `isIncrementalEchelonDecomp_shapeExampleIdeal`,
     `alg2MinPoly_shapeExampleIdeal`, `minpoly_linearForm_shapeExampleIdeal`,
     `alg2CoordPoly_zero_shapeExampleIdeal`, `alg2CoordPoly_one_shapeExampleIdeal`, and
     `unique_coordPoly_zero_shapeExampleIdeal` / `unique_coordPoly_one_shapeExampleIdeal`.

2. **Nilpotent Polynomial Ideal Realization of the Algorithm 2 Erratum (`main.tex:274`)**:
   * `nilpotentIdeal1 = Ideal.span {X 0 ^ 2}` in $\mathbb{Q}[x_0]$ with $t = x_0$,
     `nilpotentBasisEnum1`, and `alg2MinPoly_nilpotentIdeal1_erratum` realize the `main.tex:274`
     erratum directly at the polynomial-ideal level.

3. **Bivariate Lex Gröbner Basis Criterion and Echelon Initialization Reuse (Section 4.3)**:
   * `isGroebnerBasis_lex_of_bivarStaircase` establishes the staircase Gröbner criterion for
     `bivarKernelIdeal` under `MonomialOrder.lex`.
   * `bivarInitSeq`, `bivarEchelonVec`, and `isIncrementalEchelonDecomp_bivarInitSeq` prove reuse
     of Step 4's $(L^{(d)}, U^{(d)}, \mathrm{pivot})$ of $v(1), v(t), \dots, v(t^{d-1})$.
   * `univarToMv_alg2MinPoly_mem_bivarKernelIdeal` and `degree_lex_univarToMv_alg2MinPoly` show
     that Step 4's minimal polynomial embeds into `bivarKernelIdeal` with leading exponent $T^d$,
     covering all higher pure-$T$ powers.
   * `alg2BivarDepPoly`, `alg2BivarDepPoly_mem_bivarKernelIdeal`,
     `ne_zero_and_degree_lex_alg2BivarDepPoly`, and
     `isGroebnerBasis_lex_bivarKernelIdeal_of_echelon` extract bivariate basis elements from
     incremental echelon dependencies and synthesize the resulting lexicographic Gröbner basis.

## Main declarations

* `shapeExampleStdMon0`, `shapeExampleStdMon1`, `shapeExampleBasisEnum`, `shapeExampleL2`,
  `shapeExampleU2`, `isIncrementalEchelonDecomp_shapeExampleIdeal`,
  `linearIndependent_krylovReprFinSeq_shapeExampleIdeal`, `alg2MinPoly_shapeExampleIdeal`,
  `minpoly_linearForm_shapeExampleIdeal`, `unique_coordPoly_zero_shapeExampleIdeal`,
  `unique_coordPoly_one_shapeExampleIdeal`
* `nilpotentIdeal1`, `standardMonomials_nilpotentIdeal1`, `nilpotentBasisEnum1`,
  `alg2MinPoly_nilpotentIdeal1_erratum`, `minpoly_linearForm_nilpotentIdeal1`
* `bivarInitSeq`, `eq_zero_of_support_subset_of_linearIndependent_bivarMonomialRepr`,
  `isGroebnerBasis_lex_of_bivarStaircase`, `bivarEchelonVec`,
  `bivarEchelonVec_bivarInitSeq_of_lt`, `isIncrementalEchelonDecomp_bivarInitSeq`,
  `univarToMv_alg2MinPoly_mem_bivarKernelIdeal`, `aeval_X_one_alg2MinPoly_eq`,
  `degree_lex_univarToMv_alg2MinPoly`, `alg2BivarDepPoly`,
  `alg2BivarDepPoly_mem_bivarKernelIdeal`, `ne_zero_and_degree_lex_alg2BivarDepPoly`,
  `isGroebnerBasis_lex_bivarKernelIdeal_of_echelon`

## Source correspondence

* Section 4.2 (l. 274): `nilpotentIdeal1`,
  `alg2MinPoly_nilpotentIdeal1_erratum`.
* Section 4.3 (ll. 319–329): `isGroebnerBasis_lex_of_bivarStaircase`,
  `bivarInitSeq`, `bivarEchelonVec`, `isIncrementalEchelonDecomp_bivarInitSeq`,
  `univarToMv_alg2MinPoly_mem_bivarKernelIdeal`, `degree_lex_univarToMv_alg2MinPoly`,
  `alg2BivarDepPoly`, `alg2BivarDepPoly_mem_bivarKernelIdeal`,
  `ne_zero_and_degree_lex_alg2BivarDepPoly`, `isGroebnerBasis_lex_bivarKernelIdeal_of_echelon`.
* Section 5.3 (ll. 389–397) on `shapeExampleIdeal`:
  `isIncrementalEchelonDecomp_shapeExampleIdeal`, `unique_coordPoly_zero_shapeExampleIdeal`,
  `unique_coordPoly_one_shapeExampleIdeal`.
-/

public section

namespace Papers.arxiv_2607_06397

open scoped Matrix MonomialOrder
open MvPolynomial MonomialOrder Matrix

/-! ### 1. Concrete Instantiation on `shapeExampleIdeal` with $t = x_0 + 2 x_1$ -/

section ShapeExampleInstantiation

/-- The first standard monomial $1 = x^0$ of `shapeExampleIdeal`. -/
def shapeExampleStdMon0 (m : MonomialOrder (Fin 2)) :
    m.standardMonomials shapeExampleIdeal :=
  ⟨0, by rw [standardMonomials_shapeExampleIdeal]; exact Or.inl rfl⟩

/-- The second standard monomial $x_1 = x^{e_1}$ of `shapeExampleIdeal`. -/
noncomputable def shapeExampleStdMon1 (m : MonomialOrder (Fin 2)) :
    m.standardMonomials shapeExampleIdeal :=
  ⟨Finsupp.single 1 1, by rw [standardMonomials_shapeExampleIdeal]; exact Or.inr rfl⟩

private theorem shapeExample_zero_ne_single_one :
    (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
  intro h
  have := Finsupp.ext_iff.1 h 1
  simp at this

/-- Explicit enumeration `Fin 2 ≃ m.standardMonomials shapeExampleIdeal` of the standard monomial
basis $\mathcal{B} = \{1, x_1\}$ of `shapeExampleIdeal`. -/
noncomputable def shapeExampleBasisEnum (m : MonomialOrder (Fin 2)) :
    Fin 2 ≃ m.standardMonomials shapeExampleIdeal where
  toFun := ![shapeExampleStdMon0 m, shapeExampleStdMon1 m]
  invFun w := if w.1 = 0 then 0 else 1
  left_inv j := by
    fin_cases j
    · simp [shapeExampleStdMon0]
    · simp [shapeExampleStdMon1, shapeExample_zero_ne_single_one.symm]
  right_inv w := by
    have hw : w.1 = 0 ∨ w.1 = Finsupp.single 1 1 := by
      simpa [standardMonomials_shapeExampleIdeal] using w.2
    rcases hw with hw0 | hw1
    · ext; simp [hw0, shapeExampleStdMon0]
    · ext; simp [hw1, shapeExampleStdMon1, shapeExample_zero_ne_single_one.symm]

@[simp]
theorem shapeExampleBasisEnum_zero (m : MonomialOrder (Fin 2)) :
    shapeExampleBasisEnum m 0 = shapeExampleStdMon0 m := by
  rfl

@[simp]
theorem shapeExampleBasisEnum_one (m : MonomialOrder (Fin 2)) :
    shapeExampleBasisEnum m 1 = shapeExampleStdMon1 m := by
  rfl

private theorem mem_restrictSupport_shapeExample (m : MonomialOrder (Fin 2)) (c₀ c₁ : ℚ) :
    monomial 0 c₀ + monomial (Finsupp.single 1 1) c₁ ∈
      restrictSupport ℚ (m.standardMonomials shapeExampleIdeal) := by
  classical
  rw [mem_restrictSupport_iff, standardMonomials_shapeExampleIdeal]
  intro c hc
  rcases Finset.mem_union.1 (support_add hc) with h0 | h1
  · exact Or.inl (Finset.mem_singleton.1 (support_monomial_subset h0))
  · exact Or.inr (Finset.mem_singleton.1 (support_monomial_subset h1))

private theorem quotientReprFinVec_of_normalForm_eq (m : MonomialOrder (Fin 2))
    {p : MvPolynomial (Fin 2) ℚ} {c₀ c₁ : ℚ}
    (hnf : quotientNormalForm m shapeExampleIdeal p =
      monomial 0 c₀ + monomial (Finsupp.single 1 1) c₁) :
    quotientReprFinVec m shapeExampleIdeal (shapeExampleBasisEnum m) p = ![c₀, c₁] := by
  classical
  ext j
  rw [quotientReprFinVec_apply, quotientReprVec_apply, hnf]
  fin_cases j
  · simp [shapeExampleStdMon0, AddMonoidAlgebra.coeff_add,
      coeff_monomial, shapeExample_zero_ne_single_one.symm]
  · simp [shapeExampleStdMon1, AddMonoidAlgebra.coeff_add,
      coeff_monomial, shapeExample_zero_ne_single_one]

/-- In `shapeExampleIdeal`, the coordinate vector $v(1)$ in $\mathcal{B} = \{1, x_1\}$ is
$(1, 0)$. -/
theorem krylovReprFinSeq_shapeExampleIdeal_zero (m : MonomialOrder (Fin 2)) :
    krylovReprFinSeq m shapeExampleIdeal (shapeExampleBasisEnum m) ![(1 : ℚ), 2] 0 =
      ![(1 : ℚ), 0] := by
  rw [krylovReprFinSeq_def, pow_zero]
  refine quotientReprFinVec_of_normalForm_eq m ?_
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_shapeExample m 1 0, ?_⟩
  rw [monomial_zero, add_zero, ← MvPolynomial.one_def, sub_self]
  exact shapeExampleIdeal.zero_mem

/-- In `shapeExampleIdeal`, $v(t)$ of $t = x_0 + 2 x_1$ in $\mathcal{B} = \{1, x_1\}$ is
$(1, 2)$. -/
theorem krylovReprFinSeq_shapeExampleIdeal_one (m : MonomialOrder (Fin 2)) :
    krylovReprFinSeq m shapeExampleIdeal (shapeExampleBasisEnum m) ![(1 : ℚ), 2] 1 =
      ![(1 : ℚ), 2] := by
  rw [krylovReprFinSeq_def, pow_one]
  refine quotientReprFinVec_of_normalForm_eq m ?_
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_shapeExample m 1 2, ?_⟩
  have hgen0 : (X 0 - 1 : MvPolynomial (Fin 2) ℚ) ∈ shapeExampleIdeal := by
    simpa [shapeExampleGen0_def] using shapeExampleGen0_mem_shapeExampleIdeal
  have hsub :
      (∑ i : Fin 2, C (![(1 : ℚ), 2] i) * X i) -
        (monomial 0 1 + monomial (Finsupp.single 1 1) 2) = X 0 - 1 := by
    rw [Fin.sum_univ_two, ← MvPolynomial.one_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      X, X, C_mul_monomial, C_mul_monomial, mul_one, mul_one]
    ring
  rw [hsub]
  exact hgen0

/-- In `shapeExampleIdeal`, $v(t^2)$ of $t = x_0 + 2 x_1$ in $\mathcal{B} = \{1, x_1\}$ is
$(5, 4)$. -/
theorem krylovReprFinSeq_shapeExampleIdeal_two (m : MonomialOrder (Fin 2)) :
    krylovReprFinSeq m shapeExampleIdeal (shapeExampleBasisEnum m) ![(1 : ℚ), 2] 2 =
      ![(5 : ℚ), 4] := by
  rw [krylovReprFinSeq_def]
  refine quotientReprFinVec_of_normalForm_eq m ?_
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_shapeExample m 5 4, ?_⟩
  have hgen0 : (X 0 - 1 : MvPolynomial (Fin 2) ℚ) ∈ shapeExampleIdeal := by
    simpa [shapeExampleGen0_def] using shapeExampleGen0_mem_shapeExampleIdeal
  have hgen1 : (X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) ∈ shapeExampleIdeal := by
    simpa [shapeExampleGen1_def] using shapeExampleGen1_mem_shapeExampleIdeal
  have hsub :
      (∑ i : Fin 2, C (![(1 : ℚ), 2] i) * X i) ^ 2 -
        (monomial 0 5 + monomial (Finsupp.single 1 1) 4) =
      (X 0 + C 4 * X 1 + 1) * (X 0 - 1) + C 4 * (X 1 ^ 2 - 1) := by
    have h5 : (monomial 0 (5 : ℚ) : MvPolynomial (Fin 2) ℚ) = C 5 * 1 := by
      rw [MvPolynomial.one_def, C_mul_monomial, mul_one]
    have h4 : (monomial (Finsupp.single (1 : Fin 2) 1) (4 : ℚ) : MvPolynomial (Fin 2) ℚ) =
        C 4 * X 1 := by
      rw [X, C_mul_monomial, mul_one]
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, h5, h4]
    simp only [map_one, map_ofNat]
    ring
  rw [hsub]
  exact shapeExampleIdeal.add_mem
    (shapeExampleIdeal.mul_mem_left _ hgen0) (shapeExampleIdeal.mul_mem_left _ hgen1)

/-- In `shapeExampleIdeal`, the coordinate vector $v(x_0)$ in $\mathcal{B} = \{1, x_1\}$ is
$(1, 0)$. -/
theorem quotientReprFinVec_X_zero_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    quotientReprFinVec m shapeExampleIdeal (shapeExampleBasisEnum m) (X 0) = ![(1 : ℚ), 0] := by
  refine quotientReprFinVec_of_normalForm_eq m ?_
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_shapeExample m 1 0, ?_⟩
  rw [monomial_zero, add_zero, ← MvPolynomial.one_def]
  simpa [shapeExampleGen0_def] using shapeExampleGen0_mem_shapeExampleIdeal

/-- In `shapeExampleIdeal`, the coordinate vector $v(x_1)$ in $\mathcal{B} = \{1, x_1\}$ is
$(0, 1)$. -/
theorem quotientReprFinVec_X_one_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    quotientReprFinVec m shapeExampleIdeal (shapeExampleBasisEnum m) (X 1) = ![(0 : ℚ), 1] := by
  refine quotientReprFinVec_of_normalForm_eq m ?_
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_shapeExample m 0 1, ?_⟩
  rw [monomial_zero, zero_add, ← X, sub_self]
  exact shapeExampleIdeal.zero_mem

/-- The $2 \times 2$ lower-triangular matrix
$L^{(2)} = \begin{pmatrix} 1 & 0 \\ -1/2 & 1/2 \end{pmatrix}$ for `shapeExampleIdeal`. -/
def shapeExampleL2 : Matrix (Fin 2) (Fin 2) ℚ :=
  ![![1, 0], ![-1 / 2, 1 / 2]]

/-- The $2 \times 2$ monic pivot-echelon matrix
$U^{(2)} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ for `shapeExampleIdeal`. -/
def shapeExampleU2 : Matrix (Fin 2) (Fin 2) ℚ :=
  ![![1, 0], ![0, 1]]

/-- **Incremental Echelon Decomposition for `shapeExampleIdeal` ($d = D = 2$)**: `shapeExampleL2`
and `shapeExampleU2` with `pivot = id` form a valid 2-row incremental echelon decomposition. -/
theorem isIncrementalEchelonDecomp_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    IsIncrementalEchelonDecomp
      (krylovReprFinSeq m shapeExampleIdeal (shapeExampleBasisEnum m) ![(1 : ℚ), 2])
      shapeExampleL2 shapeExampleU2 id := by
  have hv0 := krylovReprFinSeq_shapeExampleIdeal_zero m
  have hv1 := krylovReprFinSeq_shapeExampleIdeal_one m
  rw [isIncrementalEchelonDecomp_iff, isLowerTriangularNonzeroDiag_iff, isMonicPivotEchelon_iff]
  refine ⟨?_, ⟨fun r c hrc ↦ ?_, fun r ↦ ?_⟩, ⟨fun r ↦ ?_, fun r s hsr ↦ ?_, fun r c hcr ↦ ?_⟩⟩
  · ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      simp [shapeExampleL2, shapeExampleU2, prefixRowMatrix_apply, hv0, hv1]
    norm_num
  · fin_cases r <;> fin_cases c <;> first | exact False.elim (by revert hrc; decide) | rfl
  · fin_cases r <;> simp [shapeExampleL2]
  · fin_cases r <;> rfl
  · fin_cases r <;> fin_cases s <;> first | exact False.elim (by revert hsr; decide) | rfl
  · fin_cases r <;> fin_cases c <;> first | exact False.elim (by revert hcr; decide) | rfl

/-- The Krylov vectors $v(1)$ and $v(t)$ for $t = x_0 + 2 x_1$ on `shapeExampleIdeal` are linearly
independent over $\mathbb{Q}$. -/
theorem linearIndependent_krylovReprFinSeq_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    LinearIndependent ℚ
      (fun j : Fin 2 ↦
        krylovReprFinSeq m shapeExampleIdeal (shapeExampleBasisEnum m) ![(1 : ℚ), 2] j.1) :=
  (isIncrementalEchelonDecomp_shapeExampleIdeal m).linearIndependent_prefix

private theorem alg2ReducedVec_shapeExampleU2_eq_zero (m : MonomialOrder (Fin 2))
    (w : Fin 2 → ℚ) :
    alg2ReducedVec shapeExampleU2 id w = 0 := by
  ext s
  exact alg2ReducedVec_pivot_eq_zero
    (isIncrementalEchelonDecomp_shapeExampleIdeal m).isMonicPivotEchelon w s

private theorem alg2RelationCoeffs_shapeExample (w : Fin 2 → ℚ) :
    alg2RelationCoeffs shapeExampleL2 shapeExampleU2 id w = ![-w 0 + w 1 / 2, -(w 1 / 2)] := by
  have h0 : (0 : ℕ) < 2 := by decide
  have h1 : (1 : ℕ) < 2 := by decide
  rw [alg2RelationCoeffs_def,
    alg2RelationCoeffsAux_succ_of_lt _ _ _ _ h1,
    alg2RelationCoeffsAux_succ_of_lt _ _ _ _ h0,
    alg2RelationCoeffsAux_zero,
    alg2ReducedVecAux_succ_of_lt _ _ _ h0,
    alg2ReducedVecAux_zero]
  ext j
  fin_cases j <;> simp [shapeExampleL2, shapeExampleU2] <;> ring

/-- At step $d = 2$, Algorithm 2 reduces $v(t^2) = (5, 4)$ to zero against `shapeExampleU2`. -/
theorem alg2ReducedVec_krylov_two_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    alg2ReducedVec shapeExampleU2 id
      (krylovReprFinSeq m shapeExampleIdeal (shapeExampleBasisEnum m) ![(1 : ℚ), 2] 2) = 0 :=
  alg2ReducedVec_shapeExampleU2_eq_zero m _

/-- Algorithm 2 extracts the minimal polynomial $f(T) = T^2 - 2 T - 3 \in \mathbb{Q}[T]$ for
$t = x_0 + 2 x_1$ modulo `shapeExampleIdeal`. -/
theorem alg2MinPoly_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    alg2MinPoly m shapeExampleIdeal (shapeExampleBasisEnum m)
        shapeExampleL2 shapeExampleU2 id ![(1 : ℚ), 2] =
      Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 3 := by
  have hrel :
      alg2RelationCoeffs shapeExampleL2 shapeExampleU2 id
        (krylovReprFinSeq m shapeExampleIdeal (shapeExampleBasisEnum m) ![(1 : ℚ), 2] 2) =
      ![(-3 : ℚ), -2] := by
    rw [alg2RelationCoeffs_shapeExample, krylovReprFinSeq_shapeExampleIdeal_two]
    ext j
    fin_cases j <;> norm_num
  rw [alg2MinPoly_def, hrel, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul, map_neg]
  ring

/-- The minimal polynomial of $[x_0 + 2 x_1] \in \mathbb{Q}[x_0, x_1]/\mathrm{shapeExampleIdeal}$
is $T^2 - 2 T - 3$. -/
theorem minpoly_linearForm_shapeExampleIdeal :
    minpoly ℚ (Ideal.Quotient.mk shapeExampleIdeal
      (∑ i : Fin 2, C (![(1 : ℚ), 2] i) * X i)) =
      Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 3 := by
  rw [← alg2MinPoly_eq_minpoly MonomialOrder.lex shapeExampleIdeal
    (shapeExampleBasisEnum MonomialOrder.lex)
    (isIncrementalEchelonDecomp_shapeExampleIdeal MonomialOrder.lex)
    (alg2ReducedVec_krylov_two_shapeExampleIdeal MonomialOrder.lex),
    alg2MinPoly_shapeExampleIdeal]

/-- Reusing the 2-row echelon decomposition on `shapeExampleIdeal`, $v(x_0)$ reduces to zero. -/
theorem alg2ReducedVec_X_zero_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    alg2ReducedVec shapeExampleU2 id
      (quotientReprFinVec m shapeExampleIdeal (shapeExampleBasisEnum m) (X 0)) = 0 :=
  alg2ReducedVec_shapeExampleU2_eq_zero m _

/-- Reusing the 2-row echelon decomposition on `shapeExampleIdeal` extracts $g_0(T) = 1$. -/
theorem alg2CoordPoly_zero_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    alg2CoordPoly m shapeExampleIdeal (shapeExampleBasisEnum m)
      shapeExampleL2 shapeExampleU2 id 0 = 1 := by
  have hrel :
      alg2RelationCoeffs shapeExampleL2 shapeExampleU2 id
        (quotientReprFinVec m shapeExampleIdeal (shapeExampleBasisEnum m) (X 0)) =
      ![(-1 : ℚ), 0] := by
    rw [alg2RelationCoeffs_shapeExample, quotientReprFinVec_X_zero_shapeExampleIdeal]
    ext j
    fin_cases j <;> norm_num
  rw [alg2CoordPoly_def, hrel, Fin.sum_univ_two]
  simp

/-- By the Section 5.3 Echelon-Reuse Theorem on `shapeExampleIdeal`, $g_0(T) = 1$ is the unique
polynomial of degree $< 2$ satisfying $x_0 - g_0(x_0 + 2 x_1) \in \mathrm{shapeExampleIdeal}$. -/
theorem unique_coordPoly_zero_shapeExampleIdeal (g₀ : Polynomial ℚ) :
    (g₀.degree < ((2 : ℕ) : WithBot ℕ) ∧
        X 0 - Polynomial.aeval (∑ j : Fin 2, C (![(1 : ℚ), 2] j) * X j) g₀ ∈
          shapeExampleIdeal) ↔
      g₀ = 1 := by
  rw [degree_lt_and_X_sub_aeval_mem_iff_eq_alg2CoordPoly MonomialOrder.lex shapeExampleIdeal
    (shapeExampleBasisEnum MonomialOrder.lex)
    (isIncrementalEchelonDecomp_shapeExampleIdeal MonomialOrder.lex)
    (alg2ReducedVec_X_zero_shapeExampleIdeal MonomialOrder.lex) g₀,
    alg2CoordPoly_zero_shapeExampleIdeal]

/-- Reusing the 2-row echelon decomposition on `shapeExampleIdeal`, $v(x_1)$ reduces to zero. -/
theorem alg2ReducedVec_X_one_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    alg2ReducedVec shapeExampleU2 id
      (quotientReprFinVec m shapeExampleIdeal (shapeExampleBasisEnum m) (X 1)) = 0 :=
  alg2ReducedVec_shapeExampleU2_eq_zero m _

/-- Reusing the 2-row echelon decomposition on `shapeExampleIdeal` extracts
$g_1(T) = \frac{1}{2} T - \frac{1}{2}$ for $x_1$. -/
theorem alg2CoordPoly_one_shapeExampleIdeal (m : MonomialOrder (Fin 2)) :
    alg2CoordPoly m shapeExampleIdeal (shapeExampleBasisEnum m)
        shapeExampleL2 shapeExampleU2 id 1 =
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ) := by
  have hrel :
      alg2RelationCoeffs shapeExampleL2 shapeExampleU2 id
        (quotientReprFinVec m shapeExampleIdeal (shapeExampleBasisEnum m) (X 1)) =
      ![(1 / 2 : ℚ), -1 / 2] := by
    rw [alg2RelationCoeffs_shapeExample, quotientReprFinVec_X_one_shapeExampleIdeal]
    ext j
    fin_cases j <;> norm_num
  rw [alg2CoordPoly_def, hrel, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hneg : Polynomial.C (-1 / 2 : ℚ) = -Polynomial.C (1 / 2 : ℚ) := by
    rw [neg_div, map_neg]
  rw [hneg]
  ring

/-- By the Section 5.3 Echelon-Reuse Theorem on `shapeExampleIdeal`,
$g_1(T) = \frac{1}{2} T - \frac{1}{2}$ is the unique polynomial of degree $< 2$ satisfying
$x_1 - g_1(x_0 + 2 x_1) \in \mathrm{shapeExampleIdeal}$. -/
theorem unique_coordPoly_one_shapeExampleIdeal (g₁ : Polynomial ℚ) :
    (g₁.degree < ((2 : ℕ) : WithBot ℕ) ∧
        X 1 - Polynomial.aeval (∑ j : Fin 2, C (![(1 : ℚ), 2] j) * X j) g₁ ∈
          shapeExampleIdeal) ↔
      g₁ = Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ) := by
  rw [degree_lt_and_X_sub_aeval_mem_iff_eq_alg2CoordPoly MonomialOrder.lex shapeExampleIdeal
    (shapeExampleBasisEnum MonomialOrder.lex)
    (isIncrementalEchelonDecomp_shapeExampleIdeal MonomialOrder.lex)
    (alg2ReducedVec_X_one_shapeExampleIdeal MonomialOrder.lex) g₁,
    alg2CoordPoly_one_shapeExampleIdeal]

end ShapeExampleInstantiation

/-! ### 2. Nilpotent Polynomial Ideal Realization of the Algorithm 2 Erratum (`main.tex:274`) -/

section NilpotentErratumRealization

/-- The zero-dimensional nilpotent ideal $\langle x_0^2 \rangle \subseteq \mathbb{Q}[x_0]$. -/
noncomputable def nilpotentIdeal1 : Ideal (MvPolynomial (Fin 1) ℚ) :=
  Ideal.span {X 0 ^ 2}

theorem nilpotentIdeal1_def :
    nilpotentIdeal1 = Ideal.span {X 0 ^ 2} := by
  rfl

private theorem nilpotent_zero_ne_single_zero :
    (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
  intro h
  have := Finsupp.ext_iff.1 h 0
  simp at this

/-- The standard monomials of `nilpotentIdeal1` are `{0, Finsupp.single 0 1}` ($\{1, x_0\}$). -/
theorem standardMonomials_nilpotentIdeal1 (m : MonomialOrder (Fin 1)) :
    m.standardMonomials nilpotentIdeal1 = {0, Finsupp.single 0 1} := by
  have hdegX2 : m.degree (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) = Finsupp.single 0 2 := by
    rw [X, monomial_pow, one_pow, two_nsmul, ← Finsupp.single_add, degree_monomial,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  ext c
  rw [mem_standardMonomials_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hc
    have hnot := hc (X 0 ^ 2) (Ideal.subset_span (Set.mem_singleton _))
      (pow_ne_zero 2 (X_ne_zero 0))
    rw [hdegX2] at hnot
    have hc0 : c 0 < 2 := by
      by_contra hge
      apply hnot
      intro j
      fin_cases j
      simp
      omega
    have hcases : c 0 = 0 ∨ c 0 = 1 := by omega
    rcases hcases with h0 | h1
    · left; exact Finsupp.ext fun j ↦ by fin_cases j; exact h0
    · right; exact Finsupp.ext fun j ↦ by fin_cases j; simpa using h1
  · rintro (rfl | rfl) p hp hp0 hle
    · have hle0 := hle 0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hp
      have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [hq, h])
      have hdeg_p := m.degree_mul (pow_ne_zero 2 (X_ne_zero 0)) hq0
      rw [← hq, hdegX2] at hdeg_p
      have h2 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) hdeg_p
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at h2 hle0
      omega
    · have hle0 := hle 0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hp
      have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [hq, h])
      have hdeg_p := m.degree_mul (pow_ne_zero 2 (X_ne_zero 0)) hq0
      rw [← hq, hdegX2] at hdeg_p
      have h2 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) hdeg_p
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h2 hle0
      omega

/-- Explicit enumeration `Fin 2 ≃ MonomialOrder.lex.standardMonomials nilpotentIdeal1` of the
standard monomial basis $\{1, x_0\}$ of $\mathbb{Q}[x_0]/\langle x_0^2 \rangle$. -/
noncomputable def nilpotentBasisEnum1 :
    Fin 2 ≃ MonomialOrder.lex.standardMonomials nilpotentIdeal1 where
  toFun := ![⟨0, by rw [standardMonomials_nilpotentIdeal1]; exact Or.inl rfl⟩,
    ⟨Finsupp.single 0 1, by rw [standardMonomials_nilpotentIdeal1]; exact Or.inr rfl⟩]
  invFun w := if w.1 = 0 then 0 else 1
  left_inv j := by
    fin_cases j
    · simp
    · simp [nilpotent_zero_ne_single_zero.symm]
  right_inv w := by
    have hw : w.1 = 0 ∨ w.1 = Finsupp.single 0 1 := by
      simpa [standardMonomials_nilpotentIdeal1] using w.2
    rcases hw with hw0 | hw1
    · ext; simp [hw0]
    · ext; simp [hw1, nilpotent_zero_ne_single_zero.symm]

private theorem mem_restrictSupport_nilpotent1 (c₀ c₁ : ℚ) :
    monomial 0 c₀ + monomial (Finsupp.single 0 1) c₁ ∈
      restrictSupport ℚ (MonomialOrder.lex.standardMonomials nilpotentIdeal1) := by
  classical
  rw [mem_restrictSupport_iff, standardMonomials_nilpotentIdeal1]
  intro c hc
  rcases Finset.mem_union.1 (support_add hc) with h0 | h1
  · exact Or.inl (Finset.mem_singleton.1 (support_monomial_subset h0))
  · exact Or.inr (Finset.mem_singleton.1 (support_monomial_subset h1))

private theorem quotientReprFinVec_nilpotent_of_normalForm_eq
    {p : MvPolynomial (Fin 1) ℚ} {c₀ c₁ : ℚ}
    (hnf : quotientNormalForm MonomialOrder.lex nilpotentIdeal1 p =
      monomial 0 c₀ + monomial (Finsupp.single 0 1) c₁) :
    quotientReprFinVec MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1 p = ![c₀, c₁] := by
  classical
  ext j
  rw [quotientReprFinVec_apply, quotientReprVec_apply, hnf]
  fin_cases j
  · simp [nilpotentBasisEnum1, AddMonoidAlgebra.coeff_add,
      coeff_monomial, nilpotent_zero_ne_single_zero.symm]
  · simp [nilpotentBasisEnum1, AddMonoidAlgebra.coeff_add,
      coeff_monomial, nilpotent_zero_ne_single_zero]

private theorem krylovReprFinSeq_nilpotentIdeal1_zero :
    krylovReprFinSeq MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1 ![(1 : ℚ)] 0 =
      ![(1 : ℚ), 0] := by
  rw [krylovReprFinSeq_def, pow_zero]
  refine quotientReprFinVec_nilpotent_of_normalForm_eq ?_
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_nilpotent1 1 0, ?_⟩
  rw [monomial_zero, add_zero, ← MvPolynomial.one_def, sub_self]
  exact nilpotentIdeal1.zero_mem

private theorem krylovReprFinSeq_nilpotentIdeal1_one :
    krylovReprFinSeq MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1 ![(1 : ℚ)] 1 =
      ![(0 : ℚ), 1] := by
  rw [krylovReprFinSeq_def, pow_one]
  refine quotientReprFinVec_nilpotent_of_normalForm_eq ?_
  refine quotientNormalForm_eq_iff.2 ⟨mem_restrictSupport_nilpotent1 0 1, ?_⟩
  rw [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul, monomial_zero, zero_add, ← X,
    sub_self]
  exact nilpotentIdeal1.zero_mem

private theorem krylovReprFinSeq_nilpotentIdeal1_two :
    krylovReprFinSeq MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1 ![(1 : ℚ)] 2 = 0 := by
  rw [krylovReprFinSeq_def, quotientReprFinVec_eq_zero_iff, Fin.sum_univ_one, Matrix.cons_val_zero,
    map_one, one_mul]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- **Polynomial-Ideal Realization of the `main.tex:274` Algorithm 2 Erratum**: on the genuine
zero-dimensional nilpotent ideal `nilpotentIdeal1 = Ideal.span {X 0 ^ 2}` in $\mathbb{Q}[x_0]$
with linear form $t = x_0$, $(L, U, \mathrm{pivot}) = (I_2, I_2, \mathrm{id})$ is a valid 2-row
incremental echelon decomposition, $v(t^2) = 0$ reduces to zero, `alg2MinPoly` recovers $T^2$, and
yet `alg2RelationCoeffs` returns $(c_0, c_1) = (0, 0)$ (refuting the *"not all zero"* output
remark on $(c_0, \dots, c_{i-1})$ in `main.tex:274`). -/
theorem alg2MinPoly_nilpotentIdeal1_erratum :
    IsIncrementalEchelonDecomp
        (krylovReprFinSeq MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1 ![(1 : ℚ)])
        (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 id ∧
      alg2ReducedVec (1 : Matrix (Fin 2) (Fin 2) ℚ) id
          (krylovReprFinSeq MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1
            ![(1 : ℚ)] 2) = 0 ∧
      alg2MinPoly MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1
          (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 id ![(1 : ℚ)] = Polynomial.X ^ 2 ∧
      alg2RelationCoeffs (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 id
          (krylovReprFinSeq MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1
            ![(1 : ℚ)] 2) = 0 := by
  have hv0 := krylovReprFinSeq_nilpotentIdeal1_zero
  have hv1 := krylovReprFinSeq_nilpotentIdeal1_one
  have hv2 := krylovReprFinSeq_nilpotentIdeal1_two
  have hrel :
      alg2RelationCoeffs (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 id
        (krylovReprFinSeq MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1 ![(1 : ℚ)] 2) =
      0 := by
    rw [hv2, alg2RelationCoeffs_zero]
  refine ⟨?_, ?_, ?_, hrel⟩
  · rw [isIncrementalEchelonDecomp_iff, isLowerTriangularNonzeroDiag_iff, isMonicPivotEchelon_iff]
    refine ⟨?_, ⟨fun r c hrc ↦ Matrix.one_apply_ne hrc.ne, fun r ↦ ?_⟩,
        ⟨fun r ↦ Matrix.one_apply_eq r, fun r s hsr ↦ Matrix.one_apply_ne hsr.ne',
          fun r c hcr ↦ Matrix.one_apply_ne hcr.ne'⟩⟩
    · rw [Matrix.one_mul]
      ext r c
      fin_cases r <;> fin_cases c <;> simp [prefixRowMatrix_apply, hv0, hv1]
    · rw [Matrix.one_apply_eq]
      exact one_ne_zero
  · rw [hv2, alg2ReducedVec_zero]
  · rw [alg2MinPoly_def, hrel]
    simp

/-- The minimal polynomial of $[x_0] \in \mathbb{Q}[x_0]/\langle x_0^2 \rangle$ is $T^2$. -/
theorem minpoly_linearForm_nilpotentIdeal1 :
    minpoly ℚ (Ideal.Quotient.mk nilpotentIdeal1 (∑ i : Fin 1, C (![(1 : ℚ)] i) * X i)) =
      Polynomial.X ^ 2 := by
  have h := alg2MinPoly_nilpotentIdeal1_erratum
  rw [← alg2MinPoly_eq_minpoly MonomialOrder.lex nilpotentIdeal1 nilpotentBasisEnum1 h.1 h.2.1,
    h.2.2.1]

end NilpotentErratumRealization

/-! ### 3. Section 4.3: Bivariate Lex Gröbner Criterion and Echelon Initialization -/

section BivariateInit

/-- The bivariate exponent sequence initialized with the first `d` pure powers of $T$
(`Finsupp.single 1 n` for `n < d`) followed by `tail (n - d)` (`main.tex:328–329`). -/
noncomputable def bivarInitSeq (d : ℕ) (tail : ℕ → (Fin 2 →₀ ℕ)) : ℕ → (Fin 2 →₀ ℕ) :=
  fun n ↦ if n < d then Finsupp.single 1 n else tail (n - d)

theorem bivarInitSeq_def (d : ℕ) (tail : ℕ → (Fin 2 →₀ ℕ)) :
    bivarInitSeq d tail = fun n ↦ if n < d then Finsupp.single 1 n else tail (n - d) := by
  rfl

@[simp]
theorem bivarInitSeq_of_lt {d : ℕ} (tail : ℕ → (Fin 2 →₀ ℕ)) {n : ℕ} (hn : n < d) :
    bivarInitSeq d tail n = Finsupp.single 1 n := by
  simp [bivarInitSeq, hn]

@[simp]
theorem bivarInitSeq_add (d : ℕ) (tail : ℕ → (Fin 2 →₀ ℕ)) (n : ℕ) :
    bivarInitSeq d tail (d + n) = tail n := by
  simp [bivarInitSeq]

end BivariateInit

section BivariateGroebnerAndInit

variable {σ k : Type*} [Field k] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))

/-- If the bivariate representation vectors `{v(t^{e_1} x_i^{e_0}) | e ∈ S}` are linearly
independent over `k`, then any polynomial `P ∈ bivarKernelIdeal I a i` supported in `S` is `0`. -/
theorem eq_zero_of_support_subset_of_linearIndependent_bivarMonomialRepr
    [Fintype σ] {a : σ → k} {i : σ} {S : Set (Fin 2 →₀ ℕ)}
    (hIndep : LinearIndependent k (fun e : S ↦ bivarMonomialRepr m I a i e.1))
    {P : MvPolynomial (Fin 2) k} (hP : P ∈ bivarKernelIdeal I a i)
    (hSupp : (P.support : Set (Fin 2 →₀ ℕ)) ⊆ S) :
    P = 0 := by
  classical
  have hsum : ∑ e ∈ P.support, P.coeff e • bivarMonomialRepr m I a i e = 0 :=
    (mem_bivarKernelIdeal_iff m I a i P).1 hP
  let s : Finset S := P.support.subtype (· ∈ S)
  have hsub : ∑ e ∈ s, P.coeff e.1 • bivarMonomialRepr m I a i e.1 = 0 := by
    calc ∑ e ∈ s, P.coeff e.1 • bivarMonomialRepr m I a i e.1
        = ∑ e ∈ P.support, P.coeff e • bivarMonomialRepr m I a i e :=
          Finset.sum_bij (fun e _ ↦ e.1) (fun e he ↦ Finset.mem_subtype.1 he)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ ⟨⟨e, hSupp he⟩, Finset.mem_subtype.2 he, rfl⟩)
            (fun _ _ ↦ rfl)
      _ = 0 := hsum
  have hcoeff := linearIndependent_iff'.mp hIndep s (fun e ↦ P.coeff e.1) hsub
  ext c
  by_cases hc : c ∈ P.support
  · have hcs : (⟨c, hSupp hc⟩ : S) ∈ s := Finset.mem_subtype.2 hc
    exact hcoeff ⟨c, hSupp hc⟩ hcs
  · exact notMem_support_iff.1 hc

/-- **Section 4.3 Bivariate Lex Gröbner Basis Criterion (`main.tex:324–327`)**: if
`{v(t^{e_1} x_i^{e_0}) | e ∈ S}` are linearly independent, `G ⊆ bivarKernelIdeal I a i`, and
every exponent `e ∉ S` is divisible by the `lex` leading monomial of a nonzero element of `G`,
then `G` is a lexicographic Gröbner basis of `bivarKernelIdeal I a i`. -/
theorem isGroebnerBasis_lex_of_bivarStaircase
    [Fintype σ] {a : σ → k} {i : σ} {S : Set (Fin 2 →₀ ℕ)}
    {G : Set (MvPolynomial (Fin 2) k)}
    (hIndep : LinearIndependent k (fun e : S ↦ bivarMonomialRepr m I a i e.1))
    (hGI : G ⊆ bivarKernelIdeal I a i)
    (hCover : ∀ e : Fin 2 →₀ ℕ, e ∉ S →
      ∃ g ∈ G, g ≠ 0 ∧ (MonomialOrder.lex : MonomialOrder (Fin 2)).degree g ≤ e) :
    (MonomialOrder.lex : MonomialOrder (Fin 2)).IsGroebnerBasis G (bivarKernelIdeal I a i) := by
  rw [isGroebnerBasis_iff_isRemainder_zero]
  refine ⟨hGI, fun f hf ↦ ?_⟩
  obtain ⟨r, hr⟩ := (MonomialOrder.lex : MonomialOrder (Fin 2)).exists_isRemainder
    (fun _ _ h ↦ MonomialOrder.lex.isUnit_leadingCoeff.2 h) f
  have hfr : f - r ∈ bivarKernelIdeal I a i :=
    Ideal.span_le.2 hGI hr.sub_mem_span
  have hr_mem : r ∈ bivarKernelIdeal I a i := by
    simpa using (bivarKernelIdeal I a i).sub_mem hf hfr
  have hr_supp : (r.support : Set (Fin 2 →₀ ℕ)) ⊆ S := by
    intro e he
    by_contra heS
    obtain ⟨g, hgG, hg0, hdeg⟩ := hCover e heS
    exact hr.not_degree_le he hgG hg0 hdeg
  have hr0 : r = 0 :=
    eq_zero_of_support_subset_of_linearIndependent_bivarMonomialRepr m I hIndep hr_mem hr_supp
  rwa [hr0] at hr

/-- The finite-coordinate vector sequence `ℕ → (Fin D → k)` associated with a bivariate exponent
sequence `seq : ℕ → (Fin 2 →₀ ℕ)`, matching the input format of `IsIncrementalEchelonDecomp`. -/
noncomputable def bivarEchelonVec {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    [Fintype σ] (a : σ → k) (i : σ) (seq : ℕ → (Fin 2 →₀ ℕ)) :
    ℕ → (Fin D → k) :=
  fun n w ↦ bivarMonomialRepr m I a i (seq n) (e w)

theorem bivarEchelonVec_def {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    [Fintype σ] (a : σ → k) (i : σ) (seq : ℕ → (Fin 2 →₀ ℕ)) :
    bivarEchelonVec m I e a i seq = fun n w ↦ bivarMonomialRepr m I a i (seq n) (e w) := by
  rfl

theorem bivarEchelonVec_apply {D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    [Fintype σ] (a : σ → k) (i : σ) (seq : ℕ → (Fin 2 →₀ ℕ)) (n : ℕ) (w : Fin D) :
    bivarEchelonVec m I e a i seq n w = bivarMonomialRepr m I a i (seq n) (e w) := by
  rfl

theorem bivarEchelonVec_bivarInitSeq_of_lt {d D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    [Fintype σ] (a : σ → k) (i : σ) (tail : ℕ → (Fin 2 →₀ ℕ)) {n : ℕ} (hn : n < d) :
    bivarEchelonVec m I e a i (bivarInitSeq d tail) n = krylovReprFinSeq m I e a n := by
  ext w
  rw [bivarEchelonVec_apply, bivarInitSeq_of_lt tail hn, bivarMonomialRepr_single_one,
    krylovReprFinSeq_apply]

/-- **Section 4.3 Echelon Initialization Reuse (`main.tex:328–329`)**: any `d`-row incremental
echelon decomposition `(L, U, pivot)` of `krylovReprFinSeq m I e a` from Step 4 transfers
immediately to `bivarEchelonVec m I e a i (bivarInitSeq d tail)` without recomputing
$v(1), v(T), \dots, v(T^{d-1})$. -/
theorem isIncrementalEchelonDecomp_bivarInitSeq {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k} (i : σ) (tail : ℕ → (Fin 2 →₀ ℕ))
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot) :
    IsIncrementalEchelonDecomp (bivarEchelonVec m I e a i (bivarInitSeq d tail)) L U pivot := by
  have hprefix :
      prefixRowMatrix (bivarEchelonVec m I e a i (bivarInitSeq d tail)) d =
        prefixRowMatrix (krylovReprFinSeq m I e a) d := by
    ext r c
    rw [prefixRowMatrix_apply, prefixRowMatrix_apply,
      bivarEchelonVec_bivarInitSeq_of_lt m I e a i tail r.2]
  rw [isIncrementalEchelonDecomp_iff]
  exact ⟨by rw [hprefix, hDecomp.mul_prefixRowMatrix],
    hDecomp.isLowerTriangularNonzeroDiag, hDecomp.isMonicPivotEchelon⟩

/-- When Step 4 terminates with `hDecomp` and `hMin`, the minimal polynomial
`alg2MinPoly m I e L U pivot a` embedded in $k[x_i, T]$ via `X 1` belongs to
`bivarKernelIdeal I a i`. -/
theorem univarToMv_alg2MinPoly_mem_bivarKernelIdeal {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} [Fintype σ] {a : σ → k} (i : σ)
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hMin : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0) :
    Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) (alg2MinPoly m I e L U pivot a) ∈
      bivarKernelIdeal I a i := by
  rw [mem_bivarKernelIdeal_iff_bivarSubst_mem]
  have haeval :
      bivarSubst a i
          (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) (alg2MinPoly m I e L U pivot a)) =
        Polynomial.aeval (∑ j : σ, C (a j) * X j) (alg2MinPoly m I e L U pivot a) := by
    rw [← Polynomial.aeval_algHom_apply, bivarSubst_X_one]
  rw [haeval]
  exact aeval_linearForm_alg2MinPoly_mem m I e hDecomp hMin

private theorem ne_zero_and_degree_monomial_one_add_sum
    {N : ℕ} (m₂ : MonomialOrder (Fin 2)) {α : Fin 2 →₀ ℕ}
    {β : Fin N → (Fin 2 →₀ ℕ)} {c : Fin N → k}
    (hβ : ∀ j : Fin N, β j ≺[m₂] α) :
    (monomial α (1 : k) + ∑ j : Fin N, monomial (β j) (c j)) ≠ 0 ∧
      m₂.degree (monomial α (1 : k) + ∑ j : Fin N, monomial (β j) (c j)) = α := by
  classical
  set Q : MvPolynomial (Fin 2) k := ∑ j : Fin N, monomial (β j) (c j)
  have hne : monomial α (1 : k) + Q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff α) h0
    have hQcoeff : Q.coeff α = 0 := by
      simp only [Q, coeff_sum, coeff_monomial]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne_j : β j ≠ α := fun h ↦ (hβ j).ne (congrArg m₂.toSyn h)
      simp [hne_j]
    simp [hQcoeff] at hcoeff
  refine ⟨hne, ?_⟩
  have hdeg_mon : m₂.degree (monomial α (1 : k)) = α := by
    rw [degree_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  rcases eq_or_ne Q 0 with hQ | hQ
  · rw [hQ, add_zero, hdeg_mon]
  · have hmem : Q.coeff (m₂.degree Q) ≠ 0 := mem_support_iff.1 (m₂.degree_mem_support hQ)
    have hex : ∃ j : Fin N, β j = m₂.degree Q := by
      by_contra hno
      push Not at hno
      apply hmem
      simp only [Q, coeff_sum, coeff_monomial]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp only [ite_eq_right_iff]
        exact fun hEq ↦ False.elim (hno j hEq)
    obtain ⟨j, hj⟩ := hex
    have hlt : m₂.degree Q ≺[m₂] m₂.degree (monomial α (1 : k)) := by
      rw [hdeg_mon, ← hj]
      exact hβ j
    rw [m₂.degree_add_of_lt hlt, hdeg_mon]

/-- Bivariate monomial expansion of `alg2MinPoly` embedded via `X 1` ($T$). -/
theorem aeval_X_one_alg2MinPoly_eq {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) :
    Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) (alg2MinPoly m I e L U pivot a) =
      monomial (Finsupp.single 1 d) 1 +
        ∑ j : Fin d,
          monomial (Finsupp.single 1 j.1)
            (alg2RelationCoeffs L U pivot (krylovReprFinSeq m I e a d) j) := by
  rw [alg2MinPoly_def, map_add, map_mul, Polynomial.aeval_C, map_one, one_mul, map_pow,
    Polynomial.aeval_X, map_sum, X_pow_eq_monomial]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    map_pow, Polynomial.aeval_X, X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]

/-- When embedded into $k[x_i, T]$ via `X 1`, `alg2MinPoly` is nonzero and has `MonomialOrder.lex`
leading exponent `Finsupp.single 1 d` ($T^d$). -/
theorem degree_lex_univarToMv_alg2MinPoly {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) :
    Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) (alg2MinPoly m I e L U pivot a) ≠ 0 ∧
      (MonomialOrder.lex : MonomialOrder (Fin 2)).degree
        (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) (alg2MinPoly m I e L U pivot a)) =
        Finsupp.single 1 d := by
  rw [aeval_X_one_alg2MinPoly_eq]
  refine ne_zero_and_degree_monomial_one_add_sum MonomialOrder.lex fun j ↦ ?_
  rw [lex_lt_iff]
  refine ⟨1, fun r hr ↦ ?_, by simp [j.2]⟩
  have hr1 : r ≠ 1 := hr.ne
  simp [hr1.symm]

/-- Any pure power `Finsupp.single 1 r` with `d ≤ r` is divisible by the `lex` leading exponent of
`alg2MinPoly` embedded via `X 1`. -/
theorem degree_lex_univarToMv_alg2MinPoly_le_single_one {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin d) (Fin d) k) (U : Matrix (Fin d) (Fin D) k)
    (pivot : Fin d → Fin D) [Fintype σ] (a : σ → k) {r : ℕ} (hdr : d ≤ r) :
    (MonomialOrder.lex : MonomialOrder (Fin 2)).degree
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) (alg2MinPoly m I e L U pivot a)) ≤
      Finsupp.single 1 r := by
  rw [(degree_lex_univarToMv_alg2MinPoly m I e L U pivot a).2]
  exact Finsupp.single_mono hdr

/-- The bivariate polynomial
$x_i^{\mathrm{seq}(s)_0} T^{\mathrm{seq}(s)_1} +
\sum_{r < s} c_r x_i^{\mathrm{seq}(r)_0} T^{\mathrm{seq}(r)_1} \in k[x_i, T]$
extracted in Section 4.3 (`main.tex:326–327`) when reducing `bivarEchelonVec` at step `s` against
an incremental echelon decomposition `(L, U, pivot)` of steps `< s`. -/
noncomputable def alg2BivarDepPoly {s D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin s) (Fin s) k) (U : Matrix (Fin s) (Fin D) k)
    (pivot : Fin s → Fin D) [Fintype σ] (a : σ → k) (i : σ)
    (seq : ℕ → (Fin 2 →₀ ℕ)) : MvPolynomial (Fin 2) k :=
  monomial (seq s) 1 +
    ∑ r : Fin s,
      monomial (seq r.1)
        (alg2RelationCoeffs L U pivot (bivarEchelonVec m I e a i seq s) r)

theorem alg2BivarDepPoly_def {s D : ℕ} (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin s) (Fin s) k) (U : Matrix (Fin s) (Fin D) k)
    (pivot : Fin s → Fin D) [Fintype σ] (a : σ → k) (i : σ)
    (seq : ℕ → (Fin 2 →₀ ℕ)) :
    alg2BivarDepPoly m I e L U pivot a i seq =
      monomial (seq s) 1 +
        ∑ r : Fin s,
          monomial (seq r.1)
            (alg2RelationCoeffs L U pivot (bivarEchelonVec m I e a i seq s) r) := by
  rfl

/-- **Section 4.3 Bivariate Dependency Soundness (`main.tex:324–327`)**: if `(L, U, pivot)` is an
incremental echelon decomposition of the first `s` vectors `bivarEchelonVec m I e a i seq` and the
`s`-th vector reduces to `0`, then `alg2BivarDepPoly m I e L U pivot a i seq` belongs to
`bivarKernelIdeal I a i` ($I_T \cap k[T, x_i]$). -/
theorem alg2BivarDepPoly_mem_bivarKernelIdeal {s D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin s) (Fin s) k} {U : Matrix (Fin s) (Fin D) k}
    {pivot : Fin s → Fin D} [Fintype σ] {a : σ → k} {i : σ}
    {seq : ℕ → (Fin 2 →₀ ℕ)}
    (hDecomp : IsIncrementalEchelonDecomp (bivarEchelonVec m I e a i seq) L U pivot)
    (hZero : alg2ReducedVec U pivot (bivarEchelonVec m I e a i seq s) = 0) :
    alg2BivarDepPoly m I e L U pivot a i seq ∈ bivarKernelIdeal I a i := by
  rw [mem_bivarKernelIdeal_iff_bivarSubst_mem, ← quotientReprVec_eq_zero_iff (m := m) (I := I),
    alg2BivarDepPoly_def, map_add, map_sum, quotientReprVec_add, quotientReprVec_sum,
    bivarSubst_monomial, one_smul]
  have h1 :
      quotientReprVec m I ((∑ j : σ, C (a j) * X j) ^ (seq s 1) * X i ^ (seq s 0)) =
        bivarMonomialRepr m I a i (seq s) := by
    rw [bivarMonomialRepr_def]
  have hsum :
      (∑ r : Fin s,
        quotientReprVec m I (bivarSubst a i
          (monomial (seq r.1)
            (alg2RelationCoeffs L U pivot (bivarEchelonVec m I e a i seq s) r)))) =
        ∑ r : Fin s,
          alg2RelationCoeffs L U pivot (bivarEchelonVec m I e a i seq s) r •
            bivarMonomialRepr m I a i (seq r.1) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [bivarSubst_monomial, quotientReprVec_smul, ← bivarMonomialRepr_def]
  rw [h1, hsum]
  ext w
  rw [← e.apply_symm_apply w]
  have hred := congrFun (alg2ReducedVec_eq_sum_add hDecomp.mul_prefixRowMatrix pivot
    (bivarEchelonVec m I e a i seq s)) (e.symm w)
  rw [hZero] at hred
  simpa [bivarEchelonVec_apply, add_comm] using hred.symm

/-- When every preceding exponent `seq r.1` ($r < s$) strictly precedes `seq s` in
`MonomialOrder.lex`, `alg2BivarDepPoly` is nonzero with `lex` leading exponent `seq s`. -/
theorem ne_zero_and_degree_lex_alg2BivarDepPoly {s D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    (L : Matrix (Fin s) (Fin s) k) (U : Matrix (Fin s) (Fin D) k)
    (pivot : Fin s → Fin D) [Fintype σ] (a : σ → k) (i : σ)
    {seq : ℕ → (Fin 2 →₀ ℕ)}
    (hlt : ∀ r : Fin s, seq r.1 ≺[MonomialOrder.lex] seq s) :
    alg2BivarDepPoly m I e L U pivot a i seq ≠ 0 ∧
      (MonomialOrder.lex : MonomialOrder (Fin 2)).degree
        (alg2BivarDepPoly m I e L U pivot a i seq) = seq s :=
  ne_zero_and_degree_monomial_one_add_sum MonomialOrder.lex hlt

/-- **Section 4.3 Incremental Echelon Bivariate Gröbner Synthesis (`main.tex:324–329`)**:
given Step 4's minimal polynomial `alg2MinPoly` (of degree `d`) and a set `G` of bivariate
polynomials containing `alg2MinPoly` (embedded via `X 1`) whose remaining elements are
zero-reduction dependencies `alg2BivarDepPoly` from monotone incremental echelon steps, if `S`
indexes linearly independent vectors `bivarMonomialRepr` and every `α ∉ S` is covered either by
`T^d` or by a detected `alg2BivarDepPoly` leading exponent, then `G` is a lexicographic
Gröbner basis of `bivarKernelIdeal I a i`. -/
theorem isGroebnerBasis_lex_bivarKernelIdeal_of_echelon {d D : ℕ}
    (e : Fin D ≃ m.standardMonomials I)
    {L₀ : Matrix (Fin d) (Fin d) k} {U₀ : Matrix (Fin d) (Fin D) k}
    {pivot₀ : Fin d → Fin D} [Fintype σ] {a : σ → k} {i : σ}
    (hMinDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L₀ U₀ pivot₀)
    (hMinZero : alg2ReducedVec U₀ pivot₀ (krylovReprFinSeq m I e a d) = 0)
    {S : Set (Fin 2 →₀ ℕ)}
    (hIndep : LinearIndependent k (fun c : S ↦ bivarMonomialRepr m I a i c.1))
    {G : Set (MvPolynomial (Fin 2) k)}
    (hMinMemG :
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) (alg2MinPoly m I e L₀ U₀ pivot₀ a) ∈ G)
    (hGDep : ∀ g ∈ G,
      g = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k)
          (alg2MinPoly m I e L₀ U₀ pivot₀ a) ∨
        ∃ (s : ℕ) (L : Matrix (Fin s) (Fin s) k) (U : Matrix (Fin s) (Fin D) k)
          (pivot : Fin s → Fin D) (seq : ℕ → (Fin 2 →₀ ℕ)),
          IsIncrementalEchelonDecomp (bivarEchelonVec m I e a i seq) L U pivot ∧
            alg2ReducedVec U pivot (bivarEchelonVec m I e a i seq s) = 0 ∧
            g = alg2BivarDepPoly m I e L U pivot a i seq)
    (hCover : ∀ c : Fin 2 →₀ ℕ, c ∉ S →
      Finsupp.single 1 d ≤ c ∨
        ∃ g ∈ G, g ≠ 0 ∧ (MonomialOrder.lex : MonomialOrder (Fin 2)).degree g ≤ c) :
    (MonomialOrder.lex : MonomialOrder (Fin 2)).IsGroebnerBasis G (bivarKernelIdeal I a i) := by
  refine isGroebnerBasis_lex_of_bivarStaircase m I hIndep ?_ fun c hcS ↦ ?_
  · intro g hg
    rcases hGDep g hg with rfl | ⟨s, L, U, pivot, seq, hDecomp, hZero, rfl⟩
    · exact univarToMv_alg2MinPoly_mem_bivarKernelIdeal m I e i hMinDecomp hMinZero
    · exact alg2BivarDepPoly_mem_bivarKernelIdeal m I e hDecomp hZero
  · rcases hCover c hcS with hdc | hex
    · refine ⟨Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k)
        (alg2MinPoly m I e L₀ U₀ pivot₀ a), hMinMemG, ?_, ?_⟩
      · exact (degree_lex_univarToMv_alg2MinPoly m I e L₀ U₀ pivot₀ a).1
      · rwa [(degree_lex_univarToMv_alg2MinPoly m I e L₀ U₀ pivot₀ a).2]
    · exact hex

end BivariateGroebnerAndInit

end Papers.arxiv_2607_06397
