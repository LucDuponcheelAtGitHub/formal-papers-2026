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

public import PaperLib.FieldTheory.IsAlgClosed.RationalUnivariateRep
public import Mathlib.Algebra.Polynomial.Div
public import Papers.arxiv_2607_06397.MultiplicationMatrices
public import Papers.arxiv_2607_06397.RurCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lexicographic Shape Position and Rational Univariate Representations

This module formalizes lexicographic shape position for zero-dimensional polynomial ideals,
the quotient dimension and multiplicity bridges of Definition 1, the Rational Univariate
Representation (RUR) induced by shape position (wiring `Polynomial.monicSquarefreePart` and the
radical perfect-field specialization), concrete shape-position and errata witnesses, and the
repaired radical equivalence between shape position and injectivity of the last coordinate
(`arXiv:2607.06397v2`, Section 2.1, lines 95–113), proved under standard Lean axioms.

## Main declarations

* `univarToMv`: the `k`-algebra embedding $k[T] \to k[x_\sigma]$ mapping $T \mapsto x_n$, with
  coefficient, support, injectivity, degree, leading-coefficient, evaluation, and rename API
  (`univarToMv_def`, `univarToMv_X`, `univarToMv_C`, `univarToMv_monomial`,
  `coeff_univarToMv_single`, `coeff_univarToMv_of_ne_single`, `eq_single_of_mem_support_univarToMv`,
  `apply_eq_zero_of_mem_support_univarToMv`, `coeff_mem_support_of_mem_support_univarToMv`,
  `univarToMv_injective`, `univarToMv_eq_zero_iff`, `degree_univarToMv`, `leadingCoeff_univarToMv`,
  `monic_univarToMv_iff`, `aeval_univarToMv`, `eval_univarToMv`, `rename_univarToMv`).
* `shapeCoordGen`, `shapeBasis`, `IsInShapePosition`: coordinate generators
  $x_i - g_i(x_n)$ (`shapeCoordGen_def`, `aeval_shapeCoordGen`, `eval_shapeCoordGen`,
  `rename_shapeCoordGen`), the shape generating set (`shapeBasis_def`, `mem_shapeBasis_iff`), and
  the lexicographic shape-position predicate (Section 2.1, Definition 1).
* Gröbner and ideal characterizations: `dvd_aeval_of_mem_span_shapeBasis`,
  `univarToMv_mem_span_shapeBasis_iff`, `single_lt_lex_single_of_lt`, `degree_lex_shapeCoordGen`,
  `monic_lex_shapeCoordGen`, `isGroebnerBasis_shapeBasis`, `isReducedGroebnerBasis_shapeBasis`,
  `isInShapePosition_span_shapeBasis`, `IsInShapePosition.ideal_eq_span`,
  `IsInShapePosition.univarToMv_mem_iff_dvd`,
  `eq_span_shapeBasis_of_subset_of_univarToMv_mem_imp_dvd`,
  `IsInShapePosition.standardMonomials_eq`, `standardMonomials_span_shapeBasis`.
* Definition 1 dimension and multiplicity bridges:
  `IsInShapePosition.finite_standardMonomials`, `IsInShapePosition.ncard_standardMonomials`,
  `IsInShapePosition.finiteDimensional`, `IsInShapePosition.ne_top`,
  `IsInShapePosition.natDegree_eq_finrank`, `IsInShapePosition.ncard_zeroLocus_le_natDegree`,
  `IsInShapePosition.squarefree_of_isRadical`,
  `IsInShapePosition.ncard_zeroLocus_eq_natDegree_of_isRadical`.
* RUR parametrization from shape position: `shapeRurCoord`, `shapeRurCoord_def`,
  `aeval_shapeRurCoord_of_aeval_eq_zero`, `rurPoint_shapeRurCoord_of_aeval_eq_zero`,
  `IsInShapePosition.mem_zeroLocus_iff`, `IsInShapePosition.injOn_eval_last`,
  `IsInShapePosition.zeroLocusEquivRoots`, `IsInShapePosition.coe_zeroLocusEquivRoots_apply`,
  `IsInShapePosition.coe_zeroLocusEquivRoots_symm_apply`,
  `IsInShapePosition.isRationalUnivariateRepr`, `IsInShapePosition.isRationalUnivariateRepr_self`,
  `monicSquarefreePart_dvd`, `IsInShapePosition.isRationalUnivariateRepr_monicSquarefreePart`,
  `IsInShapePosition.isRationalUnivariateRepr_of_isRadical`.
* Concrete witnesses, counterexample witnesses, and repaired converse:
  `shapeBasis_eq_shapeExampleBasis`, `isInShapePosition_shapeExampleIdeal`,
  `isRationalUnivariateRepr_shapeExampleIdeal`,
  `not_isRationalUnivariateRepr_neg_of_shapeExampleIdeal`,
  `not_isRationalUnivariateRepr_all_neg_of_shapeExampleIdeal`,
  `eq_X_of_degree_lt_of_X_sub_univarToMv_mem`,
  `nonRadicalShapeIdeal`, `isInShapePosition_nonRadicalShapeIdeal`,
  `not_isRationalUnivariateRepr_self_of_nonRadical`, `nonRadicalNotShapeIdeal`,
  `finiteDimensional_quotient_nonRadicalNotShapeIdeal`, `nonRadicalNotShapeIdeal_ne_top`,
  `injOn_last_zeroLocus_nonRadicalNotShapeIdeal`,
  `not_exists_isInShapePosition_of_injOn_last_nonRadical`, and
  `injOn_last_iff_exists_isInShapePosition_of_isRadical`.

## Source correspondence

* Section 2.1 (lines 95–113):
  * Lines 97–109, Definition 1: `shapeCoordGen`, `shapeBasis`,
    `IsInShapePosition`, `isReducedGroebnerBasis_shapeBasis`,
    `IsInShapePosition.natDegree_eq_finrank`, `IsInShapePosition.ncard_zeroLocus_le_natDegree`,
    `IsInShapePosition.ncard_zeroLocus_eq_natDegree_of_isRadical`.
  * Line 111 (RUR from shape position): `shapeRurCoord`,
    `IsInShapePosition.isRationalUnivariateRepr`, `IsInShapePosition.isRationalUnivariateRepr_self`,
    `IsInShapePosition.isRationalUnivariateRepr_monicSquarefreePart`,
    `IsInShapePosition.isRationalUnivariateRepr_of_isRadical`.
  * Line 112 (shape position vs. injectivity of $x_n$): `IsInShapePosition.injOn_eval_last` and
    the repaired radical characterization `injOn_last_iff_exists_isInShapePosition_of_isRadical`.
-/

public section

namespace Papers.arxiv_2607_06397

open scoped Matrix MonomialOrder
open MvPolynomial MonomialOrder

section UnivarToMv

variable {σ k K : Type*}

/-- The `k`-algebra embedding $k[T] \to k[x_\sigma]$ mapping the univariate indeterminate $T$ to
`X x_n`. -/
noncomputable def univarToMv [CommSemiring k] (x_n : σ) :
    Polynomial k →ₐ[k] MvPolynomial σ k :=
  Polynomial.aeval (X x_n : MvPolynomial σ k)

/-- Definitional expansion of `univarToMv`. -/
theorem univarToMv_def [CommSemiring k] (x_n : σ) :
    univarToMv x_n = Polynomial.aeval (X x_n : MvPolynomial σ k) := by rfl

/-- Evaluating `univarToMv x_n` on `Polynomial.X` yields `X x_n`. -/
@[simp, grind =]
theorem univarToMv_X [CommSemiring k] (x_n : σ) :
    univarToMv x_n (Polynomial.X : Polynomial k) = X x_n := by
  simp [univarToMv_def]

/-- Evaluating `univarToMv x_n` on `Polynomial.C c` yields `C c`. -/
@[simp, grind =]
theorem univarToMv_C [CommSemiring k] (x_n : σ) (c : k) :
    univarToMv x_n (Polynomial.C c) = C c := by
  simp [univarToMv_def]

/-- Evaluating `univarToMv x_n` on a univariate monomial produces the multivariate monomial at
`Finsupp.single x_n d`. -/
theorem univarToMv_monomial [CommSemiring k] (x_n : σ) (d : ℕ) (c : k) :
    univarToMv x_n (Polynomial.monomial d c) = monomial (Finsupp.single x_n d) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToMv_C, univarToMv_X,
    X, monomial_pow, one_pow, C_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The coefficient of `univarToMv x_n p` at `Finsupp.single x_n d` equals `p.coeff d`. -/
@[simp, grind =]
theorem coeff_univarToMv_single [CommSemiring k] (x_n : σ) (p : Polynomial k) (d : ℕ) :
    (univarToMv x_n p).coeff (Finsupp.single x_n d) = p.coeff d := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [univarToMv_monomial, coeff_monomial, Polynomial.coeff_monomial]
    by_cases hnd : n = d
    · subst hnd; simp
    · have hne : Finsupp.single x_n n ≠ Finsupp.single x_n d :=
        fun h ↦ hnd (Finsupp.single_injective x_n h)
      simp [hnd, hne]

/-- Every coefficient of `univarToMv x_n p` at a non-pure-power exponent in `x_n` is zero. -/
theorem coeff_univarToMv_of_ne_single [CommSemiring k] (x_n : σ) (p : Polynomial k)
    {c : σ →₀ ℕ} (hc : c ≠ Finsupp.single x_n (c x_n)) :
    (univarToMv x_n p).coeff c = 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [univarToMv_monomial, coeff_monomial, ite_eq_right_iff]
    rintro rfl
    exact (hc (by simp)).elim

/-- Any exponent in the support of `univarToMv x_n p` is a pure power of `x_n`. -/
theorem eq_single_of_mem_support_univarToMv [CommSemiring k] {x_n : σ} {p : Polynomial k}
    {c : σ →₀ ℕ} (hc : c ∈ (univarToMv x_n p).support) :
    c = Finsupp.single x_n (c x_n) := by
  by_contra hne
  exact (mem_support_iff.1 hc) (coeff_univarToMv_of_ne_single x_n p hne)

/-- Exponents in the support of `univarToMv x_n p` vanish at every index `i ≠ x_n`. -/
theorem apply_eq_zero_of_mem_support_univarToMv [CommSemiring k] {x_n : σ} {p : Polynomial k}
    {c : σ →₀ ℕ} (hc : c ∈ (univarToMv x_n p).support) {i : σ} (hi : i ≠ x_n) :
    c i = 0 := by
  conv_lhs => rw [eq_single_of_mem_support_univarToMv hc]
  simp [hi.symm]

/-- If `c` is in the support of `univarToMv x_n p`, then `c x_n` is in `p.support`. -/
theorem coeff_mem_support_of_mem_support_univarToMv [CommSemiring k] {x_n : σ}
    {p : Polynomial k} {c : σ →₀ ℕ} (hc : c ∈ (univarToMv x_n p).support) :
    c x_n ∈ p.support := by
  rw [Polynomial.mem_support_iff, ← coeff_univarToMv_single x_n p (c x_n),
    ← eq_single_of_mem_support_univarToMv hc]
  exact mem_support_iff.1 hc

/-- The univariate embedding `univarToMv x_n` is injective. -/
theorem univarToMv_injective [CommSemiring k] (x_n : σ) :
    Function.Injective (univarToMv x_n : Polynomial k →ₐ[k] MvPolynomial σ k) := by
  intro p q hpq
  ext d
  simpa using congrArg (fun f : MvPolynomial σ k ↦ f.coeff (Finsupp.single x_n d)) hpq

/-- `univarToMv x_n p = 0` if and only if `p = 0`. -/
@[simp]
theorem univarToMv_eq_zero_iff [CommSemiring k] (x_n : σ) (p : Polynomial k) :
    univarToMv x_n p = 0 ↔ p = 0 :=
  map_eq_zero_iff (univarToMv x_n) (univarToMv_injective x_n)

/-- The `m`-leading exponent of `univarToMv x_n p` is `Finsupp.single x_n p.natDegree`. -/
@[simp, grind =]
theorem degree_univarToMv [CommSemiring k] (m : MonomialOrder σ) (x_n : σ) (p : Polynomial k) :
    m.degree (univarToMv x_n p) = Finsupp.single x_n p.natDegree := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree ?_))
  · have hc_le : c x_n ≤ p.natDegree :=
      Polynomial.le_natDegree_of_mem_supp _ (coeff_mem_support_of_mem_support_univarToMv hc)
    rw [eq_single_of_mem_support_univarToMv hc]
    exact m.toSyn_monotone (Finsupp.single_mono hc_le)
  · rw [mem_support_iff, coeff_univarToMv_single, ← Polynomial.leadingCoeff,
      Polynomial.leadingCoeff_ne_zero]
    exact hp

/-- The `m`-leading coefficient of `univarToMv x_n p` equals `p.leadingCoeff`. -/
@[simp, grind =]
theorem leadingCoeff_univarToMv [CommSemiring k] (m : MonomialOrder σ) (x_n : σ)
    (p : Polynomial k) :
    m.leadingCoeff (univarToMv x_n p) = p.leadingCoeff := by
  rw [MonomialOrder.leadingCoeff, degree_univarToMv, coeff_univarToMv_single,
    Polynomial.leadingCoeff]

/-- `univarToMv x_n p` is `m`-monic if and only if `p` is monic. -/
@[simp]
theorem monic_univarToMv_iff [CommSemiring k] (m : MonomialOrder σ) (x_n : σ)
    (p : Polynomial k) :
    m.Monic (univarToMv x_n p) ↔ p.Monic := by
  rw [MonomialOrder.Monic, Polynomial.Monic, leadingCoeff_univarToMv]

/-- Evaluating `univarToMv x_n p` via `MvPolynomial.aeval x` equals `Polynomial.aeval (x x_n) p`. -/
@[simp, grind =]
theorem aeval_univarToMv [CommSemiring k] [CommSemiring K] [Algebra k K]
    (x_n : σ) (x : σ → K) (p : Polynomial k) :
    aeval x (univarToMv x_n p) = Polynomial.aeval (x x_n) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp

/-- Evaluating `univarToMv x_n p` via `MvPolynomial.eval x` equals `Polynomial.eval (x x_n) p`. -/
@[simp, grind =]
theorem eval_univarToMv [CommSemiring k] (x_n : σ) (x : σ → k) (p : Polynomial k) :
    eval x (univarToMv x_n p) = Polynomial.eval (x x_n) p :=
  aeval_univarToMv x_n x p

/-- Renaming variables commutes with `univarToMv`. -/
@[simp]
theorem rename_univarToMv {τ : Type*} [CommSemiring k] (e : σ → τ) (x_n : σ)
    (p : Polynomial k) :
    rename e (univarToMv x_n p) = univarToMv (e x_n) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp

end UnivarToMv

section ShapePosition

variable {σ k K : Type*}

/-- The coordinate shape generator $x_i - g_i(x_n) \in k[x_\sigma]$ associated to a coordinate
polynomial `g_coord i : Polynomial k` and distinguished last variable `x_n : σ`. -/
noncomputable def shapeCoordGen [CommRing k] (x_n : σ) (g_coord : σ → Polynomial k)
    (i : σ) : MvPolynomial σ k :=
  X i - univarToMv x_n (g_coord i)

/-- Definitional expansion of `shapeCoordGen`. -/
theorem shapeCoordGen_def [CommRing k] (x_n : σ) (g_coord : σ → Polynomial k) (i : σ) :
    shapeCoordGen x_n g_coord i = X i - univarToMv x_n (g_coord i) := by rfl

/-- Evaluating `shapeCoordGen x_n g_coord i` at `x : σ → K` via `MvPolynomial.aeval`. -/
@[simp, grind =]
theorem aeval_shapeCoordGen [CommRing k] [CommRing K] [Algebra k K]
    (x_n : σ) (g_coord : σ → Polynomial k) (i : σ) (x : σ → K) :
    aeval x (shapeCoordGen x_n g_coord i) =
      x i - Polynomial.aeval (x x_n) (g_coord i) := by
  simp [shapeCoordGen_def]

/-- Evaluating `shapeCoordGen x_n g_coord i` at `x : σ → k` via `MvPolynomial.eval`. -/
@[simp, grind =]
theorem eval_shapeCoordGen [CommRing k] (x_n : σ) (g_coord : σ → Polynomial k)
    (i : σ) (x : σ → k) :
    eval x (shapeCoordGen x_n g_coord i) =
      x i - Polynomial.eval (x x_n) (g_coord i) := by
  simp [shapeCoordGen_def]

/-- Renaming variables maps `shapeCoordGen x_n g_coord i` to `X (e i) - univarToMv (e x_n) _`. -/
@[simp]
theorem rename_shapeCoordGen {τ : Type*} [CommRing k] (e : σ → τ) (x_n : σ)
    (g_coord : σ → Polynomial k) (i : σ) :
    rename e (shapeCoordGen x_n g_coord i) = X (e i) - univarToMv (e x_n) (g_coord i) := by
  simp [shapeCoordGen_def]

/-- The shape-position generating set
$$G = \{g(x_n)\} \cup \{x_i - g_i(x_n) \mid i \neq x_n\} \subseteq k[x_\sigma]$$
(`arXiv:2607.06397v2`, Section 2.1, Definition 1). -/
noncomputable def shapeBasis [CommRing k] (x_n : σ) (g : Polynomial k)
    (g_coord : σ → Polynomial k) : Set (MvPolynomial σ k) :=
  insert (univarToMv x_n g) ((shapeCoordGen x_n g_coord) '' {i : σ | i ≠ x_n})

/-- Definitional expansion of `shapeBasis`. -/
theorem shapeBasis_def [CommRing k] (x_n : σ) (g : Polynomial k)
    (g_coord : σ → Polynomial k) :
    shapeBasis x_n g g_coord =
      insert (univarToMv x_n g) ((shapeCoordGen x_n g_coord) '' {i : σ | i ≠ x_n}) := by rfl

/-- Membership characterization for `shapeBasis`. -/
@[simp]
theorem mem_shapeBasis_iff [CommRing k] {x_n : σ} {g : Polynomial k}
    {g_coord : σ → Polynomial k} {p : MvPolynomial σ k} :
    p ∈ shapeBasis x_n g g_coord ↔
      p = univarToMv x_n g ∨ ∃ i ≠ x_n, shapeCoordGen x_n g_coord i = p := by
  simp [shapeBasis_def]

/-- An ideal `I : Ideal (MvPolynomial σ k)` is in *shape position* with respect to the maximal
index `x_n : σ` (which is the smallest variable under `MonomialOrder.lex`), with defining
univariate polynomial `g : Polynomial k` and coordinate polynomials `g_coord : σ → Polynomial k`
(`arXiv:2607.06397v2`, Section 2.1, Definition 1), if:
1. `∀ i : σ, i ≤ x_n` ($x_n \prec_{\mathrm{lex}} x_i$ for all $i \neq x_n$);
2. `g` is monic of degree $D = \mathrm{natDegree}(g) \ge 1$;
3. for every $i \neq x_n$, $\deg(g_i) < \deg(g)$, and $g_{x_n}(T) = T$;
4. `shapeBasis x_n g g_coord` is the reduced monic lexicographic Gröbner basis of `I`. -/
structure IsInShapePosition [LinearOrder σ] [WellFoundedGT σ] [CommRing k]
    (x_n : σ) (I : Ideal (MvPolynomial σ k)) (g : Polynomial k)
    (g_coord : σ → Polynomial k) : Prop where
  /-- The variable `x_n` is maximal in `σ`, hence smallest under `MonomialOrder.lex`. -/
  le_last : ∀ i : σ, i ≤ x_n
  /-- The univariate polynomial `g` is monic. -/
  monic_poly : g.Monic
  /-- The univariate polynomial `g` has degree at least `1`. -/
  one_le_natDegree : 1 ≤ g.natDegree
  /-- Each coordinate polynomial `g_coord i` for `i ≠ x_n` has degree strictly less than
  `g.degree`. -/
  degree_coord_lt : ∀ i ≠ x_n, (g_coord i).degree < g.degree
  /-- The coordinate polynomial at `x_n` is `Polynomial.X`. -/
  coord_last : g_coord x_n = Polynomial.X
  /-- The shape generators `shapeBasis x_n g g_coord` form the reduced monic lexicographic
  Gröbner basis of `I`. -/
  isReducedGroebnerBasis :
    (MonomialOrder.lex : MonomialOrder σ).IsReducedGroebnerBasis (shapeBasis x_n g g_coord) I

section ShapeAlgebra

variable [CommRing k]

private theorem single_le_iff {i : σ} {m : ℕ} {c : σ →₀ ℕ} :
    Finsupp.single i m ≤ c ↔ m ≤ c i := by
  classical
  refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simpa using h
  · simp [hji]

private theorem eq_single_and_lt_of_forall_not_single_le {x_n : σ} {d : ℕ} {c : σ →₀ ℕ}
    (hcoord : ∀ i ≠ x_n, ¬ Finsupp.single i 1 ≤ c)
    (hlast : ¬ Finsupp.single x_n d ≤ c) :
    c = Finsupp.single x_n (c x_n) ∧ c x_n < d := by
  classical
  refine ⟨?_, ?_⟩
  · ext i
    rcases eq_or_ne i x_n with rfl | hi
    · simp
    · have hni : ¬ 1 ≤ c i := by rw [← single_le_iff]; exact hcoord i hi
      have hci : c i = 0 := by omega
      simp [hci, hi.symm]
  · have hnd : ¬ d ≤ c x_n := by rw [← single_le_iff]; exact hlast
    omega

private theorem aeval_coord_univarToMv {x_n : σ} {g_coord : σ → Polynomial k}
    (hlast : g_coord x_n = Polynomial.X) (p : Polynomial k) :
    aeval g_coord (univarToMv x_n p) = p := by
  rw [aeval_univarToMv, hlast, Polynomial.aeval_X_left_apply]

private theorem aeval_coord_shapeCoordGen {x_n : σ} {g_coord : σ → Polynomial k}
    (hlast : g_coord x_n = Polynomial.X) (i : σ) :
    aeval g_coord (shapeCoordGen x_n g_coord i) = 0 := by
  rw [shapeCoordGen_def, map_sub, aeval_X, aeval_coord_univarToMv hlast, sub_self]

/-- Evaluating any `f ∈ Ideal.span (shapeBasis x_n g g_coord)` at `g_coord` produces a multiple of
`g`. -/
theorem dvd_aeval_of_mem_span_shapeBasis {x_n : σ} {g : Polynomial k}
    {g_coord : σ → Polynomial k} (hlast : g_coord x_n = Polynomial.X)
    {f : MvPolynomial σ k} (hf : f ∈ Ideal.span (shapeBasis x_n g g_coord)) :
    g ∣ aeval g_coord f := by
  rw [← Ideal.mem_span_singleton]
  have hle : Ideal.span (shapeBasis x_n g g_coord) ≤
      (Ideal.span ({g} : Set (Polynomial k))).comap (aeval g_coord).toRingHom := by
    rw [Ideal.span_le]
    rintro p hp
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases mem_shapeBasis_iff.1 hp with rfl | ⟨i, _, rfl⟩
    · rw [aeval_coord_univarToMv hlast]; exact Ideal.subset_span (Set.mem_singleton g)
    · rw [aeval_coord_shapeCoordGen hlast]; exact Ideal.zero_mem _
  exact hle hf

/-- A univariate polynomial `p(x_n)` belongs to `Ideal.span (shapeBasis x_n g g_coord)` (when
`g_coord x_n = Polynomial.X`) if and only if `g ∣ p`. -/
theorem univarToMv_mem_span_shapeBasis_iff {x_n : σ} {g : Polynomial k}
    {g_coord : σ → Polynomial k} (hlast : g_coord x_n = Polynomial.X) (p : Polynomial k) :
    univarToMv x_n p ∈ Ideal.span (shapeBasis x_n g g_coord) ↔ g ∣ p := by
  refine ⟨fun h ↦ by simpa [aeval_coord_univarToMv hlast] using
      dvd_aeval_of_mem_span_shapeBasis hlast h, fun ⟨q, hq⟩ ↦ ?_⟩
  rw [hq, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (mem_shapeBasis_iff.2 (Or.inl rfl)))

private theorem exists_univarToMv_of_support_subset {x_n : σ} {g : Polynomial k}
    (hdeg_g : 1 ≤ g.natDegree) {r : MvPolynomial σ k}
    (hsupp : ∀ c ∈ r.support, (∀ i ≠ x_n, ¬ Finsupp.single i 1 ≤ c) ∧
      ¬ Finsupp.single x_n g.natDegree ≤ c) :
    ∃ q : Polynomial k, q.degree < g.degree ∧ r = univarToMv x_n q := by
  classical
  let q : Polynomial k :=
    ∑ m ∈ Finset.range g.natDegree, Polynomial.monomial m (r.coeff (Finsupp.single x_n m))
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hdeg_g
  refine ⟨q, ?_, ?_⟩
  · rw [Polynomial.degree_eq_natDegree hg0]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe g.natDegree)).2 fun m hm ↦ ?_
    exact (Polynomial.degree_monomial_le m _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hm))
  · ext c
    rw [map_sum]; simp_rw [univarToMv_monomial]; rw [coeff_sum]
    by_cases hc : c = Finsupp.single x_n (c x_n) ∧ c x_n < g.natDegree
    · rcases hc with ⟨hc_eq, hc_lt⟩
      rw [Finset.sum_eq_single (c x_n)]
      · conv_lhs => rw [hc_eq]
        simp [coeff_monomial, hc_eq.symm]
      · intro m _ hm
        rw [coeff_monomial, ite_eq_right_iff]
        intro hcm
        exact (hm (by simpa using congrArg (fun d : σ →₀ ℕ ↦ d x_n) hcm)).elim
      · intro hnot; exact (hnot (Finset.mem_range.2 hc_lt)).elim
    · have hnot_supp : c ∉ r.support := fun hcr ↦
        hc (eq_single_and_lt_of_forall_not_single_le (hsupp c hcr).1 (hsupp c hcr).2)
      rw [notMem_support_iff.1 hnot_supp, eq_comm]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [coeff_monomial, ite_eq_right_iff]
      rintro rfl
      exact (hc ⟨by simp, by simpa using Finset.mem_range.1 hm⟩).elim

end ShapeAlgebra

section LexShapeBasis

variable [LinearOrder σ] [WellFoundedGT σ] [CommRing k]

/-- If `i < x_n`, then every pure power `Finsupp.single x_n d` strictly precedes `Finsupp.single
i 1` in `MonomialOrder.lex`. -/
theorem single_lt_lex_single_of_lt {i x_n : σ} (hi : i < x_n) (d : ℕ) :
    (Finsupp.single x_n d : σ →₀ ℕ) ≺[lex] Finsupp.single i 1 := by
  rw [lex_lt_iff]
  refine ⟨i, fun j hji ↦ ?_, by simp [hi.ne.symm]⟩
  have hjxn : j ≠ x_n := (hji.trans hi).ne
  simp [hjxn.symm, hji.ne.symm]

/-- For `i < x_n`, the lexicographic leading exponent of `shapeCoordGen x_n g_coord i` is
`Finsupp.single i 1`. -/
@[simp, grind =]
theorem degree_lex_shapeCoordGen [Nontrivial k] (g_coord : σ → Polynomial k)
    {i x_n : σ} (hi : i < x_n) :
    lex.degree (shapeCoordGen x_n g_coord i) = Finsupp.single i 1 := by
  rw [shapeCoordGen_def, lex.degree_sub_of_lt, lex.degree_X]
  rw [degree_univarToMv, lex.degree_X]; exact single_lt_lex_single_of_lt hi _

/-- For `i < x_n`, `shapeCoordGen x_n g_coord i` is lexicographically monic. -/
theorem monic_lex_shapeCoordGen [Nontrivial k] (g_coord : σ → Polynomial k)
    {i x_n : σ} (hi : i < x_n) :
    lex.Monic (shapeCoordGen x_n g_coord i) := by
  rw [shapeCoordGen_def, MonomialOrder.Monic, lex.leadingCoeff_sub_of_lt, lex.leadingCoeff_X]
  rw [degree_univarToMv, lex.degree_X]; exact single_lt_lex_single_of_lt hi _

private theorem isRemainder_zero_of_univarToMv_dvd [Nontrivial k] {x_n : σ}
    (hx_n : ∀ i : σ, i ≤ x_n) {g : Polynomial k} (hg : g.Monic) (hdeg_g : 1 ≤ g.natDegree)
    (g_coord : σ → Polynomial k) (f : MvPolynomial σ k)
    (hdvd : ∀ q : Polynomial k,
      f - univarToMv x_n q ∈ Ideal.span (shapeBasis x_n g g_coord) → g ∣ q) :
    (MonomialOrder.lex : MonomialOrder σ).IsRemainder f (shapeBasis x_n g g_coord) 0 := by
  have hu : ∀ b ∈ shapeBasis x_n g g_coord, b ≠ 0 → IsUnit (lex.leadingCoeff b) := by
    rintro b hb -
    rcases mem_shapeBasis_iff.1 hb with rfl | ⟨i, hi, rfl⟩
    · rw [((monic_univarToMv_iff lex x_n g).2 hg).leadingCoeff_eq_one]; exact isUnit_one
    · rw [(monic_lex_shapeCoordGen g_coord (lt_of_le_of_ne (hx_n i) hi)).leadingCoeff_eq_one]
      exact isUnit_one
  obtain ⟨r, hr⟩ := lex.exists_isRemainder hu f
  have hsupp : ∀ c ∈ r.support, (∀ i ≠ x_n, ¬ Finsupp.single i 1 ≤ c) ∧
      ¬ Finsupp.single x_n g.natDegree ≤ c := by
    refine fun c hc ↦ ⟨fun i hi ↦ ?_, ?_⟩
    · have hilt : i < x_n := lt_of_le_of_ne (hx_n i) hi
      rw [← degree_lex_shapeCoordGen (k := k) g_coord hilt]
      exact hr.not_degree_le hc (mem_shapeBasis_iff.2 (Or.inr ⟨i, hi, rfl⟩))
        (monic_lex_shapeCoordGen g_coord hilt).ne_zero
    · rw [← degree_univarToMv lex x_n g]
      exact hr.not_degree_le hc (mem_shapeBasis_iff.2 (Or.inl rfl))
        ((monic_univarToMv_iff lex x_n g).2 hg).ne_zero
  obtain ⟨q, hq_deg, rfl⟩ := exists_univarToMv_of_support_subset hdeg_g hsupp
  obtain ⟨p, hp⟩ := hdvd q hr.sub_mem_span
  have hq0 : q = 0 := by
    by_contra hq0
    have hp0 : p ≠ 0 := right_ne_zero_of_mul (hp ▸ hq0)
    have hle : g.degree ≤ q.degree := by
      rw [hp, mul_comm, hg.degree_mul, Polynomial.degree_eq_natDegree hg.ne_zero,
        Polynomial.degree_eq_natDegree hp0]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact not_le_of_gt hq_deg hle
  simpa [hq0] using hr

/-- If `x_n` is maximal in `σ`, `g` is monic of degree `≥ 1`, and `g_coord x_n = Polynomial.X`,
then `shapeBasis x_n g g_coord` is a lexicographic Gröbner basis of the ideal it spans. -/
theorem isGroebnerBasis_shapeBasis [Nontrivial k] {x_n : σ} (hx_n : ∀ i : σ, i ≤ x_n)
    {g : Polynomial k} (hg : g.Monic) (hdeg_g : 1 ≤ g.natDegree)
    {g_coord : σ → Polynomial k} (hlast : g_coord x_n = Polynomial.X) :
    (MonomialOrder.lex : MonomialOrder σ).IsGroebnerBasis
      (shapeBasis x_n g g_coord) (Ideal.span (shapeBasis x_n g g_coord)) := by
  rw [isGroebnerBasis_iff_isRemainder_zero]
  refine ⟨Ideal.subset_span, fun f hf ↦
    isRemainder_zero_of_univarToMv_dvd hx_n hg hdeg_g g_coord f fun q hfq ↦ ?_⟩
  exact (univarToMv_mem_span_shapeBasis_iff hlast q).1
    (by simpa using (Ideal.span (shapeBasis x_n g g_coord)).sub_mem hf hfq)

/-- If `x_n` is maximal in `σ`, `g` is monic of degree `≥ 1`, `∀ i ≠ x_n, (g_coord i).degree <
g.degree`, and `g_coord x_n = Polynomial.X`, then `shapeBasis x_n g g_coord` is the reduced
monic lexicographic Gröbner basis of `Ideal.span (shapeBasis x_n g g_coord)`. -/
theorem isReducedGroebnerBasis_shapeBasis [Nontrivial k] {x_n : σ} (hx_n : ∀ i : σ, i ≤ x_n)
    {g : Polynomial k} (hg : g.Monic) (hdeg_g : 1 ≤ g.natDegree)
    {g_coord : σ → Polynomial k} (hdeg_coord : ∀ i ≠ x_n, (g_coord i).degree < g.degree)
    (hlast : g_coord x_n = Polynomial.X) :
    (MonomialOrder.lex : MonomialOrder σ).IsReducedGroebnerBasis
      (shapeBasis x_n g g_coord) (Ideal.span (shapeBasis x_n g g_coord)) where
  isGroebnerBasis := isGroebnerBasis_shapeBasis hx_n hg hdeg_g hlast
  ne_zero := by
    rintro b hb
    rcases mem_shapeBasis_iff.1 hb with rfl | ⟨i, hi, rfl⟩
    · exact ((monic_univarToMv_iff lex x_n g).2 hg).ne_zero
    · exact (monic_lex_shapeCoordGen g_coord (lt_of_le_of_ne (hx_n i) hi)).ne_zero
  monic := by
    rintro b hb
    rcases mem_shapeBasis_iff.1 hb with rfl | ⟨i, hi, rfl⟩
    · exact (monic_univarToMv_iff lex x_n g).2 hg
    · exact monic_lex_shapeCoordGen g_coord (lt_of_le_of_ne (hx_n i) hi)
  not_degree_le := by
    classical
    rintro b₁ hb₁ c hc b₂ hb₂ hne
    rcases mem_shapeBasis_iff.1 hb₁ with rfl | ⟨i, hi, rfl⟩ <;>
      rcases mem_shapeBasis_iff.1 hb₂ with rfl | ⟨j, hj, rfl⟩
    · exact (hne rfl).elim
    · rw [degree_lex_shapeCoordGen g_coord (lt_of_le_of_ne (hx_n j) hj), single_le_iff,
        apply_eq_zero_of_mem_support_univarToMv hc hj]; omega
    · rw [degree_univarToMv, single_le_iff]; rw [shapeCoordGen_def] at hc
      rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hcX | hcu
      · rw [X] at hcX; rw [Finset.mem_singleton.1 (support_monomial_subset hcX)]
        simp [hi.symm]; omega
      · have hmem : c x_n ∈ (g_coord i).support :=
          coeff_mem_support_of_mem_support_univarToMv hcu
        have hlt_deg : (c x_n : WithBot ℕ) < g.degree :=
          (Polynomial.le_degree_of_mem_supp (c x_n) hmem).trans_lt (hdeg_coord i hi)
        rw [Polynomial.degree_eq_natDegree hg.ne_zero] at hlt_deg
        exact not_le.2 (WithBot.coe_lt_coe.1 hlt_deg)
    · have hij : j ≠ i := fun h ↦ hne (h ▸ rfl)
      rw [degree_lex_shapeCoordGen g_coord (lt_of_le_of_ne (hx_n j) hj), single_le_iff]
      rw [shapeCoordGen_def] at hc
      rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hcX | hcu
      · rw [X] at hcX; rw [Finset.mem_singleton.1 (support_monomial_subset hcX)]
        simp [hij.symm]
      · rw [apply_eq_zero_of_mem_support_univarToMv hcu hj]; omega

/-- Any ideal spanned by `shapeBasis x_n g g_coord` with maximal `x_n`, monic `g` of degree
`≥ 1`, `∀ i ≠ x_n, (g_coord i).degree < g.degree`, and `g_coord x_n = Polynomial.X` is in
shape position. -/
theorem isInShapePosition_span_shapeBasis [Nontrivial k] {x_n : σ} (hx_n : ∀ i : σ, i ≤ x_n)
    {g : Polynomial k} (hg : g.Monic) (hdeg_g : 1 ≤ g.natDegree)
    {g_coord : σ → Polynomial k} (hdeg_coord : ∀ i ≠ x_n, (g_coord i).degree < g.degree)
    (hlast : g_coord x_n = Polynomial.X) :
    IsInShapePosition x_n (Ideal.span (shapeBasis x_n g g_coord)) g g_coord where
  le_last := hx_n
  monic_poly := hg
  one_le_natDegree := hdeg_g
  degree_coord_lt := hdeg_coord
  coord_last := hlast
  isReducedGroebnerBasis :=
    isReducedGroebnerBasis_shapeBasis hx_n hg hdeg_g hdeg_coord hlast

/-- An ideal `I` in shape position with respect to `(x_n, g, g_coord)` is spanned by
`shapeBasis x_n g g_coord`. -/
theorem IsInShapePosition.ideal_eq_span {x_n : σ} {I : Ideal (MvPolynomial σ k)}
    {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    I = Ideal.span (shapeBasis x_n g g_coord) :=
  h.isReducedGroebnerBasis.isGroebnerBasis.ideal_eq_span

/-- In an ideal `I` in shape position with respect to `(x_n, g, g_coord)`, a univariate
polynomial `univarToMv x_n p` belongs to `I` if and only if `g ∣ p`. -/
theorem IsInShapePosition.univarToMv_mem_iff_dvd {x_n : σ} {I : Ideal (MvPolynomial σ k)}
    {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) (p : Polynomial k) :
    univarToMv x_n p ∈ I ↔ g ∣ p := by
  rw [h.ideal_eq_span, univarToMv_mem_span_shapeBasis_iff h.coord_last]

/-- Criterion for an ideal `I` to coincide with `Ideal.span (shapeBasis x_n g g_coord)`:
`I` equals the shape ideal if `shapeBasis x_n g g_coord ⊆ I` and every univariate polynomial
`univarToMv x_n q ∈ I` is divisible by `g`. -/
theorem eq_span_shapeBasis_of_subset_of_univarToMv_mem_imp_dvd [Nontrivial k]
    {x_n : σ} (hx_n : ∀ i : σ, i ≤ x_n) {I : Ideal (MvPolynomial σ k)}
    {g : Polynomial k} (hg : g.Monic) (hdeg_g : 1 ≤ g.natDegree)
    {g_coord : σ → Polynomial k}
    (hsub : shapeBasis x_n g g_coord ⊆ (I : Set (MvPolynomial σ k)))
    (hdvd : ∀ q : Polynomial k, univarToMv x_n q ∈ I → g ∣ q) :
    I = Ideal.span (shapeBasis x_n g g_coord) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.2 hsub)
  have hr0 := isRemainder_zero_of_univarToMv_dvd hx_n hg hdeg_g g_coord f fun q hfq ↦
    hdvd q (by simpa using I.sub_mem hf (Ideal.span_le.2 hsub hfq))
  simpa using hr0.sub_mem_span

/-- The standard monomials of an ideal `I` in shape position with respect to `(x_n, g, g_coord)`
under `MonomialOrder.lex` are `{Finsupp.single x_n m | m < g.natDegree}`
($\{1, x_n, \dots, x_n^{D-1}\}$ where $D = \mathrm{natDegree}(g)$). -/
theorem IsInShapePosition.standardMonomials_eq [Nontrivial k] {x_n : σ}
    {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    (MonomialOrder.lex : MonomialOrder σ).standardMonomials I =
      {c | ∃ m < g.natDegree, Finsupp.single x_n m = c} := by
  ext c
  rw [h.isReducedGroebnerBasis.isGroebnerBasis.mem_standardMonomials_iff, Set.mem_ofPred_eq]
  refine ⟨fun hc ↦ ?_, fun ⟨m, hm, hmc⟩ b hb _ ↦ ?_⟩
  · have hcoord : ∀ i ≠ x_n, ¬ Finsupp.single i 1 ≤ c := fun i hi ↦ by
      have hilt : i < x_n := lt_of_le_of_ne (h.le_last i) hi
      rw [← degree_lex_shapeCoordGen (k := k) g_coord hilt]
      exact hc (shapeCoordGen x_n g_coord i) (mem_shapeBasis_iff.2 (Or.inr ⟨i, hi, rfl⟩))
        (monic_lex_shapeCoordGen g_coord hilt).ne_zero
    have hlast : ¬ Finsupp.single x_n g.natDegree ≤ c := by
      rw [← degree_univarToMv lex x_n g]
      exact hc (univarToMv x_n g) (mem_shapeBasis_iff.2 (Or.inl rfl))
        ((monic_univarToMv_iff lex x_n g).2 h.monic_poly).ne_zero
    obtain ⟨hc_eq, hc_lt⟩ := eq_single_and_lt_of_forall_not_single_le hcoord hlast
    exact ⟨c x_n, hc_lt, hc_eq.symm⟩
  · subst hmc
    rcases mem_shapeBasis_iff.1 hb with rfl | ⟨i, hi, rfl⟩
    · rw [degree_univarToMv, single_le_iff]; simp; omega
    · rw [degree_lex_shapeCoordGen g_coord (lt_of_le_of_ne (h.le_last i) hi), single_le_iff]
      simp [hi.symm]

/-- Standard monomials of `Ideal.span (shapeBasis x_n g g_coord)` under `MonomialOrder.lex`. -/
theorem standardMonomials_span_shapeBasis [Nontrivial k] {x_n : σ} (hx_n : ∀ i : σ, i ≤ x_n)
    {g : Polynomial k} (hg : g.Monic) (hdeg_g : 1 ≤ g.natDegree)
    {g_coord : σ → Polynomial k} (hdeg_coord : ∀ i ≠ x_n, (g_coord i).degree < g.degree)
    (hlast : g_coord x_n = Polynomial.X) :
    (MonomialOrder.lex : MonomialOrder σ).standardMonomials
        (Ideal.span (shapeBasis x_n g g_coord)) =
      {c | ∃ m < g.natDegree, Finsupp.single x_n m = c} :=
  (isInShapePosition_span_shapeBasis hx_n hg hdeg_g hdeg_coord hlast).standardMonomials_eq

end LexShapeBasis

section ShapeRurCoord

variable [Field k] [Field K] [Algebra k K]

/-- The RUR coordinate numerator polynomial $f_i := (g_i \cdot f') \bmod f \in k[T]$ associated
to an ideal in shape position with coordinate polynomials `g_coord : σ → Polynomial k` and a
monic defining polynomial `f : Polynomial k`
(`arXiv:2607.06397v2`, Section 2.1, line 111, with the corrected positive sign on $g_i$). -/
noncomputable def shapeRurCoord (f : Polynomial k) (g_coord : σ → Polynomial k)
    (i : σ) : Polynomial k :=
  (g_coord i * Polynomial.derivative f) %ₘ f

/-- Definitional expansion of `shapeRurCoord`. -/
theorem shapeRurCoord_def (f : Polynomial k) (g_coord : σ → Polynomial k) (i : σ) :
    shapeRurCoord f g_coord i = (g_coord i * Polynomial.derivative f) %ₘ f := by rfl

/-- At any root `β ∈ K` of a polynomial `f`, evaluating `shapeRurCoord f g_coord i` gives
`g_i(β) * f'(β)`. -/
theorem aeval_shapeRurCoord_of_aeval_eq_zero {f : Polynomial k}
    (g_coord : σ → Polynomial k) {β : K} (hβ : Polynomial.aeval β f = 0) (i : σ) :
    Polynomial.aeval β (shapeRurCoord f g_coord i) =
      Polynomial.aeval β (g_coord i) * Polynomial.aeval β (Polynomial.derivative f) := by
  have heval := congrArg (Polynomial.aeval β)
    (Polynomial.modByMonic_add_div (g_coord i * Polynomial.derivative f) f)
  rw [map_add, map_mul, hβ, zero_mul, add_zero, map_mul] at heval
  simpa [shapeRurCoord_def] using heval

/-- At any simple root `β ∈ K` of `f`, `rurPoint K f (shapeRurCoord f g_coord) β` evaluates to
`fun i ↦ Polynomial.aeval β (g_coord i)`. -/
theorem rurPoint_shapeRurCoord_of_aeval_eq_zero {f : Polynomial k}
    (g_coord : σ → Polynomial k) {β : K} (hβ : Polynomial.aeval β f = 0)
    (hβ' : Polynomial.aeval β (Polynomial.derivative f) ≠ 0) :
    rurPoint K f (shapeRurCoord f g_coord) β =
      fun i ↦ Polynomial.aeval β (g_coord i) := by
  ext i
  rw [rurPoint_apply, aeval_shapeRurCoord_of_aeval_eq_zero (K := K) g_coord hβ i,
    mul_div_cancel_right₀ _ hβ']

end ShapeRurCoord

section ShapeZeroLocusAndRUR

variable [LinearOrder σ] [WellFoundedGT σ] [Field k] [Field K] [Algebra k K]

/-- Coordinate characterization of `zeroLocus K I` for an ideal `I` in shape position with
respect to `(x_n, g, g_coord)`: a point `x : σ → K` lies in `zeroLocus K I` if and only if
`x x_n` is a root of `g` and `x i = g_i(x x_n)` for all `i : σ`. -/
theorem IsInShapePosition.mem_zeroLocus_iff {x_n : σ} {I : Ideal (MvPolynomial σ k)}
    {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) (x : σ → K) :
    x ∈ zeroLocus K I ↔
      Polynomial.aeval (x x_n) g = 0 ∧
        ∀ i : σ, x i = Polynomial.aeval (x x_n) (g_coord i) := by
  rw [h.ideal_eq_span, zeroLocus_span, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨hg0, hcoord⟩ p hp ↦ ?_⟩
  · simpa using hx (univarToMv x_n g) (mem_shapeBasis_iff.2 (Or.inl rfl))
  · rcases eq_or_ne i x_n with rfl | hi
    · simp [h.coord_last]
    · have h0 := hx (shapeCoordGen x_n g_coord i)
        (mem_shapeBasis_iff.2 (Or.inr ⟨i, hi, rfl⟩))
      rw [aeval_shapeCoordGen, sub_eq_zero] at h0; exact h0
  · rcases mem_shapeBasis_iff.1 hp with rfl | ⟨i, _, rfl⟩
    · simpa using hg0
    · rw [aeval_shapeCoordGen, hcoord i, sub_self]

/-- If `I` is in shape position with respect to `x_n`, then the last-coordinate projection
`x ↦ x x_n` is injective on `zeroLocus K I` (`arXiv:2607.06397v2`, Section 2.1, line 112). -/
theorem IsInShapePosition.injOn_eval_last {x_n : σ} {I : Ideal (MvPolynomial σ k)}
    {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    Set.InjOn (fun x : σ → K ↦ x x_n) (zeroLocus K I) := by
  intro x hx y hy hxy
  dsimp at hxy
  ext i
  rw [((h.mem_zeroLocus_iff x).1 hx).2 i, ((h.mem_zeroLocus_iff y).1 hy).2 i, hxy]

/-- Equivalence between `zeroLocus K I` and the roots `{β : K // Polynomial.aeval β g = 0}` for
an ideal `I` in shape position with respect to `(x_n, g, g_coord)`. -/
noncomputable def IsInShapePosition.zeroLocusEquivRoots {x_n : σ}
    {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    zeroLocus K I ≃ {β : K // Polynomial.aeval β g = 0} where
  toFun x := ⟨x.1 x_n, ((h.mem_zeroLocus_iff x.1).1 x.2).1⟩
  invFun β := ⟨fun i ↦ Polynomial.aeval β.1 (g_coord i), by
    have hlast_β : Polynomial.aeval β.1 (g_coord x_n) = β.1 := by simp [h.coord_last]
    refine (h.mem_zeroLocus_iff _).2 ⟨by rw [hlast_β]; exact β.2, fun i ↦ by rw [hlast_β]⟩⟩
  left_inv x := Subtype.ext <| funext fun i ↦ (((h.mem_zeroLocus_iff x.1).1 x.2).2 i).symm
  right_inv β := Subtype.ext <| by simp [h.coord_last]

/-- Coercion formula for `IsInShapePosition.zeroLocusEquivRoots`. -/
@[simp, grind =]
theorem IsInShapePosition.coe_zeroLocusEquivRoots_apply {x_n : σ}
    {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) (x : zeroLocus K I) :
    (h.zeroLocusEquivRoots x : K) = x.1 x_n := by rfl

/-- Coercion formula for `(IsInShapePosition.zeroLocusEquivRoots).symm`. -/
@[simp, grind =]
theorem IsInShapePosition.coe_zeroLocusEquivRoots_symm_apply {x_n : σ}
    {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) (β : {β : K // Polynomial.aeval β g = 0})
    (i : σ) :
    (h.zeroLocusEquivRoots.symm β : σ → K) i = Polynomial.aeval β.1 (g_coord i) := by rfl

variable (K) in
/-- **RUR from shape position** (`arXiv:2607.06397v2`, Section 2.1, line 111, with corrected
sign): if `I` is in shape position with respect to `(x_n, g, g_coord)` and `f` divides `g` with
the same roots in `K` as `g`, all of which are simple roots of `f` (`f'(β) ≠ 0`), then the
linear form $t = x_n$ (`Pi.single x_n 1`), `f`, and `shapeRurCoord f g_coord` form a Rational
Univariate Representation of `I` over `K`. -/
theorem IsInShapePosition.isRationalUnivariateRepr [Fintype σ] [DecidableEq σ]
    {x_n : σ} {I : Ideal (MvPolynomial σ k)} {g f : Polynomial k}
    {g_coord : σ → Polynomial k} (h : IsInShapePosition x_n I g g_coord)
    (hfg : f ∣ g)
    (hroots : ∀ β : K, Polynomial.aeval β g = 0 →
      Polynomial.aeval β f = 0 ∧ Polynomial.aeval β (Polynomial.derivative f) ≠ 0) :
    IsRationalUnivariateRepr K I (Pi.single x_n 1) f (shapeRurCoord f g_coord) := by
  have hfg_zero : ∀ β : K, Polynomial.aeval β f = 0 → Polynomial.aeval β g = 0 := by
    rintro β hβ; obtain ⟨q, rfl⟩ := hfg; rw [map_mul, hβ, zero_mul]
  refine IsRationalUnivariateRepr.of_parametrization
    (fun β hβ ↦ (hroots β (hfg_zero β hβ)).2) (fun β hβ ↦ ?_) (fun β hβ ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hβ' := (hroots β (hfg_zero β hβ)).2
    rw [rurPoint_shapeRurCoord_of_aeval_eq_zero g_coord hβ hβ', h.mem_zeroLocus_iff]
    have hlast_β : Polynomial.aeval β (g_coord x_n) = β := by simp [h.coord_last]
    refine ⟨by rw [hlast_β]; exact hfg_zero β hβ, fun i ↦ by rw [hlast_β]⟩
  · have hβ' := (hroots β (hfg_zero β hβ)).2
    rw [linearFormEval_single, rurPoint_shapeRurCoord_of_aeval_eq_zero g_coord hβ hβ']
    dsimp; rw [h.coord_last, Polynomial.aeval_X]
  · rw [linearFormEval_single]
    exact (hroots (x x_n) ((h.mem_zeroLocus_iff x).1 hx).1).1
  · rw [linearFormEval_single]
    obtain ⟨hxf, hxf'⟩ := hroots (x x_n) ((h.mem_zeroLocus_iff x).1 hx).1
    rw [rurPoint_shapeRurCoord_of_aeval_eq_zero g_coord hxf hxf']
    ext i; exact ((h.mem_zeroLocus_iff x).1 hx).2 i

variable (K) in
/-- Special case of `IsInShapePosition.isRationalUnivariateRepr` when `f = g` itself has only
simple roots in `K`. -/
theorem IsInShapePosition.isRationalUnivariateRepr_self [Fintype σ] [DecidableEq σ]
    {x_n : σ} {I : Ideal (MvPolynomial σ k)} {g : Polynomial k}
    {g_coord : σ → Polynomial k} (h : IsInShapePosition x_n I g g_coord)
    (hsimple : ∀ β : K, Polynomial.aeval β g = 0 →
      Polynomial.aeval β (Polynomial.derivative g) ≠ 0) :
    IsRationalUnivariateRepr K I (Pi.single x_n 1) g (shapeRurCoord g g_coord) :=
  h.isRationalUnivariateRepr K dvd_rfl fun β hβ ↦ ⟨hβ, hsimple β hβ⟩

end ShapeZeroLocusAndRUR

section ShapeDimensionBridges

variable {σ k K : Type*} [LinearOrder σ] [WellFoundedGT σ]

/-- The standard monomials of an ideal in shape position under `MonomialOrder.lex` form a
finite set. -/
theorem IsInShapePosition.finite_standardMonomials [CommRing k] [Nontrivial k]
    {x_n : σ} {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    (MonomialOrder.lex.standardMonomials I).Finite := by
  rw [h.standardMonomials_eq]
  exact (Set.finite_lt_nat g.natDegree).image (Finsupp.single x_n)

/-- The cardinality of the standard monomial basis of an ideal in shape position equals
`g.natDegree`. -/
theorem IsInShapePosition.ncard_standardMonomials [CommRing k] [Nontrivial k]
    {x_n : σ} {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    (MonomialOrder.lex.standardMonomials I).ncard = g.natDegree := by
  rw [h.standardMonomials_eq]
  change (Finsupp.single x_n '' {m : ℕ | m < g.natDegree}).ncard = g.natDegree
  rw [Set.ncard_image_of_injective _ (Finsupp.single_injective x_n),
    show {m : ℕ | m < g.natDegree} = (Finset.range g.natDegree : Set ℕ) by ext m; simp,
    Set.ncard_coe_finset, Finset.card_range]

/-- Any ideal in shape position over a field `k` has a finite-dimensional quotient
`MvPolynomial σ k ⧸ I` (is zero-dimensional). -/
theorem IsInShapePosition.finiteDimensional [Field k] {x_n : σ} {I : Ideal (MvPolynomial σ k)}
    {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    Module.Finite k (MvPolynomial σ k ⧸ I) :=
  (moduleFinite_quotient_iff_finite_standardMonomials lex I).2 h.finite_standardMonomials

/-- Any ideal in shape position over a nontrivial commutative ring is proper (`I ≠ ⊤`). -/
theorem IsInShapePosition.ne_top [CommRing k] [Nontrivial k] {x_n : σ}
    {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    I ≠ ⊤ := by
  intro htop
  have h1 : univarToMv x_n (1 : Polynomial k) ∈ I := by
    rw [htop]; exact Submodule.mem_top
  have hdvd : g ∣ 1 := (h.univarToMv_mem_iff_dvd 1).1 h1
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq
  have hlc : g.leadingCoeff * q.leadingCoeff ≠ 0 := by
    rw [h.monic_poly.leadingCoeff, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.2 hq0
  have hdeg0 := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_one, Polynomial.natDegree_mul' hlc] at hdeg0
  have := h.one_le_natDegree
  omega

/-- For an ideal `I` in shape position over a field `k`, `g.natDegree` equals the `k`-dimension
$D = \mathrm{finrank}_k(k[x_\sigma] / I)$ (`arXiv:2607.06397v2`, Section 2.1, Definition 1). -/
theorem IsInShapePosition.natDegree_eq_finrank [Field k] {x_n : σ}
    {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    g.natDegree = Module.finrank k (MvPolynomial σ k ⧸ I) := by
  rw [finrank_quotient_eq_ncard_standardMonomials lex I, h.ncard_standardMonomials]

/-- The affine zero locus `zeroLocus K I` of an ideal `I` in shape position has at most
`g.natDegree` points. -/
theorem IsInShapePosition.ncard_zeroLocus_le_natDegree [Field k] [Field K] [Algebra k K]
    {x_n : σ} {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    (zeroLocus K I).ncard ≤ g.natDegree := by
  have _ : FiniteDimensional k (MvPolynomial σ k ⧸ I) := h.finiteDimensional
  rw [h.natDegree_eq_finrank]
  exact ncard_zeroLocus_le_finrank I

/-- For a radical ideal `I` in shape position over a field `k`, the defining univariate
polynomial `g` is squarefree. -/
theorem IsInShapePosition.squarefree_of_isRadical [Field k] {x_n : σ}
    {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) (hI : I.IsRadical) :
    Squarefree g := by
  intro a haa
  rcases haa with ⟨q, hq⟩
  have hg0 : g ≠ 0 := h.monic_poly.ne_zero
  have ha0 : a ≠ 0 := fun ha ↦ hg0 (by simp [hq, ha])
  have hq0 : q ≠ 0 := fun hq_zero ↦ hg0 (by simp [hq, hq_zero])
  have hdvd_sq : g ∣ (a * q) ^ 2 := ⟨q, by rw [hq]; ring⟩
  have hmem_sq : univarToMv x_n (a * q) ^ 2 ∈ I := by
    rw [← map_pow]
    exact (h.univarToMv_mem_iff_dvd _).2 hdvd_sq
  obtain ⟨r, hr⟩ := (h.univarToMv_mem_iff_dvd _).1 (hI ⟨2, hmem_sq⟩)
  have h1 : a * r = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero ha0 hq0)
    calc (a * q) * (a * r) = (a * a * q) * r := by ring
      _ = g * r := by rw [← hq]
      _ = a * q := hr.symm
      _ = (a * q) * 1 := (mul_one _).symm
  exact isUnit_iff_exists_inv.2 ⟨r, h1⟩

/-- Over a perfect field `k` and algebraically closed extension `K / k`, a radical ideal `I` in
shape position has `(zeroLocus K I).ncard = g.natDegree` (`arXiv:2607.06397v2`, Section 2.1,
Definition 1). -/
theorem IsInShapePosition.ncard_zeroLocus_eq_natDegree_of_isRadical [Field k] [PerfectField k]
    [Field K] [Algebra k K] [IsAlgClosed K] {x_n : σ} {I : Ideal (MvPolynomial σ k)}
    {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) (hI : I.IsRadical) :
    (zeroLocus K I).ncard = g.natDegree := by
  classical
  let gK : Polynomial K := g.map (algebraMap k K)
  have hgK_mon : gK.Monic := h.monic_poly.map (algebraMap k K)
  have hgK_ne : gK ≠ 0 := hgK_mon.ne_zero
  have hg_sep : g.Separable :=
    PerfectField.separable_iff_squarefree.mpr (h.squarefree_of_isRadical hI)
  have hgK_sep : gK.Separable := hg_sep.map
  have heq : (zeroLocus K I ≃ gK.roots.toFinset) :=
    h.zeroLocusEquivRoots.trans
      { toFun := fun β ↦ ⟨β.1, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hgK_ne).2 (by
          simpa [gK, Polynomial.aeval_def] using β.2))⟩
        invFun := fun β ↦ ⟨β.1, by
          simpa [gK, Polynomial.aeval_def] using
            (Polynomial.mem_roots hgK_ne).1 (Multiset.mem_toFinset.1 β.2)⟩
        left_inv := fun β ↦ Subtype.ext rfl
        right_inv := fun β ↦ Subtype.ext rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hgK_sep),
    ← (IsAlgClosed.splits gK).natDegree_eq_card_roots]
  exact Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective g

end ShapeDimensionBridges

section SquarefreeAndRadicalRUR

variable {σ k K : Type*}

/-- The monic squarefree part of any univariate polynomial divides the original polynomial. -/
theorem monicSquarefreePart_dvd [Field k] (g : Polynomial k) :
    Polynomial.monicSquarefreePart g ∣ g := by
  classical
  rw [Polynomial.monicSquarefreePart_eq]
  exact (normalize_associated _).dvd.trans
    (EuclideanDomain.div_dvd_of_dvd (EuclideanDomain.gcd_dvd_left g g.derivative))

variable (K) in
/-- **RUR from shape position via `Polynomial.monicSquarefreePart`** (`arXiv:2607.06397v2`,
Section 1 line 84 and Section 2.1 line 111): over a characteristic-zero field `k` and any field
extension `K / k`, any ideal `I` in shape position with respect to `(x_n, g, g_coord)` admits the
Rational Univariate Representation with `f := Polynomial.monicSquarefreePart g` and
`f_coord := shapeRurCoord (Polynomial.monicSquarefreePart g) g_coord`, without requiring `I` to
be radical or `K` to be algebraically closed. -/
theorem IsInShapePosition.isRationalUnivariateRepr_monicSquarefreePart
    [LinearOrder σ] [WellFoundedGT σ] [Fintype σ] [DecidableEq σ]
    [Field k] [CharZero k] [Field K] [Algebra k K]
    {x_n : σ} {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) :
    IsRationalUnivariateRepr K I (Pi.single x_n 1) (Polynomial.monicSquarefreePart g)
      (shapeRurCoord (Polynomial.monicSquarefreePart g) g_coord) := by
  classical
  let Ω := AlgebraicClosure K
  let ι : K →+* Ω := algebraMap K Ω
  let φ : k →+* Ω := ι.comp (algebraMap k K)
  have _ : CharZero K := ⟨fun a b h ↦
    Nat.cast_injective (R := k) ((algebraMap k K).injective (by simpa using h))⟩
  have _ : CharZero Ω := ⟨fun a b h ↦
    Nat.cast_injective (R := K) (ι.injective (by simpa using h))⟩
  let f : Polynomial k := Polynomial.monicSquarefreePart g
  have hgΩ_ne : g.map φ ≠ 0 := ((h.monic_poly.map φ)).ne_zero
  have hfΩ_eq : f.map φ = ∏ r ∈ (g.map φ).roots.toFinset, (Polynomial.X - Polynomial.C r) := by
    rw [show f = Polynomial.monicSquarefreePart g by rfl, Polynomial.monicSquarefreePart_map,
      Polynomial.monicSquarefreePart_eq_prod_roots hgΩ_ne]
  refine h.isRationalUnivariateRepr K (monicSquarefreePart_dvd g) fun β hβ ↦ ?_
  have hβΩ : ι (Polynomial.aeval β g) = 0 := by rw [hβ, map_zero]
  have hmem_roots : ι β ∈ (g.map φ).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hgΩ_ne, Polynomial.IsRoot,
      Polynomial.eval_map, show φ = ι.comp (algebraMap k K) from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def]
    exact hβΩ
  refine ⟨?_, ?_⟩
  · apply ι.injective
    rw [map_zero]
    have hev : (f.map φ).eval (ι β) = 0 := by
      rw [hfΩ_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem_roots (by simp)
    rw [Polynomial.eval_map, show φ = ι.comp (algebraMap k K) from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def] at hev
    exact hev
  · intro hderiv
    have hderivΩ : Polynomial.eval (ι β) ((f.map φ).derivative) = 0 := by
      rw [Polynomial.derivative_map, Polynomial.eval_map,
        show φ = ι.comp (algebraMap k K) from rfl, ← Polynomial.hom_eval₂,
        ← Polynomial.aeval_def, hderiv, map_zero]
    rw [hfΩ_eq, Polynomial.derivative_prod_finset, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single (ι β)] at hderivΩ
    · simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_X_sub_C, mul_one,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hderivΩ
      rw [Finset.prod_eq_zero_iff] at hderivΩ
      obtain ⟨w, hw, hw0⟩ := hderivΩ
      exact (Finset.ne_of_mem_erase hw) (sub_eq_zero.1 hw0).symm
    · intro r _ hr
      simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_X_sub_C, mul_one,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hr, hmem_roots⟩) (sub_self _)
    · intro hnot
      exact (hnot hmem_roots).elim

variable (K) in
/-- **RUR from radical shape position over a perfect field** (`arXiv:2607.06397v2`, Section 2.1,
line 111): if `I` is radical and in shape position with respect to `(x_n, g, g_coord)` over a
perfect field `k`, then `(Pi.single x_n 1, g, shapeRurCoord g g_coord)` is an RUR of `I` over any
extension `K / k`. -/
theorem IsInShapePosition.isRationalUnivariateRepr_of_isRadical
    [LinearOrder σ] [WellFoundedGT σ] [Fintype σ] [DecidableEq σ]
    [Field k] [PerfectField k] [Field K] [Algebra k K]
    {x_n : σ} {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) (hI : I.IsRadical) :
    IsRationalUnivariateRepr K I (Pi.single x_n 1) g (shapeRurCoord g g_coord) := by
  refine h.isRationalUnivariateRepr_self K fun β hβ hderiv ↦ ?_
  have hcop : IsCoprime g g.derivative :=
    PerfectField.separable_iff_squarefree.mpr (h.squarefree_of_isRadical hI)
  obtain ⟨u, v, huv⟩ := hcop
  have hev := congrArg (Polynomial.aeval β) huv
  rw [map_add, map_mul, map_mul, hβ, hderiv, mul_zero, mul_zero, add_zero, map_one] at hev
  exact zero_ne_one hev

end SquarefreeAndRadicalRUR

section ShapeExampleAndErrata

/-- The concrete basis `shapeExampleBasis = {X 0 - 1, X 1 ^ 2 - 1}` from
`MultiplicationMatrices.lean` coincides with
`shapeBasis (1 : Fin 2) (Polynomial.X ^ 2 - 1) ![1, Polynomial.X]`. -/
theorem shapeBasis_eq_shapeExampleBasis :
    shapeBasis (1 : Fin 2) (Polynomial.X ^ 2 - 1 : Polynomial ℚ)
        ![(1 : Polynomial ℚ), Polynomial.X] =
      shapeExampleBasis := by
  ext p
  rw [mem_shapeBasis_iff, mem_shapeExampleBasis_iff, shapeExampleGen0_def, shapeExampleGen1_def]
  have h1 : univarToMv (1 : Fin 2) (Polynomial.X ^ 2 - 1 : Polynomial ℚ) =
      (X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) := by simp
  have h0 : (∃ i : Fin 2, i ≠ 1 ∧
      shapeCoordGen (1 : Fin 2) ![(1 : Polynomial ℚ), Polynomial.X] i = p) ↔
      p = (X 0 - 1 : MvPolynomial (Fin 2) ℚ) := by
    refine ⟨fun ⟨i, hi, hp⟩ ↦ ?_, fun hp ↦ ⟨0, by decide, ?_⟩⟩
    · fin_cases i
      · rw [← hp]; simp [shapeCoordGen_def]
      · exact (hi rfl).elim
    · rw [hp]; simp [shapeCoordGen_def]
  rw [h1, h0, or_comm]

/-- The concrete ideal `shapeExampleIdeal` from `MultiplicationMatrices.lean` satisfies
`IsInShapePosition` with respect to $x_1 = (1 : \mathrm{Fin}\ 2)$, $g(T) = T^2 - 1$, and
$g_{\mathrm{coord}} = [1, T]$. -/
theorem isInShapePosition_shapeExampleIdeal :
    IsInShapePosition (1 : Fin 2) shapeExampleIdeal
      (Polynomial.X ^ 2 - 1 : Polynomial ℚ) ![(1 : Polynomial ℚ), Polynomial.X] where
  le_last i := by fin_cases i <;> decide
  monic_poly := by
    rw [← Polynomial.C_1]; exact Polynomial.monic_X_pow_sub_C (1 : ℚ) (by decide)
  one_le_natDegree := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]; decide
  degree_coord_lt i hi := by
    fin_cases i
    · change (1 : Polynomial ℚ).degree < (Polynomial.X ^ 2 - Polynomial.C 1 : Polynomial ℚ).degree
      rw [Polynomial.degree_one, Polynomial.degree_X_pow_sub_C (by decide) (1 : ℚ)]; decide
    · exact (hi rfl).elim
  coord_last := rfl
  isReducedGroebnerBasis := by
    rw [shapeBasis_eq_shapeExampleBasis]
    exact isReducedGroebnerBasis_shapeExampleBasis MonomialOrder.lex

/-- The corrected formula `shapeRurCoord (Polynomial.X ^ 2 - 1) ![1, Polynomial.X]` yields a
valid Rational Univariate Representation of `shapeExampleIdeal` over any field extension
`K / ℚ` (in particular `AlgebraicClosure ℚ`). -/
theorem isRationalUnivariateRepr_shapeExampleIdeal (K : Type*) [Field K] [Algebra ℚ K] :
    IsRationalUnivariateRepr K shapeExampleIdeal (Pi.single (1 : Fin 2) 1)
      (Polynomial.X ^ 2 - 1 : Polynomial ℚ)
      (shapeRurCoord (Polynomial.X ^ 2 - 1 : Polynomial ℚ)
        ![(1 : Polynomial ℚ), Polynomial.X]) := by
  refine isInShapePosition_shapeExampleIdeal.isRationalUnivariateRepr_self K
    fun β hβ hderiv ↦ ?_
  have hβ2 : β ^ 2 - 1 = 0 := by simpa using hβ
  have h2β : (2 : K) * β = 0 := by simpa [Polynomial.derivative_pow] using hderiv
  have h4 : (4 : K) = 0 := by linear_combination (2 * β) * h2β - 4 * hβ2
  have h4_ne : (4 : K) ≠ 0 := by
    simpa using (algebraMap ℚ K).injective.ne (by norm_num : (4 : ℚ) ≠ 0)
  exact h4_ne h4

/-- **Counterexample to the negative sign in Section 2.1, line 111 of `arXiv:2607.06397v2`**:
for `shapeExampleIdeal` ($I = \langle x_0 - 1, x_1^2 - 1 \rangle \subseteq \mathbb{Q}[x_0, x_1]$,
in shape position with $g(T) = T^2 - 1$ and $g_0(T) = 1$), using the negative sign
$f_0^{\mathrm{neg}}(T) = (-g_0 \cdot f') \bmod f$ gives $x_0 = f_0^{\mathrm{neg}}(1) / f'(1) = -1$
at the root $\beta = 1$ of $f(T) = T^2 - 1$, whereas every point in
`zeroLocus K shapeExampleIdeal` has $x_0 = 1$ over any field extension `K / ℚ` (in particular
`AlgebraicClosure ℚ`). -/
theorem not_isRationalUnivariateRepr_neg_of_shapeExampleIdeal
    (K : Type*) [Field K] [Algebra ℚ K] :
    let f : Polynomial ℚ := Polynomial.X ^ 2 - 1
    ¬ IsRationalUnivariateRepr K shapeExampleIdeal (Pi.single (1 : Fin 2) 1) f
      ![(-1 * Polynomial.derivative f) %ₘ f,
        (Polynomial.X * Polynomial.derivative f) %ₘ f] := by
  intro f hRUR
  have hroot1 : Polynomial.aeval (1 : K) f = 0 := by simp [f]
  have hmem := hRUR.rurPoint_mem_zeroLocus 1 hroot1
  have hx0 := ((isInShapePosition_shapeExampleIdeal.mem_zeroLocus_iff _).1 hmem).2 0
  have heval_mod := congrArg (Polynomial.aeval (1 : K))
    (Polynomial.modByMonic_add_div (-1 * Polynomial.derivative f) f)
  rw [map_add, map_mul, hroot1, zero_mul, add_zero] at heval_mod
  have hderiv1 : Polynomial.aeval (1 : K) (Polynomial.derivative f) = 2 := by
    simp [f, Polynomial.derivative_pow]
  rw [rurPoint_apply, Matrix.cons_val_zero, heval_mod, map_mul, map_neg, map_one,
    hderiv1] at hx0
  simp only [Matrix.cons_val_zero, map_one] at hx0
  have h2 : (2 : K) ≠ 0 := by
    simpa using (algebraMap ℚ K).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
  have hmul : (-1 * (2 : K)) / 2 * 2 = 1 * 2 := congrArg (· * 2) hx0
  rw [div_mul_cancel₀ _ h2] at hmul
  have h4 : (4 : K) = 0 := by linear_combination -hmul
  have h4_ne : (4 : K) ≠ 0 := by
    simpa using (algebraMap ℚ K).injective.ne (by norm_num : (4 : ℚ) ≠ 0)
  exact h4_ne h4

/-- **Counterexample to the literal all-negative sign formula in Section 2.1, line 111 of
`arXiv:2607.06397v2`**: the manuscript writes $f_i := -g_i f' \bmod f$ for all $i = 1, \dots, n$
(with $g = T^2 - 1$, $g_0 = 1$, $g_1 = T$ on `shapeExampleIdeal`), which sends the root $\beta = 1$
to $(-1, -1) \notin V(\mathrm{shapeExampleIdeal})$ over any field extension `K / ℚ` (in particular
`AlgebraicClosure ℚ`). -/
theorem not_isRationalUnivariateRepr_all_neg_of_shapeExampleIdeal
    (K : Type*) [Field K] [Algebra ℚ K] :
    let f : Polynomial ℚ := Polynomial.X ^ 2 - 1
    ¬ IsRationalUnivariateRepr K shapeExampleIdeal (Pi.single (1 : Fin 2) 1) f
      ![(-1 * Polynomial.derivative f) %ₘ f,
        (-Polynomial.X * Polynomial.derivative f) %ₘ f] := by
  intro f hRUR
  have hroot1 : Polynomial.aeval (1 : K) f = 0 := by simp [f]
  have hmem := hRUR.rurPoint_mem_zeroLocus 1 hroot1
  have hx0 := ((isInShapePosition_shapeExampleIdeal.mem_zeroLocus_iff _).1 hmem).2 0
  have heval_mod := congrArg (Polynomial.aeval (1 : K))
    (Polynomial.modByMonic_add_div (-1 * Polynomial.derivative f) f)
  rw [map_add, map_mul, hroot1, zero_mul, add_zero] at heval_mod
  have hderiv1 : Polynomial.aeval (1 : K) (Polynomial.derivative f) = 2 := by
    simp [f, Polynomial.derivative_pow]
  rw [rurPoint_apply, Matrix.cons_val_zero, heval_mod, map_mul, map_neg, map_one,
    hderiv1] at hx0
  simp only [Matrix.cons_val_zero, map_one] at hx0
  have h2 : (2 : K) ≠ 0 := by
    simpa using (algebraMap ℚ K).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
  have hmul : (-1 * (2 : K)) / 2 * 2 = 1 * 2 := congrArg (· * 2) hx0
  rw [div_mul_cancel₀ _ h2] at hmul
  have h4 : (4 : K) = 0 := by linear_combination -hmul
  have h4_ne : (4 : K) ≠ 0 := by
    simpa using (algebraMap ℚ K).injective.ne (by norm_num : (4 : ℚ) ≠ 0)
  exact h4_ne h4

/-- **Redundancy of the $i = n$ generator in `main.tex:106,108`**: when an ideal $I$ is in shape
position with $D = \deg(g) \ge 2$, any polynomial $p \in k[T]$ with $\deg(p) < D$ satisfying
$x_n - p(x_n) \in I$ must satisfy $p = T$ (so the $i = n$ generator $x_n - g_n(x_n)$ written
in `main.tex:106` vanishes identically and is omitted from the reduced Gröbner basis). -/
theorem eq_X_of_degree_lt_of_X_sub_univarToMv_mem [LinearOrder σ] [WellFoundedGT σ] [Field k]
    {x_n : σ} {I : Ideal (MvPolynomial σ k)} {g : Polynomial k} {g_coord : σ → Polynomial k}
    (h : IsInShapePosition x_n I g g_coord) (hD : 2 ≤ g.natDegree) {p : Polynomial k}
    (hp_deg : p.natDegree < g.natDegree) (hp_mem : X x_n - univarToMv x_n p ∈ I) :
    p = Polynomial.X := by
  have huniv : univarToMv x_n (Polynomial.X - p) ∈ I := by
    simpa [map_sub, univarToMv_X] using hp_mem
  have hdvd : g ∣ Polynomial.X - p := (h.univarToMv_mem_iff_dvd (Polynomial.X - p)).1 huniv
  have hsub0 : Polynomial.X - p = 0 := by
    by_contra hne
    have hle : g.natDegree ≤ (Polynomial.X - p).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : (Polynomial.X - p).natDegree < g.natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      rw [Polynomial.natDegree_X]
      exact max_lt (by omega) hp_deg
    omega
  exact (sub_eq_zero.1 hsub0).symm

/-- The non-radical ideal $I = \langle x_0 - 1, x_1^2 \rangle \subseteq \mathbb{Q}[x_0, x_1]$,
which is in shape position with $g(T) = T^2$ and $g_0(T) = 1$. -/
noncomputable def nonRadicalShapeIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 - 1, X 1 ^ 2}

/-- Definitional expansion of `nonRadicalShapeIdeal`. -/
theorem nonRadicalShapeIdeal_def :
    nonRadicalShapeIdeal = Ideal.span {X 0 - 1, X 1 ^ 2} := by rfl

private theorem nonRadicalShapeIdeal_eq_span_shapeBasis :
    nonRadicalShapeIdeal =
      Ideal.span (shapeBasis (1 : Fin 2) (Polynomial.X ^ 2 : Polynomial ℚ)
        ![(1 : Polynomial ℚ), Polynomial.X]) := by
  rw [nonRadicalShapeIdeal_def]
  congr 1
  ext p
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, mem_shapeBasis_iff]
  have h1 : univarToMv (1 : Fin 2) (Polynomial.X ^ 2 : Polynomial ℚ) =
      (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := by simp
  have h0 : (∃ i : Fin 2, i ≠ 1 ∧
      shapeCoordGen (1 : Fin 2) ![(1 : Polynomial ℚ), Polynomial.X] i = p) ↔
      p = (X 0 - 1 : MvPolynomial (Fin 2) ℚ) := by
    refine ⟨fun ⟨i, hi, hp⟩ ↦ ?_, fun hp ↦ ⟨0, by decide, ?_⟩⟩
    · fin_cases i
      · rw [← hp]; simp [shapeCoordGen_def]
      · exact (hi rfl).elim
    · rw [hp]; simp [shapeCoordGen_def]
  rw [h1, h0, or_comm]

/-- `nonRadicalShapeIdeal = ⟨x₀ - 1, x₁²⟩` is in shape position with respect to `(1 : Fin 2)`,
`Polynomial.X ^ 2`, and `![1, Polynomial.X]`. -/
theorem isInShapePosition_nonRadicalShapeIdeal :
    IsInShapePosition (1 : Fin 2) nonRadicalShapeIdeal
      (Polynomial.X ^ 2 : Polynomial ℚ) ![(1 : Polynomial ℚ), Polynomial.X] := by
  rw [nonRadicalShapeIdeal_eq_span_shapeBasis]
  refine isInShapePosition_span_shapeBasis (fun i ↦ by fin_cases i <;> decide)
    (Polynomial.monic_X_pow 2) (by simp) (fun i hi ↦ ?_) rfl
  fin_cases i
  · change (1 : Polynomial ℚ).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]; decide
  · exact (hi rfl).elim

/-- **Counterexample to literal $f := g$ in Section 2.1, line 111 of `arXiv:2607.06397v2`**:
`nonRadicalShapeIdeal = ⟨x₀ - 1, x₁²⟩` is in shape position with $g(T) = T^2$, yet for EVERY
choice of coordinate numerators `f_coord`, $(e_1, T^2, f_{\mathrm{coord}})$ is not a Rational
Univariate Representation over any field extension `K / ℚ` (in particular `AlgebraicClosure ℚ`)
because `(Polynomial.X ^ 2)'(0) = 0`. -/
theorem not_isRationalUnivariateRepr_self_of_nonRadical
    (K : Type*) [Field K] [Algebra ℚ K] (f_coord : Fin 2 → Polynomial ℚ) :
    ¬ IsRationalUnivariateRepr K nonRadicalShapeIdeal (Pi.single (1 : Fin 2) 1)
      (Polynomial.X ^ 2 : Polynomial ℚ) f_coord := by
  intro hRUR
  have hderiv := hRUR.aeval_derivative_ne_zero 0 (by simp)
  simp [Polynomial.derivative_pow] at hderiv

/-- The non-radical ideal $I = \langle x_0^2, x_1 \rangle \subseteq \mathbb{Q}[x_0, x_1]$,
which is zero-dimensional with $x_1$ injective on $V(I) = \{(0, 0)\}$ yet not in shape position
with respect to $x_1$. -/
noncomputable def nonRadicalNotShapeIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2, X 1}

/-- Definitional expansion of `nonRadicalNotShapeIdeal`. -/
theorem nonRadicalNotShapeIdeal_def :
    nonRadicalNotShapeIdeal = Ideal.span {X 0 ^ 2, X 1} := by rfl

private noncomputable def nonRadicalNotShapeIdealQuotientEquiv :
    (MvPolynomial (Fin 2) ℚ ⧸ nonRadicalNotShapeIdeal) ≃ₐ[ℚ]
      AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ) := by
  let p : Polynomial ℚ := Polynomial.X ^ 2
  let r : AdjoinRoot p := AdjoinRoot.root p
  let Φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AdjoinRoot p := aeval ![r, 0]
  have hIΦ : ∀ q ∈ nonRadicalNotShapeIdeal, Φ q = 0 := fun q hq ↦
    (Ideal.span_le.2 (by
      rintro g (rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have hX0 : Φ (X 0) = r := by simp [Φ]
        rw [map_pow, hX0, ← Polynomial.aeval_X (R := ℚ) r, ← map_pow]
        exact (AdjoinRoot.aeval_eq p).trans AdjoinRoot.mk_self
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp [Φ]) : nonRadicalNotShapeIdeal ≤ RingHom.ker Φ.toRingHom) hq
  let φ : (MvPolynomial (Fin 2) ℚ ⧸ nonRadicalNotShapeIdeal) →ₐ[ℚ] AdjoinRoot p :=
    Ideal.Quotient.liftₐ nonRadicalNotShapeIdeal Φ hIΦ
  have hx0_sq : Polynomial.aeval (Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 0)) p = 0 := by
    change Polynomial.aeval (Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 0)) (Polynomial.X ^ 2) = 0
    rw [map_pow, Polynomial.aeval_X, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  let ψ : AdjoinRoot p →ₐ[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ nonRadicalNotShapeIdeal) :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ _) (Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 0))
      (by simpa [Polynomial.aeval_def] using hx0_sq)
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change φ (ψ r) = r
    rw [show ψ r = Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 0) from
      AdjoinRoot.liftAlgHom_root _ _ _ _]
    change Φ (X 0) = r
    simp [Φ]
  · apply Ideal.Quotient.algHom_ext
    ext i
    fin_cases i
    · change ψ (φ (Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 0))) =
        Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 0)
      change ψ (Φ (X 0)) = Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 0)
      rw [show Φ (X 0) = r by simp [Φ]]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    · change ψ (φ (Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 1))) =
        Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 1)
      change ψ (Φ (X 1)) = Ideal.Quotient.mk nonRadicalNotShapeIdeal (X 1)
      rw [show Φ (X 1) = 0 by simp [Φ], map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The quotient `MvPolynomial (Fin 2) ℚ ⧸ nonRadicalNotShapeIdeal` is finite-dimensional over
`ℚ`. -/
theorem finiteDimensional_quotient_nonRadicalNotShapeIdeal :
    FiniteDimensional ℚ (MvPolynomial (Fin 2) ℚ ⧸ nonRadicalNotShapeIdeal) := by
  have _ : FiniteDimensional ℚ (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)) :=
    (AdjoinRoot.powerBasis (pow_ne_zero 2 Polynomial.X_ne_zero)).finite
  exact Module.Finite.equiv nonRadicalNotShapeIdealQuotientEquiv.symm.toLinearEquiv

private theorem finrank_quotient_nonRadicalNotShapeIdeal :
    Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ nonRadicalNotShapeIdeal) = 2 := by
  rw [nonRadicalNotShapeIdealQuotientEquiv.toLinearEquiv.finrank_eq,
    (AdjoinRoot.powerBasis (pow_ne_zero 2 Polynomial.X_ne_zero)).finrank,
    AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]

/-- `nonRadicalNotShapeIdeal` is a proper ideal (`nonRadicalNotShapeIdeal ≠ ⊤`). -/
theorem nonRadicalNotShapeIdeal_ne_top : nonRadicalNotShapeIdeal ≠ ⊤ := by
  intro htop
  have _ : Subsingleton (MvPolynomial (Fin 2) ℚ ⧸ nonRadicalNotShapeIdeal) :=
    Ideal.Quotient.subsingleton_iff.2 htop
  have h0 : Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ nonRadicalNotShapeIdeal) = 0 :=
    Module.finrank_zero_of_subsingleton
  have h2 := finrank_quotient_nonRadicalNotShapeIdeal
  omega

/-- Over any field extension `K / ℚ`, the coordinate projection `x ↦ x 1` is injective on
`zeroLocus K nonRadicalNotShapeIdeal`. -/
theorem injOn_last_zeroLocus_nonRadicalNotShapeIdeal (K : Type*) [Field K] [Algebra ℚ K] :
    Set.InjOn (fun x : Fin 2 → K ↦ x 1) (zeroLocus K nonRadicalNotShapeIdeal) := by
  intro x hx y hy _
  rw [nonRadicalNotShapeIdeal_def, zeroLocus_span, Set.mem_ofPred_eq] at hx hy
  have hx0 : x 0 = 0 := sq_eq_zero_iff.1 (by simpa using hx (X 0 ^ 2) (Set.mem_insert _ _))
  have hx1 : x 1 = 0 := by simpa using hx (X 1) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hy0 : y 0 = 0 := sq_eq_zero_iff.1 (by simpa using hy (X 0 ^ 2) (Set.mem_insert _ _))
  have hy1 : y 1 = 0 := by simpa using hy (X 1) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  ext i
  fin_cases i
  · exact hx0.trans hy0.symm
  · exact hx1.trans hy1.symm

/-- **Counterexample to the unconditioned "if and only if" in Section 2.1, line 112 of
`arXiv:2607.06397v2`**: `nonRadicalNotShapeIdeal = ⟨x₀², x₁⟩` is zero-dimensional and proper,
and $x_1$ is injective on $V(I)$, yet `nonRadicalNotShapeIdeal` is not in shape position with
respect to `x₁` for any `(g, g_coord)`. -/
theorem not_exists_isInShapePosition_of_injOn_last_nonRadical :
    ¬ ∃ (g : Polynomial ℚ) (g_coord : Fin 2 → Polynomial ℚ),
      IsInShapePosition (1 : Fin 2) nonRadicalNotShapeIdeal g g_coord := by
  rintro ⟨g, g_coord, h⟩
  have hdeg2 : g.natDegree = 2 := by
    rw [h.natDegree_eq_finrank, finrank_quotient_nonRadicalNotShapeIdeal]
  have hX1 : univarToMv (1 : Fin 2) (Polynomial.X : Polynomial ℚ) ∈ nonRadicalNotShapeIdeal := by
    rw [univarToMv_X, nonRadicalNotShapeIdeal_def]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hdvd : g ∣ Polynomial.X := (h.univarToMv_mem_iff_dvd Polynomial.X).1 hX1
  have hle : g.natDegree ≤ (Polynomial.X : Polynomial ℚ).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
  rw [Polynomial.natDegree_X, hdeg2] at hle
  omega

end ShapeExampleAndErrata

section RadicalConverse

variable {σ k K : Type*} [LinearOrder σ] [WellFoundedGT σ] [Finite σ]
  [Field k] [PerfectField k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Repaired radical shape-position characterization** (`arXiv:2607.06397v2`, Section 2.1,
line 112, repaired by assuming radicality over a perfect field): for a proper zero-dimensional
radical ideal `I ⊆ MvPolynomial σ k` over a perfect field `k` and algebraically closed extension
`K / k`, the maximal coordinate `x ↦ x x_n` is injective on `zeroLocus K I` if and only if `I` is
in shape position with respect to `x_n`. -/
theorem injOn_last_iff_exists_isInShapePosition_of_isRadical
    {x_n : σ} (hx_n : ∀ i : σ, i ≤ x_n) {I : Ideal (MvPolynomial σ k)}
    [FiniteDimensional k (MvPolynomial σ k ⧸ I)] (hI_ne : I ≠ ⊤) (hI_rad : I.IsRadical) :
    Set.InjOn (fun x : σ → K ↦ x x_n) (zeroLocus K I) ↔
      ∃ (g : Polynomial k) (g_coord : σ → Polynomial k), IsInShapePosition x_n I g g_coord := by
  classical
  refine ⟨fun hinj ↦ ?_, fun ⟨_, _, h⟩ ↦ h.injOn_eval_last⟩
  let g : Polynomial k := eliminant I (X x_n)
  have hg_monic : g.Monic := monic_eliminant I (X x_n)
  have hg_ne : g ≠ 0 := eliminant_ne_zero I (X x_n)
  have hle_finrank : g.natDegree ≤ Module.finrank k (MvPolynomial σ k ⧸ I) := by
    have hdvd := eliminant_dvd_charpoly_lmul I (X x_n)
    have hchar_ne :
        (Algebra.lmul k (MvPolynomial σ k ⧸ I) (Ideal.Quotient.mk I (X x_n))).charpoly ≠ 0 :=
      (LinearMap.charpoly_monic _).ne_zero
    exact (Polynomial.natDegree_le_of_dvd hdvd hchar_ne).trans_eq (LinearMap.charpoly_natDegree _)
  let gK : Polynomial K := g.map (algebraMap k K)
  have hgK_ne : gK ≠ 0 := (hg_monic.map (algebraMap k K)).ne_zero
  have huniv_mem : univarToMv x_n g ∈ I := by
    have hmem : g ∈ Ideal.span {g} := Ideal.subset_span (Set.mem_singleton g)
    change g ∈ Ideal.span {eliminant I (X x_n)} at hmem
    rw [span_eliminant_X_eq_comap I x_n, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hmem
    simpa [univarToMv_def] using hmem
  have hZ_fin : (zeroLocus K I).Finite := finite_zeroLocus_of_finiteDimensional (K := K) I
  have hZ_card : (zeroLocus K I).ncard = Module.finrank k (MvPolynomial σ k ⧸ I) :=
    ncard_zeroLocus_eq_finrank_of_isRadical_perfectField I hI_rad
  let toRoot : zeroLocus K I → gK.roots.toFinset := fun x ↦
    ⟨x.1 x_n, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hgK_ne).2 (by
      have hx0 : aeval x.1 (univarToMv x_n g) = 0 := x.2 (univarToMv x_n g) huniv_mem
      rw [aeval_univarToMv] at hx0
      simpa [gK, Polynomial.aeval_def] using hx0))⟩
  have htoRoot_inj : Function.Injective toRoot := fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  have hfinrank_le : Module.finrank k (MvPolynomial σ k ⧸ I) ≤ g.natDegree := by
    rw [← hZ_card, ← Nat.card_coe_set_eq]
    calc Nat.card (zeroLocus K I)
        ≤ Nat.card gK.roots.toFinset := Nat.card_le_card_of_injective toRoot htoRoot_inj
      _ = gK.roots.toFinset.card := by simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ gK.roots.card := Multiset.toFinset_card_le gK.roots
      _ ≤ gK.natDegree := Polynomial.card_roots' gK
      _ = g.natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective g
  have hdeg_eq : g.natDegree = Module.finrank k (MvPolynomial σ k ⧸ I) :=
    le_antisymm hle_finrank hfinrank_le
  have _ : Nontrivial (MvPolynomial σ k ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI_ne
  have hdeg_pos : 1 ≤ g.natDegree := by
    rw [hdeg_eq]
    exact Module.finrank_pos
  let e : AdjoinRoot g ≃ₐ[k] (MvPolynomial σ k ⧸ I) := adjoinRootEliminantEquiv I (X x_n) hdeg_eq
  let g_coord : σ → Polynomial k := fun i ↦
    if i = x_n then Polynomial.X
    else (Classical.choose (AdjoinRoot.mk_surjective (e.symm (Ideal.Quotient.mk I (X i))))) %ₘ g
  have hlast : g_coord x_n = Polynomial.X := by simp [g_coord]
  have hdeg_coord : ∀ i ≠ x_n, (g_coord i).degree < g.degree := by
    intro i hi
    have hgi : g_coord i =
        (Classical.choose
          (AdjoinRoot.mk_surjective (e.symm (Ideal.Quotient.mk I (X i))))) %ₘ g := by
      simp [g_coord, hi]
    rw [hgi]
    exact Polynomial.degree_modByMonic_lt _ hg_monic
  have hcomp_mk : ∀ p : Polynomial k,
      Polynomial.aeval (Ideal.Quotient.mk I (X x_n)) p =
        Ideal.Quotient.mk I (univarToMv x_n p) := fun p ↦ by
    have hcomp : (Ideal.Quotient.mkₐ k I).comp (Polynomial.aeval (X x_n : MvPolynomial σ k)) =
        Polynomial.aeval (Ideal.Quotient.mk I (X x_n)) := by
      apply Polynomial.algHom_ext; simp
    simpa [univarToMv_def] using (AlgHom.congr_fun hcomp p).symm
  have hsub : shapeBasis x_n g g_coord ⊆ (I : Set (MvPolynomial σ k)) := by
    rintro b hb
    rcases mem_shapeBasis_iff.1 hb with rfl | ⟨i, hi, rfl⟩
    · exact huniv_mem
    · rw [SetLike.mem_coe, shapeCoordGen_def, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
        sub_eq_zero, ← hcomp_mk]
      let p_i := Classical.choose (AdjoinRoot.mk_surjective (e.symm (Ideal.Quotient.mk I (X i))))
      have hp_i : AdjoinRoot.mk g p_i = e.symm (Ideal.Quotient.mk I (X i)) :=
        Classical.choose_spec (AdjoinRoot.mk_surjective (e.symm (Ideal.Quotient.mk I (X i))))
      have hmod : AdjoinRoot.mk g (g_coord i) = AdjoinRoot.mk g p_i := by
        have hgi : g_coord i = p_i %ₘ g := by simp [g_coord, p_i, hi]
        rw [hgi]
        have hdiv := congrArg (AdjoinRoot.mk g) (Polynomial.modByMonic_add_div p_i g)
        simpa [AdjoinRoot.mk_self] using hdiv
      have he_eq : e (AdjoinRoot.mk g (g_coord i)) = Ideal.Quotient.mk I (X i) := by
        rw [hmod, hp_i, e.apply_symm_apply]
      rw [← he_eq]
      exact adjoinRootEliminantEquiv_apply_mk I (X x_n) hdeg_eq (g_coord i)
  have hdvd : ∀ q : Polynomial k, univarToMv x_n q ∈ I → g ∣ q := by
    intro q hq
    rw [← Ideal.mem_span_singleton]
    change q ∈ Ideal.span {eliminant I (X x_n)}
    rw [span_eliminant_X_eq_comap I x_n, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    simpa [univarToMv_def] using hq
  have hI_eq : I = Ideal.span (shapeBasis x_n g g_coord) :=
    eq_span_shapeBasis_of_subset_of_univarToMv_mem_imp_dvd hx_n hg_monic hdeg_pos hsub hdvd
  refine ⟨g, g_coord, ?_⟩
  rw [hI_eq]
  exact isInShapePosition_span_shapeBasis hx_n hg_monic hdeg_pos hdeg_coord hlast

end RadicalConverse

end ShapePosition

end Papers.arxiv_2607_06397
