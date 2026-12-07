module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawon Pratiher, "A Simple Trigonometric
   Classification of Quintic Roots", arXiv:2603.28352v1, https://arxiv.org/abs/2603.28352v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Trigonometric Reduction of the Depressed Real Quintic

Formalizes Sections 2.1–2.4 of Sawon Pratiher, *"A Simple Trigonometric Classification of Quintic
Roots"* (`arXiv:2603.28352`): reduction of a general monic real quintic to depressed form by
Tschirnhaus translation, Vieta's root-sum relation, the quintuple-angle Chebyshev identity,
the trigonometric substitution $t = u \cos \theta$ for $m < 0$, the resulting bijection between
interior trigonometric zeros on $[0, \pi]$ and polynomial roots on $[-u, u]$, and endpoint sign
identities at $\theta = 0$ and $\theta = \pi$.

## Main declarations

* `Papers.«arxiv-2603.28352».monicQuintic`, `Papers.«arxiv-2603.28352».depressedQuintic`,
  `Papers.«arxiv-2603.28352».tschirnhausDepress`: monic quintic polynomials, depressed quintic
  polynomials, and Tschirnhaus depression via $z = t - a_4 / 5$, together with explicit
  coefficient formulas (`tschirnhausDepress_eq_depressedQuintic`) and root correspondence
  (`eval_tschirnhausDepress_iff`).
* `Papers.«arxiv-2603.28352».coeff_four_monicQuintic_comp_add`,
  `Papers.«arxiv-2603.28352».tschirnhaus_neg_shift_counterexample`: computation of the $t^4$
  coefficient $2 a_4$ under the opposite shift $z = t + a_4 / 5$ and an explicit counterexample at
  $a_4 = 5$.
* `Papers.«arxiv-2603.28352».vieta_sum_roots_depressedQuintic`,
  `Papers.«arxiv-2603.28352».vieta_fifth_root_depressedQuintic`,
  `Papers.«arxiv-2603.28352».vieta_sum_complex_roots_depressedQuintic`,
  `Papers.«arxiv-2603.28352».vieta_fifth_complex_root_depressedQuintic`: Vieta's vanishing sum
  $\sum_{i=0}^4 t_i = 0$ for the five real or complex roots of a depressed quintic.
* `Papers.«arxiv-2603.28352».chebyshev_T_five_eq`,
  `Papers.«arxiv-2603.28352».chebyshev_five_cos`: the degree-five Chebyshev polynomial
  $T_5(X) = 16 X^5 - 20 X^3 + 5 X$ and the quintuple-angle identity
  $16 \cos^5 \theta - 20 \cos^3 \theta + 5 \cos \theta = \cos(5\theta)$.
* `Papers.«arxiv-2603.28352».scaleU`, `Papers.«arxiv-2603.28352».trigAlpha`,
  `Papers.«arxiv-2603.28352».trigBeta`, `Papers.«arxiv-2603.28352».trigGamma`,
  `Papers.«arxiv-2603.28352».trigF`, `Papers.«arxiv-2603.28352».quinticTrigF`: scaling factor
  $u = 2\sqrt{-m}/\sqrt{5}$, trigonometric parameters $(\alpha, \beta, \gamma)$, and reduced
  trigonometric function $f(\theta) = \alpha \cos^2 \theta + \beta \cos \theta + \cos(5\theta) +
  \gamma$.
* `Papers.«arxiv-2603.28352».strictAntiOn_scaleU_mul_cos`,
  `Papers.«arxiv-2603.28352».bijOn_scaleU_mul_cos`,
  `Papers.«arxiv-2603.28352».quinticTrigF_eq_eval`,
  `Papers.«arxiv-2603.28352».quinticTrigF_eq_zero_iff`,
  `Papers.«arxiv-2603.28352».bijOn_zeroSet_quinticTrigF`: polynomial-trigonometric identity
  $f(\theta) = \frac{16}{u^5} P(u \cos \theta)$ for $m < 0$ and the induced bijection between
  zeros of $f$ in $[0, \pi]$ and roots of $P$ in $[-u, u]$.
* `Papers.«arxiv-2603.28352».trigF_zero`, `Papers.«arxiv-2603.28352».trigF_pi`,
  `Papers.«arxiv-2603.28352».quinticTrigF_zero`, `Papers.«arxiv-2603.28352».quinticTrigF_pi`,
  and boundary sign equivalences at $\theta = 0$ and $\theta = \pi$.

## Source correspondence

`arXiv:2603.28352`:

* Section 2.1 (`\label{eq:depressed}`): `monicQuintic`, `depressedQuintic`, `tschirnhausDepress`,
  `tschirnhausDepress_eq_depressedQuintic`, `eval_tschirnhausDepress_iff`,
  `coeff_four_monicQuintic_comp_add`, `tschirnhaus_neg_shift_counterexample`,
  `vieta_sum_roots_depressedQuintic`, `vieta_fifth_root_depressedQuintic`,
  `vieta_sum_complex_roots_depressedQuintic`, `vieta_fifth_complex_root_depressedQuintic`.
* Section 2.2 (`\label{eq:cheb5}`): `chebyshev_T_five_eq`, `chebyshev_five_cos`.
* Section 2.3 (`\label{eq:u_def}`, `\label{eq:after_sub}`, `\label{eq:matched}`,
  `\label{eq:params}`, `\label{eq:f_def}`, `\label{rem:n_zero}`): `scaleU`,
  `scaleU_eq_two_mul_sqrt_div`, `scaleU_pos`, `scaleU_sq`, `sixteen_mul_div_scaleU_sq`,
  `trigAlpha`, `trigBeta`, `trigGamma`, `trigF`, `quinticTrigF`, `quinticTrigF_of_n_eq_zero`.
* Section 2.4 (`\label{prop:fP}`, `\label{eq:fP}`, `\label{cor:bijection}`,
  `\label{eq:boundary}`, `\label{eq:boundary_vals}`): `strictAntiOn_scaleU_mul_cos`,
  `bijOn_scaleU_mul_cos`, `quinticTrigF_eq_eval`, `quinticTrigF_eq_zero_iff`,
  `bijOn_zeroSet_quinticTrigF`, `trigF_zero`, `trigF_pi`, `quinticTrigF_zero`,
  `quinticTrigF_pi`, `quinticTrigF_zero_lt_zero_iff`, `quinticTrigF_zero_gt_zero_iff`,
  `quinticTrigF_zero_eq_zero_iff`, `quinticTrigF_pi_lt_zero_iff`, `quinticTrigF_pi_gt_zero_iff`,
  `quinticTrigF_pi_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2603_28352

open Polynomial

/-! ### Section 2.1: Monic & Depressed Quintics, Tschirnhaus Depression, and Vieta's Sum -/

/-- The monic real quintic polynomial
$P(z) = z^5 + a_4 z^4 + a_3 z^3 + a_2 z^2 + a_1 z + a_0$. -/
noncomputable def monicQuintic (a₄ a₃ a₂ a₁ a₀ : ℝ) : ℝ[X] :=
  X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

theorem monicQuintic_def (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    monicQuintic a₄ a₃ a₂ a₁ a₀ =
      X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  simp [monicQuintic]

/-- Every monic quintic polynomial has degree `5`. -/
@[simp]
theorem natDegree_monicQuintic (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (monicQuintic a₄ a₃ a₂ a₁ a₀).natDegree = 5 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_) ?_
  · simp only [monicQuintic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    have h5 : k ≠ 5 := by omega
    have h4 : k ≠ 4 := by omega
    have h3 : k ≠ 3 := by omega
    have h2 : k ≠ 2 := by omega
    have h1 : (1 : ℕ) ≠ k := by omega
    have h0 : k ≠ 0 := by omega
    simp [h5, h4, h3, h2, h1, h0]
  · simp [monicQuintic, coeff_X_pow, coeff_C_mul]

/-- Every monic quintic polynomial is monic. -/
theorem monic_monicQuintic (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (monicQuintic a₄ a₃ a₂ a₁ a₀).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicQuintic]
  simp [monicQuintic, coeff_X_pow, coeff_C_mul]

@[simp, grind =]
theorem eval_monicQuintic (a₄ a₃ a₂ a₁ a₀ z : ℝ) :
    (monicQuintic a₄ a₃ a₂ a₁ a₀).eval z =
      z ^ 5 + a₄ * z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ := by
  simp [monicQuintic]

/-- The depressed real quintic polynomial $P(t) = t^5 + m t^3 + n t^2 + p t + q$, with zero
$t^4$ coefficient. -/
noncomputable def depressedQuintic (m n p q : ℝ) : ℝ[X] :=
  X ^ 5 + C m * X ^ 3 + C n * X ^ 2 + C p * X + C q

theorem depressedQuintic_def (m n p q : ℝ) :
    depressedQuintic m n p q = X ^ 5 + C m * X ^ 3 + C n * X ^ 2 + C p * X + C q := by
  simp [depressedQuintic]

/-- Every depressed quintic polynomial has degree `5`. -/
@[simp]
theorem natDegree_depressedQuintic (m n p q : ℝ) :
    (depressedQuintic m n p q).natDegree = 5 := by
  simpa [monicQuintic, depressedQuintic] using natDegree_monicQuintic 0 m n p q

/-- Every depressed quintic polynomial is monic. -/
theorem monic_depressedQuintic (m n p q : ℝ) :
    (depressedQuintic m n p q).Monic := by
  simpa [monicQuintic, depressedQuintic] using monic_monicQuintic 0 m n p q

@[simp, grind =]
theorem eval_depressedQuintic (m n p q t : ℝ) :
    (depressedQuintic m n p q).eval t = t ^ 5 + m * t ^ 3 + n * t ^ 2 + p * t + q := by
  simp [depressedQuintic]

/-- The $t^4$ coefficient of `depressedQuintic m n p q` vanishes. -/
@[simp]
theorem coeff_four_depressedQuintic (m n p q : ℝ) :
    (depressedQuintic m n p q).coeff 4 = 0 := by
  simp [depressedQuintic, coeff_X_pow, coeff_C_mul]

/-- The subleading coefficient `nextCoeff` of `depressedQuintic m n p q` vanishes. -/
@[simp]
theorem nextCoeff_depressedQuintic (m n p q : ℝ) :
    (depressedQuintic m n p q).nextCoeff = 0 := by
  rw [nextCoeff_of_natDegree_pos (by simp), natDegree_depressedQuintic]
  exact coeff_four_depressedQuintic m n p q

/-- The Tschirnhaus depression of `monicQuintic a₄ a₃ a₂ a₁ a₀` via $z = t - a_4 / 5$, eliminating
the quartic term. -/
noncomputable def tschirnhausDepress (a₄ a₃ a₂ a₁ a₀ : ℝ) : ℝ[X] :=
  (monicQuintic a₄ a₃ a₂ a₁ a₀).comp (X - C (a₄ / 5))

theorem tschirnhausDepress_def (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    tschirnhausDepress a₄ a₃ a₂ a₁ a₀ =
      (monicQuintic a₄ a₃ a₂ a₁ a₀).comp (X - C (a₄ / 5)) := by
  simp [tschirnhausDepress]

/-- Expanding `tschirnhausDepress a₄ a₃ a₂ a₁ a₀` explicitly as a `depressedQuintic`. -/
theorem tschirnhausDepress_eq_depressedQuintic (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    tschirnhausDepress a₄ a₃ a₂ a₁ a₀ =
      depressedQuintic
        (a₃ - 2 * a₄ ^ 2 / 5)
        (a₂ - 3 * a₃ * a₄ / 5 + 4 * a₄ ^ 3 / 25)
        (a₁ - 2 * a₂ * a₄ / 5 + 3 * a₃ * a₄ ^ 2 / 25 - 3 * a₄ ^ 4 / 125)
        (a₀ - a₁ * a₄ / 5 + a₂ * a₄ ^ 2 / 25 - a₃ * a₄ ^ 3 / 125 + 4 * a₄ ^ 5 / 3125) := by
  simp only [tschirnhausDepress, monicQuintic, depressedQuintic, add_comp, mul_comp, C_comp,
    X_pow_comp, X_comp]
  ring_nf
  ext k
  simp only [coeff_add, coeff_sub, coeff_neg, ← C_pow, ← map_ofNat C, coeff_mul_C,
    coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> ring

/-- The $t^4$ coefficient of `tschirnhausDepress a₄ a₃ a₂ a₁ a₀` is zero. -/
@[simp]
theorem coeff_four_tschirnhausDepress (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (tschirnhausDepress a₄ a₃ a₂ a₁ a₀).coeff 4 = 0 := by
  rw [tschirnhausDepress_eq_depressedQuintic]
  exact coeff_four_depressedQuintic _ _ _ _

/-- A real number $t$ is a root of `tschirnhausDepress a₄ a₃ a₂ a₁ a₀` if and only if
$t - a_4 / 5$ is a root of `monicQuintic a₄ a₃ a₂ a₁ a₀`. -/
theorem eval_tschirnhausDepress_iff (a₄ a₃ a₂ a₁ a₀ t : ℝ) :
    (tschirnhausDepress a₄ a₃ a₂ a₁ a₀).eval t = 0 ↔
      (monicQuintic a₄ a₃ a₂ a₁ a₀).eval (t - a₄ / 5) = 0 := by
  simp [tschirnhausDepress, eval_comp]

/-- Substituting $z = t + a_4 / 5$ into `monicQuintic a₄ a₃ a₂ a₁ a₀` yields a $t^4$ coefficient
of $2 a_4$ rather than $0$. -/
theorem coeff_four_monicQuintic_comp_add (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    ((monicQuintic a₄ a₃ a₂ a₁ a₀).comp (X + C (a₄ / 5))).coeff 4 = 2 * a₄ := by
  simp only [monicQuintic, add_comp, mul_comp, C_comp, X_pow_comp, X_comp]
  ring_nf
  simp only [coeff_add, ← C_pow, ← map_ofNat C, coeff_mul_C, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

/-- Counterexample showing that the shift $z = t + a_4 / 5$ fails to depress $z^5 + 5 z^4$,
leaving a $t^4$ coefficient of $10 \ne 0$. -/
theorem tschirnhaus_neg_shift_counterexample :
    ((monicQuintic 5 0 0 0 0).comp (X + C (5 / 5))).coeff 4 = 10 ∧
      ((monicQuintic 5 0 0 0 0).comp (X + C (5 / 5))).coeff 4 ≠ 0 := by
  rw [coeff_four_monicQuintic_comp_add]
  norm_num

private theorem sum_eq_zero_of_roots_eq_ofFn {K : Type*} [Field K]
    {P : K[X]} (hmon : P.Monic) (hdeg : P.natDegree = 5) (hcoeff : P.coeff 4 = 0)
    {t : Fin 5 → K} (ht : P.roots = Multiset.ofList (List.ofFn t)) :
    ∑ i : Fin 5, t i = 0 := by
  have hcard : P.roots.card = P.natDegree := by simp [ht, hdeg]
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [ht] at hprod
  have hvieta := Multiset.prod_X_sub_C_coeff (Multiset.ofList (List.ofFn t)) (k := 4) (by simp)
  rw [hprod] at hvieta
  have hcard' : (Multiset.ofList (List.ofFn t)).card - 4 = 1 := by simp
  rw [hcard', hcoeff] at hvieta
  simp only [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map, Function.comp_def,
    Multiset.prod_singleton, Multiset.map_id', Multiset.sum_coe, List.sum_ofFn,
    Fin.sum_univ_five, pow_one, neg_mul, one_mul] at hvieta
  rw [Fin.sum_univ_five]
  linear_combination hvieta

/-- **Vieta's root-sum relation** for a depressed real quintic splitting into five real roots
$t_0, \dots, t_4$: the sum of the five roots is zero. -/
theorem vieta_sum_roots_depressedQuintic {m n p q : ℝ} {t : Fin 5 → ℝ}
    (ht : (depressedQuintic m n p q).roots = Multiset.ofList (List.ofFn t)) :
    ∑ i : Fin 5, t i = 0 :=
  sum_eq_zero_of_roots_eq_ofFn (monic_depressedQuintic m n p q)
    (natDegree_depressedQuintic m n p q) (coeff_four_depressedQuintic m n p q) ht

/-- Any four real roots of a completely splitting depressed real quintic determine the fifth via
$t_4 = -(t_0 + t_1 + t_2 + t_3)$. -/
theorem vieta_fifth_root_depressedQuintic {m n p q : ℝ} {t : Fin 5 → ℝ}
    (ht : (depressedQuintic m n p q).roots = Multiset.ofList (List.ofFn t)) :
    t 4 = -(t 0 + t 1 + t 2 + t 3) := by
  have hsum := vieta_sum_roots_depressedQuintic ht
  rw [Fin.sum_univ_five] at hsum
  linear_combination hsum

/-- **Vieta's root-sum relation** over $\mathbb{C}$: the five complex roots of a depressed real
quintic sum to zero. -/
theorem vieta_sum_complex_roots_depressedQuintic {m n p q : ℝ} {t : Fin 5 → ℂ}
    (ht : ((depressedQuintic m n p q).map (algebraMap ℝ ℂ)).roots =
      Multiset.ofList (List.ofFn t)) :
    ∑ i : Fin 5, t i = 0 := by
  refine sum_eq_zero_of_roots_eq_ofFn
    ((monic_depressedQuintic m n p q).map (algebraMap ℝ ℂ))
    (by rw [natDegree_map, natDegree_depressedQuintic])
    (by simp [coeff_map]) ht

/-- Any four complex roots of a depressed real quintic determine the fifth via
$t_4 = -(t_0 + t_1 + t_2 + t_3)$. -/
theorem vieta_fifth_complex_root_depressedQuintic {m n p q : ℝ} {t : Fin 5 → ℂ}
    (ht : ((depressedQuintic m n p q).map (algebraMap ℝ ℂ)).roots =
      Multiset.ofList (List.ofFn t)) :
    t 4 = -(t 0 + t 1 + t 2 + t 3) := by
  have hsum := vieta_sum_complex_roots_depressedQuintic ht
  rw [Fin.sum_univ_five] at hsum
  linear_combination hsum

/-! ### Section 2.2: The Chebyshev Identity -/

/-- Explicit polynomial formula for the degree-five Chebyshev polynomial of the first kind:
$T_5(X) = 16 X^5 - 20 X^3 + 5 X$. -/
theorem chebyshev_T_five_eq :
    Polynomial.Chebyshev.T ℝ 5 = 16 * X ^ 5 - 20 * X ^ 3 + 5 * X := by
  have h2 : Polynomial.Chebyshev.T ℝ 2 = 2 * X ^ 2 - 1 := by
    rw [show (2 : ℤ) = 0 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    simp only [zero_add, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
    ring
  have h3 : Polynomial.Chebyshev.T ℝ 3 = 4 * X ^ 3 - 3 * X := by
    rw [show (3 : ℤ) = 1 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    rw [show (1 + 1 : ℤ) = 2 by rfl, h2]
    simp only [Polynomial.Chebyshev.T_one]
    ring
  have h4 : Polynomial.Chebyshev.T ℝ 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 := by
    rw [show (4 : ℤ) = 2 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    rw [show (2 + 1 : ℤ) = 3 by rfl, h3, h2]
    ring
  rw [show (5 : ℤ) = 3 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
  rw [show (3 + 1 : ℤ) = 4 by rfl, h4, h3]
  ring

/-- Quintuple-angle cosine identity
$16 \cos^5 \theta - 20 \cos^3 \theta + 5 \cos \theta = \cos(5\theta)$ for all
$\theta \in \mathbb{R}$. -/
theorem chebyshev_five_cos (θ : ℝ) :
    16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ = Real.cos (5 * θ) := by
  have h := congrArg (Polynomial.eval (Real.cos θ)) chebyshev_T_five_eq
  rw [Polynomial.Chebyshev.T_real_cos θ 5] at h
  simpa [Int.cast_ofNat] using h.symm

/-! ### Section 2.3: The Trigonometric Substitution (`m < 0`) -/

/-- Scaling factor $u = 2\sqrt{-m}/\sqrt{5}$ for the trigonometric substitution
$t = u \cos \theta$ of a depressed quintic with cubic coefficient $m < 0$. -/
noncomputable def scaleU (m : ℝ) : ℝ :=
  2 * Real.sqrt (-m) / Real.sqrt 5

theorem scaleU_def (m : ℝ) : scaleU m = 2 * Real.sqrt (-m) / Real.sqrt 5 := by
  simp [scaleU]

/-- Equivalent single-radical form $u = 2\sqrt{-m / 5}$. -/
theorem scaleU_eq_two_mul_sqrt_div (m : ℝ) : scaleU m = 2 * Real.sqrt (-m / 5) := by
  rw [scaleU]
  rcases le_or_gt m 0 with hm | hm
  · rw [Real.sqrt_div (neg_nonneg.2 hm) 5, mul_div_assoc]
  · have h1 : -m ≤ 0 := by linarith
    have h2 : -m / 5 ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2]
    ring

/-- For $m < 0$, the scaling factor $u = 2\sqrt{-m}/\sqrt{5}$ is strictly positive. -/
theorem scaleU_pos {m : ℝ} (hm : m < 0) : 0 < scaleU m := by
  rw [scaleU]
  exact div_pos (mul_pos zero_lt_two (Real.sqrt_pos.2 (neg_pos.2 hm)))
    (Real.sqrt_pos.2 (by norm_num))

/-- For $m \le 0$, $u^2 = -4 m / 5$. -/
theorem scaleU_sq {m : ℝ} (hm : m ≤ 0) : scaleU m ^ 2 = -4 * m / 5 := by
  rw [scaleU, div_pow, mul_pow, Real.sq_sqrt (neg_nonneg.2 hm),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  ring

/-- For $m < 0$, the rescaled cubic coefficient matches $-20$: $16 m / u^2 = -20$. -/
theorem sixteen_mul_div_scaleU_sq {m : ℝ} (hm : m < 0) : 16 * m / scaleU m ^ 2 = -20 := by
  rw [scaleU_sq hm.le]
  have hm0 : m ≠ 0 := hm.ne
  field_simp
  ring

/-- First trigonometric parameter $\alpha = 16 n / u^3$. -/
noncomputable def trigAlpha (m n : ℝ) : ℝ :=
  16 * n / scaleU m ^ 3

theorem trigAlpha_def (m n : ℝ) : trigAlpha m n = 16 * n / scaleU m ^ 3 := by
  simp [trigAlpha]

@[simp]
theorem trigAlpha_zero_right (m : ℝ) : trigAlpha m 0 = 0 := by
  simp [trigAlpha]

/-- Second trigonometric parameter $\beta = 16 p / u^4 - 5$. -/
noncomputable def trigBeta (m p : ℝ) : ℝ :=
  16 * p / scaleU m ^ 4 - 5

theorem trigBeta_def (m p : ℝ) : trigBeta m p = 16 * p / scaleU m ^ 4 - 5 := by
  simp [trigBeta]

/-- Third trigonometric parameter $\gamma = 16 q / u^5$. -/
noncomputable def trigGamma (m q : ℝ) : ℝ :=
  16 * q / scaleU m ^ 5

theorem trigGamma_def (m q : ℝ) : trigGamma m q = 16 * q / scaleU m ^ 5 := by
  simp [trigGamma]

@[simp]
theorem trigGamma_zero_right (m : ℝ) : trigGamma m 0 = 0 := by
  simp [trigGamma]

/-- The reduced trigonometric function
$f(\theta) = \alpha \cos^2 \theta + \beta \cos \theta + \cos(5\theta) + \gamma$. -/
noncomputable def trigF (α β γ θ : ℝ) : ℝ :=
  α * Real.cos θ ^ 2 + β * Real.cos θ + Real.cos (5 * θ) + γ

theorem trigF_def (α β γ θ : ℝ) :
    trigF α β γ θ = α * Real.cos θ ^ 2 + β * Real.cos θ + Real.cos (5 * θ) + γ := by
  simp [trigF]

/-- The reduced trigonometric function associated with `depressedQuintic m n p q` for $m < 0$. -/
noncomputable def quinticTrigF (m n p q θ : ℝ) : ℝ :=
  trigF (trigAlpha m n) (trigBeta m p) (trigGamma m q) θ

theorem quinticTrigF_def (m n p q θ : ℝ) :
    quinticTrigF m n p q θ = trigF (trigAlpha m n) (trigBeta m p) (trigGamma m q) θ := by
  simp [quinticTrigF]

/-- When $n = 0$, $\alpha = 0$ and the reduced trigonometric function simplifies to
$\beta \cos \theta + \cos(5\theta) + \gamma$. -/
theorem quinticTrigF_of_n_eq_zero (m p q θ : ℝ) :
    quinticTrigF m 0 p q θ = trigBeta m p * Real.cos θ + Real.cos (5 * θ) + trigGamma m q := by
  simp [quinticTrigF, trigF]

/-! ### Section 2.4: Bijection & Boundary Evaluations -/

/-- For $m < 0$, $\theta \mapsto u \cos \theta$ is strictly antitone on $[0, \pi]$. -/
theorem strictAntiOn_scaleU_mul_cos {m : ℝ} (hm : m < 0) :
    StrictAntiOn (fun θ ↦ scaleU m * Real.cos θ) (Set.Icc 0 Real.pi) :=
  fun _ h₁ _ h₂ hlt ↦ mul_lt_mul_of_pos_left (Real.strictAntiOn_cos h₁ h₂ hlt) (scaleU_pos hm)

/-- For $m < 0$, $\theta \mapsto u \cos \theta$ is a bijection from $[0, \pi]$ onto $[-u, u]$. -/
theorem bijOn_scaleU_mul_cos {m : ℝ} (hm : m < 0) :
    Set.BijOn (fun θ ↦ scaleU m * Real.cos θ) (Set.Icc 0 Real.pi)
      (Set.Icc (-scaleU m) (scaleU m)) := by
  have hu : 0 < scaleU m := scaleU_pos hm
  refine ⟨fun θ _ ↦ ?_, (strictAntiOn_scaleU_mul_cos hm).injOn, fun t ht ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · nlinarith [Real.neg_one_le_cos θ]
    · nlinarith [Real.cos_le_one θ]
  · refine ⟨Real.arccos (t / scaleU m), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    dsimp only
    have hlo : -1 ≤ t / scaleU m := by
      rw [le_div_iff₀ hu]
      linarith [ht.1]
    have hhi : t / scaleU m ≤ 1 := by
      rw [div_le_iff₀ hu]
      linarith [ht.2]
    rw [Real.cos_arccos hlo hhi, mul_div_cancel₀ _ hu.ne']

/-- Fundamental identity relating the reduced trigonometric function and the depressed quintic
for $m < 0$: $f(\theta) = \frac{16}{u^5} P(u \cos \theta)$ for all $\theta \in \mathbb{R}$. -/
theorem quinticTrigF_eq_eval {m : ℝ} (hm : m < 0) (n p q θ : ℝ) :
    quinticTrigF m n p q θ =
      (16 / scaleU m ^ 5) * (depressedQuintic m n p q).eval (scaleU m * Real.cos θ) := by
  have hu : scaleU m ≠ 0 := (scaleU_pos hm).ne'
  have hcubic : 16 * m / scaleU m ^ 2 = -20 := sixteen_mul_div_scaleU_sq hm
  rw [quinticTrigF, trigF, trigAlpha, trigBeta, trigGamma, ← chebyshev_five_cos θ,
    eval_depressedQuintic]
  calc
    16 * n / scaleU m ^ 3 * Real.cos θ ^ 2 + (16 * p / scaleU m ^ 4 - 5) * Real.cos θ +
        (16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ) + 16 * q / scaleU m ^ 5
      = 16 * Real.cos θ ^ 5 + (16 * m / scaleU m ^ 2) * Real.cos θ ^ 3 +
          (16 * n / scaleU m ^ 3) * Real.cos θ ^ 2 + (16 * p / scaleU m ^ 4) * Real.cos θ +
          16 * q / scaleU m ^ 5 := by
        rw [hcubic]
        ring
    _ = (16 / scaleU m ^ 5) *
          ((scaleU m * Real.cos θ) ^ 5 + m * (scaleU m * Real.cos θ) ^ 3 +
            n * (scaleU m * Real.cos θ) ^ 2 + p * (scaleU m * Real.cos θ) + q) := by
        field_simp [hu]

/-- For $m < 0$ and $\theta \in \mathbb{R}$, $f(\theta) = 0$ if and only if $u \cos \theta$ is a
root of `depressedQuintic m n p q`. -/
theorem quinticTrigF_eq_zero_iff {m : ℝ} (hm : m < 0) (n p q θ : ℝ) :
    quinticTrigF m n p q θ = 0 ↔
      (depressedQuintic m n p q).eval (scaleU m * Real.cos θ) = 0 := by
  rw [quinticTrigF_eq_eval hm]
  have hu : 16 / scaleU m ^ 5 ≠ 0 := by
    have := scaleU_pos hm
    positivity
  simp [hu]

/-- For $m < 0$, the substitution $\theta \mapsto u \cos \theta$ restricts to a bijection between
the zeros of $f$ in $[0, \pi]$ and the roots of `depressedQuintic m n p q` in $[-u, u]$. -/
theorem bijOn_zeroSet_quinticTrigF {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    Set.BijOn (fun θ ↦ scaleU m * Real.cos θ)
      {θ ∈ Set.Icc 0 Real.pi | quinticTrigF m n p q θ = 0}
      {t ∈ Set.Icc (-scaleU m) (scaleU m) | (depressedQuintic m n p q).eval t = 0} := by
  refine ⟨fun θ hθ ↦ ?_, (bijOn_scaleU_mul_cos hm).injOn.mono fun _ h ↦ h.1, fun t ht ↦ ?_⟩
  · exact ⟨(bijOn_scaleU_mul_cos hm).mapsTo hθ.1, (quinticTrigF_eq_zero_iff hm n p q θ).1 hθ.2⟩
  · obtain ⟨θ, hθIcc, rfl⟩ := (bijOn_scaleU_mul_cos hm).surjOn ht.1
    exact ⟨θ, ⟨hθIcc, (quinticTrigF_eq_zero_iff hm n p q θ).2 ht.2⟩, rfl⟩

/-- Boundary evaluation of `trigF` at $\theta = 0$: $f(0) = \alpha + \beta + 1 + \gamma$. -/
@[simp]
theorem trigF_zero (α β γ : ℝ) : trigF α β γ 0 = α + β + 1 + γ := by
  simp [trigF]

/-- Boundary evaluation of `trigF` at $\theta = \pi$: $f(\pi) = \alpha - \beta - 1 + \gamma$. -/
@[simp]
theorem trigF_pi (α β γ : ℝ) : trigF α β γ Real.pi = α - β - 1 + γ := by
  rw [trigF, ← chebyshev_five_cos Real.pi, Real.cos_pi]
  ring

/-- Boundary evaluation of `quinticTrigF` at $\theta = 0$ in terms of $P(u)$. -/
theorem quinticTrigF_zero {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    quinticTrigF m n p q 0 =
      (16 * (depressedQuintic m n p q).eval (scaleU m)) / scaleU m ^ 5 := by
  rw [quinticTrigF_eq_eval hm]
  simp [div_mul_eq_mul_div]

/-- Boundary evaluation of `quinticTrigF` at $\theta = \pi$ in terms of $P(-u)$. -/
theorem quinticTrigF_pi {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    quinticTrigF m n p q Real.pi =
      (16 * (depressedQuintic m n p q).eval (-scaleU m)) / scaleU m ^ 5 := by
  rw [quinticTrigF_eq_eval hm]
  simp [div_mul_eq_mul_div]

private lemma sixteen_div_scaleU_pow_five_pos {m : ℝ} (hm : m < 0) :
    0 < (16 : ℝ) / scaleU m ^ 5 := by
  have := scaleU_pos hm
  positivity

/-- For $m < 0$, $f(0) < 0$ if and only if $P(u) < 0$. -/
theorem quinticTrigF_zero_lt_zero_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    quinticTrigF m n p q 0 < 0 ↔ (depressedQuintic m n p q).eval (scaleU m) < 0 := by
  have hpos := sixteen_div_scaleU_pow_five_pos hm
  rw [quinticTrigF_eq_eval hm]
  simp only [Real.cos_zero, mul_one]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩

/-- For $m < 0$, $0 < f(0)$ if and only if $0 < P(u)$. -/
theorem quinticTrigF_zero_gt_zero_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    0 < quinticTrigF m n p q 0 ↔ 0 < (depressedQuintic m n p q).eval (scaleU m) := by
  rw [quinticTrigF_eq_eval hm, mul_pos_iff_of_pos_left (sixteen_div_scaleU_pow_five_pos hm)]
  simp

/-- For $m < 0$, $f(0) = 0$ if and only if $P(u) = 0$. -/
theorem quinticTrigF_zero_eq_zero_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    quinticTrigF m n p q 0 = 0 ↔ (depressedQuintic m n p q).eval (scaleU m) = 0 := by
  simpa using quinticTrigF_eq_zero_iff hm n p q 0

/-- For $m < 0$, $f(\pi) < 0$ if and only if $P(-u) < 0$. -/
theorem quinticTrigF_pi_lt_zero_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    quinticTrigF m n p q Real.pi < 0 ↔ (depressedQuintic m n p q).eval (-scaleU m) < 0 := by
  have hpos := sixteen_div_scaleU_pow_five_pos hm
  rw [quinticTrigF_eq_eval hm]
  simp only [Real.cos_pi, mul_neg, mul_one]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩

/-- For $m < 0$, $0 < f(\pi)$ if and only if $0 < P(-u)$. -/
theorem quinticTrigF_pi_gt_zero_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    0 < quinticTrigF m n p q Real.pi ↔ 0 < (depressedQuintic m n p q).eval (-scaleU m) := by
  rw [quinticTrigF_eq_eval hm, mul_pos_iff_of_pos_left (sixteen_div_scaleU_pow_five_pos hm)]
  simp

/-- For $m < 0$, $f(\pi) = 0$ if and only if $P(-u) = 0$. -/
theorem quinticTrigF_pi_eq_zero_iff {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    quinticTrigF m n p q Real.pi = 0 ↔ (depressedQuintic m n p q).eval (-scaleU m) = 0 := by
  simpa using quinticTrigF_eq_zero_iff hm n p q Real.pi

end Papers.arxiv_2603_28352
