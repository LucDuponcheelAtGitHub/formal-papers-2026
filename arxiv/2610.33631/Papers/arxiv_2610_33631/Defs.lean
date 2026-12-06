module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kumar Jha, R. Thangadurai, "On
   Lehmer's Problem", arXiv:2610.33631, https://arxiv.org/abs/2610.33631. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Definitions, Residue-Class Families, and Explicit Mahler-Measure Constants

This module formalizes the foundational polynomial classes, explicit Mahler-measure lower-bound
constants, comparison and example polynomial families, and basic algebraic/analytic API for
Piyush Kumar Jha and R. Thangadurai, "On Lehmer's Problem" (`arXiv:2610.33631v1`), proved entirely
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_33631.intMahlerMeasure`, `Papers.arxiv_2610_33631.IsReciprocal`,
  `Papers.arxiv_2610_33631.HasNoCyclotomicFactors`, `Papers.arxiv_2610_33631.IsNonCyclotomic`,
  `Papers.arxiv_2610_33631.monic_irreducible_int_iff_irreducible_rat`:
  integer-polynomial Mahler measure, reciprocal symmetry, absence of cyclotomic factors, and
  non-cyclotomicity, together with coefficient symmetry, reciprocal root inversion, Gauss's lemma,
  even-degree forcing, Kronecker strict positivity, and quadratic Mahler-measure formulas.
* `Papers.arxiv_2610_33631.classP`, `Papers.arxiv_2610_33631.singleResidueClass`,
  `Papers.arxiv_2610_33631.twoResidueClassDeg`, `Papers.arxiv_2610_33631.twoResidueClass`:
  the polynomial classes $\mathscr{P}$, $\mathscr{P}_{m,r}$, $\mathscr{P}_{m,a,b}(d)$, and
  $\mathscr{P}_{m,a,b}$.
* `Papers.arxiv_2610_33631.minModRep`, `Papers.arxiv_2610_33631.minModDist`,
  `Papers.arxiv_2610_33631.etaDelta`, `Papers.arxiv_2610_33631.etaK`,
  `Papers.arxiv_2610_33631.etaD0`, `Papers.arxiv_2610_33631.etaVSet`,
  `Papers.arxiv_2610_33631.etaVTerm`, `Papers.arxiv_2610_33631.etaVTop`,
  `Papers.arxiv_2610_33631.eta`, `Papers.arxiv_2610_33631.singleResidueBound`:
  the minimal modular representative $c \equiv r - 1 \pmod m$, $\delta = |c|$, explicit parameters
  $\Delta$, $K_\delta$, $D_0(m, \delta)$, $V(D_0)$, $\eta(m, \delta)$, and $c_{r,m} > 1$, together
  with monotonicity of $\log(x + 1) / x$ and exhaustive 5-branch classification.
* `Papers.arxiv_2610_33631.singleClassFamilyPoly`, `Papers.arxiv_2610_33631.comparisonPoly`,
  `Papers.arxiv_2610_33631.auxSparsePoly`, `Papers.arxiv_2610_33631.twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.twoClassLimitRoot`, `Papers.arxiv_2610_33631.quarticRhoPoly`,
  `Papers.arxiv_2610_33631.quarticRho`:
  the polynomial families $P_{d,A}$, $R_{d,c}$, $A_{d,c}$, $P_{d,A,B}$, the limiting root
  $R_{A,B}$, and the largest real root $\rho \in (17/10, 2)$ of $x^4 - x^3 - x^2 - x + 1$.

## Source correspondence

* `Piyush-Thanga-corrected.tex`, Section 1 (Theorem 1.1, Corollary 1.1, Equations (1.1)–(1.5),
  Remark 1.1, Theorem 1.2, Theorem 1.3, Theorem 1.4, Theorem 1.5).
* `Piyush-Thanga-corrected.tex`, Section 2 ($\mathscr{P}$), Section 3 (Equations (3.7)–(3.10)),
  Section 6 (Theorem 6.3), Section 8 (Equation (8.1)), and Section 10 (Lemma 10.1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_33631

open Polynomial

/-! ### Part 1: Polynomial predicates on `ℤ[X]` and Mahler measure -/

/-- The Mahler measure $M(P)$ of an integer polynomial $P \in \mathbb{Z}[X]$, computed via its
canonical image in $\mathbb{C}[X]$. -/
noncomputable def intMahlerMeasure (P : ℤ[X]) : ℝ :=
  (P.map (Int.castRingHom ℂ)).mahlerMeasure

/-- Unfolding equation for `intMahlerMeasure`. -/
theorem intMahlerMeasure_def (P : ℤ[X]) :
    intMahlerMeasure P = (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rfl

/-- `intMahlerMeasure P` simplifies directly to `(P.map (Int.castRingHom ℂ)).mahlerMeasure`. -/
@[simp]
theorem intMahlerMeasure_eq (P : ℤ[X]) :
    intMahlerMeasure P = (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rfl

/-- An integer polynomial $P \in \mathbb{Z}[X]$ is *reciprocal* if $P^* = P$, where
$P^*(X) = X^{\deg P} P(1 / X)$ is `Polynomial.reverse P`. -/
def IsReciprocal (P : ℤ[X]) : Prop :=
  P.reverse = P

/-- Unfolding equation for `IsReciprocal`. -/
theorem isReciprocal_def (P : ℤ[X]) : IsReciprocal P = (P.reverse = P) := by
  rfl

/-- `IsReciprocal P` holds if and only if `P.reverse = P`. -/
@[simp]
theorem isReciprocal_iff {P : ℤ[X]} : IsReciprocal P ↔ P.reverse = P := by
  rfl

/-- Coefficient symmetry $a_j = a_{d - j}$ ($0 \le j \le d$) for a reciprocal polynomial. -/
theorem IsReciprocal.coeff_symm {P : ℤ[X]} (hP : IsReciprocal P) {j : ℕ}
    (hj : j ≤ P.natDegree) : P.coeff j = P.coeff (P.natDegree - j) := by
  have hrev : P.reverse = P := isReciprocal_iff.mp hP
  calc
    P.coeff j = P.reverse.coeff j := by rw [hrev]
    _ = P.coeff (revAt P.natDegree j) := coeff_reverse P j
    _ = P.coeff (P.natDegree - j) := by rw [revAt_le hj]

/-- `P` is reciprocal if and only if its coefficients are symmetric across `0, …, P.natDegree`. -/
theorem isReciprocal_iff_coeff_symm {P : ℤ[X]} :
    IsReciprocal P ↔ ∀ j ≤ P.natDegree, P.coeff j = P.coeff (P.natDegree - j) := by
  refine ⟨fun hP j hj ↦ hP.coeff_symm hj, fun h ↦ isReciprocal_iff.mpr ?_⟩
  ext j
  rw [coeff_reverse]
  rcases le_or_gt j P.natDegree with hj | hj
  · rw [revAt_le hj, ← h j hj]
  · rw [revAt_eq_self_of_lt hj]

/-- For a monic polynomial with constant term $1$, reciprocal symmetry is equivalent to symmetry of
the interior coefficients $1 \le j \le \deg P - 1$. -/
theorem isReciprocal_iff_coeff_symm_interior {P : ℤ[X]} (hm : P.Monic) (h0 : P.coeff 0 = 1) :
    IsReciprocal P ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ P.natDegree - 1 → P.coeff j = P.coeff (P.natDegree - j) := by
  rw [isReciprocal_iff_coeff_symm]
  refine ⟨fun h j hj1 hj2 ↦ h j (by omega), fun h j hj ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [h0, hm.coeff_natDegree]
  · rcases eq_or_lt_of_le hj with rfl | hj_lt
    · simp [h0, hm.coeff_natDegree]
    · exact h j (by omega) (by omega)

/-- Every monic reciprocal polynomial has constant coefficient $1$. -/
theorem IsReciprocal.coeff_zero_eq_one {P : ℤ[X]} (hm : P.Monic) (hr : IsReciprocal P) :
    P.coeff 0 = 1 := by
  have hrev : P.reverse = P := isReciprocal_iff.mp hr
  rw [← hrev, coeff_zero_reverse, hm.leadingCoeff]

/-- Functional equation $P(z^{-1}) z^{\deg P} = P(z)$ in $\mathbb{C}$ for nonzero $z$ and
reciprocal $P \in \mathbb{Z}[X]$. -/
theorem IsReciprocal.eval_inv_mul_pow {P : ℤ[X]} (hr : IsReciprocal P) {z : ℂ} (hz : z ≠ 0) :
    (P.map (Int.castRingHom ℂ)).eval z⁻¹ * z ^ P.natDegree =
      (P.map (Int.castRingHom ℂ)).eval z := by
  have hrev : P.reverse = P := isReciprocal_iff.mp hr
  simpa only [eval_map, hrev] using P.eval₂_inv_reverse_mul_pow (Int.castRingHom ℂ) hz

/-- For a reciprocal polynomial $P \in \mathbb{Z}[X]$ and $z \in \mathbb{C}^\times$, $z^{-1}$ is a
root of $P$ if and only if $z$ is a root of $P$. -/
theorem IsReciprocal.isRoot_inv_iff {P : ℤ[X]} (hr : IsReciprocal P) {z : ℂ} (hz : z ≠ 0) :
    (P.map (Int.castRingHom ℂ)).IsRoot z⁻¹ ↔ (P.map (Int.castRingHom ℂ)).IsRoot z := by
  have hrev : P.reverse = P := isReciprocal_iff.mp hr
  simpa only [IsRoot.def, eval_map, hrev] using
    P.eval₂_inv_reverse_eq_zero_iff (Int.castRingHom ℂ) hz

/-- An integer polynomial $P \in \mathbb{Z}[X]$ *has no cyclotomic factors* if no cyclotomic
polynomial $\Phi_n(X) \in \mathbb{Z}[X]$ ($n \ge 1$) divides $P$ in $\mathbb{Z}[X]$. -/
def HasNoCyclotomicFactors (P : ℤ[X]) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Polynomial.cyclotomic n ℤ ∣ P

/-- Unfolding equation for `HasNoCyclotomicFactors`. -/
theorem hasNoCyclotomicFactors_def (P : ℤ[X]) :
    HasNoCyclotomicFactors P = ∀ n : ℕ, 0 < n → ¬ Polynomial.cyclotomic n ℤ ∣ P := by
  rfl

/-- Simp characterization of `HasNoCyclotomicFactors`. -/
@[simp]
theorem hasNoCyclotomicFactors_iff {P : ℤ[X]} :
    HasNoCyclotomicFactors P ↔ ∀ n : ℕ, 0 < n → ¬ Polynomial.cyclotomic n ℤ ∣ P := by
  rfl

/-- A monic integer polynomial has no cyclotomic factors if and only if none of its complex roots
is a root of unity. -/
theorem hasNoCyclotomicFactors_iff_no_rootOfUnity {P : ℤ[X]} (hP : P.Monic) :
    HasNoCyclotomicFactors P ↔ ∀ z ∈ P.aroots ℂ, ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := by
  rw [hasNoCyclotomicFactors_iff]
  refine ⟨fun hnc z hz n hn hzn ↦ ?_, fun hnoroot n hn hdvd ↦ ?_⟩
  · have hPz : aeval z P = 0 := (mem_aroots.mp hz).2
    obtain ⟨m, hm, hprim⟩ := IsPrimitiveRoot.exists_pos hzn hn.ne'
    have hmin : Polynomial.cyclotomic m ℚ = minpoly ℚ z :=
      Polynomial.cyclotomic_eq_minpoly_rat hprim hm
    have hdvd_rat : (Polynomial.cyclotomic m ℤ).map (Int.castRingHom ℚ) ∣
        P.map (Int.castRingHom ℚ) := by
      rw [map_cyclotomic_int, hmin]
      refine minpoly.dvd ℚ z ?_
      rw [← algebraMap_int_eq, aeval_map_algebraMap, hPz]
    have hdvd_int : Polynomial.cyclotomic m ℤ ∣ P :=
      (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
        (cyclotomic.monic m ℤ).isPrimitive).mpr hdvd_rat
    exact hnc m hm hdvd_int
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hprim : IsPrimitiveRoot ζ n := by
      simpa [ζ, mul_div_assoc] using Complex.isPrimitiveRoot_exp n hn.ne'
    have hcyc_zero : aeval ζ (Polynomial.cyclotomic n ℤ) = 0 := by
      rw [aeval_def, ← eval_map, map_cyclotomic]
      exact hprim.isRoot_cyclotomic hn
    obtain ⟨Q, rfl⟩ := hdvd
    have hPQ_zero : aeval ζ (Polynomial.cyclotomic n ℤ * Q) = 0 := by
      rw [aeval_mul, hcyc_zero, zero_mul]
    have hmem : ζ ∈ (Polynomial.cyclotomic n ℤ * Q).aroots ℂ :=
      mem_aroots.mpr ⟨hP.ne_zero, hPQ_zero⟩
    exact hnoroot ζ hmem n hn hprim.pow_eq_one

/-- An integer polynomial $P \in \mathbb{Z}[X]$ is *non-cyclotomic* if $P \ne \Phi_n$ for every
$n \ge 1$. -/
def IsNonCyclotomic (P : ℤ[X]) : Prop :=
  ∀ n : ℕ, 0 < n → P ≠ Polynomial.cyclotomic n ℤ

/-- Unfolding equation for `IsNonCyclotomic`. -/
theorem isNonCyclotomic_def (P : ℤ[X]) :
    IsNonCyclotomic P = ∀ n : ℕ, 0 < n → P ≠ Polynomial.cyclotomic n ℤ := by
  rfl

/-- Simp characterization of `IsNonCyclotomic`. -/
@[simp]
theorem isNonCyclotomic_iff {P : ℤ[X]} :
    IsNonCyclotomic P ↔ ∀ n : ℕ, 0 < n → P ≠ Polynomial.cyclotomic n ℤ := by
  rfl

/-- For a monic irreducible polynomial $P \in \mathbb{Z}[X]$, having no cyclotomic factors is
equivalent to not being equal to any cyclotomic polynomial $\Phi_n$. -/
theorem hasNoCyclotomicFactors_iff_isNonCyclotomic {P : ℤ[X]} (hm : P.Monic)
    (hirr : Irreducible P) : HasNoCyclotomicFactors P ↔ IsNonCyclotomic P := by
  rw [hasNoCyclotomicFactors_iff, isNonCyclotomic_iff]
  refine ⟨fun hnc n hn hEq ↦ hnc n hn (hEq ▸ dvd_rfl), fun hne n hn hdvd ↦ ?_⟩
  have hassoc : Associated (Polynomial.cyclotomic n ℤ) P :=
    (cyclotomic.irreducible hn).associated_of_dvd hirr hdvd
  obtain ⟨u, hu⟩ := hassoc
  have hlc : (u : ℤ[X]).leadingCoeff = 1 := by
    have h1 := congrArg leadingCoeff hu
    rw [leadingCoeff_mul, (cyclotomic.monic n ℤ).leadingCoeff, one_mul, hm.leadingCoeff] at h1
    exact h1
  have hdeg_u : (u : ℤ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
  have hu_eq_one : (u : ℤ[X]) = 1 := by
    rw [eq_C_of_natDegree_eq_zero hdeg_u, ← hdeg_u, ← leadingCoeff, hlc, C_1]
  rw [hu_eq_one, mul_one] at hu
  exact hne n hn hu.symm

/-- Gauss's lemma for monic integer polynomials: $P \in \mathbb{Z}[X]$ is irreducible in
$\mathbb{Z}[X]$ if and only if its image in $\mathbb{Q}[X]$ is irreducible. -/
theorem monic_irreducible_int_iff_irreducible_rat {P : ℤ[X]} (hm : P.Monic) :
    Irreducible P ↔ Irreducible (P.map (Int.castRingHom ℚ)) := by
  simpa [algebraMap_int_eq] using hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)

/-- Every monic reciprocal polynomial in $\mathbb{Z}[X]$ with no cyclotomic factors has even
degree (since odd degree would force $-1$ to be a root, so $\Phi_2(X) = X + 1 \mid P$). -/
theorem even_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors {P : ℤ[X]} (hm : P.Monic)
    (hr : IsReciprocal P) (hnc : HasNoCyclotomicFactors P) : Even P.natDegree := by
  by_contra hnot_even
  have hodd : Odd P.natDegree := Nat.not_even_iff_odd.mp hnot_even
  have heval := hr.eval_inv_mul_pow (by norm_num : (-1 : ℂ) ≠ 0)
  rw [inv_neg, inv_one, hodd.neg_one_pow] at heval
  have hroot : (P.map (Int.castRingHom ℂ)).eval (-1 : ℂ) = 0 := by
    linear_combination -heval / 2
  have haeval : aeval (-1 : ℂ) P = 0 := by
    rwa [aeval_def, ← eval_map]
  have hmem : (-1 : ℂ) ∈ P.aroots ℂ := mem_aroots.mpr ⟨hm.ne_zero, haeval⟩
  exact (hasNoCyclotomicFactors_iff_no_rootOfUnity hm).mp hnc (-1) hmem 2 (by decide) (by norm_num)

/-- A nonconstant monic reciprocal polynomial in $\mathbb{Z}[X]$ with no cyclotomic factors has
degree at least $2$. -/
theorem two_le_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors {P : ℤ[X]} (hm : P.Monic)
    (hr : IsReciprocal P) (hnc : HasNoCyclotomicFactors P) (hd : 1 ≤ P.natDegree) :
    2 ≤ P.natDegree := by
  obtain ⟨k, hk⟩ := even_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors hm hr hnc
  omega

/-- Kronecker's theorem in strict form: a nonconstant monic integer polynomial with nonzero
constant term and no cyclotomic factors has Mahler measure strictly greater than $1$. -/
theorem one_lt_mahlerMeasure_of_hasNoCyclotomicFactors {P : ℤ[X]} (hm : P.Monic)
    (hd : 1 ≤ P.natDegree) (h0 : P.coeff 0 ≠ 0) (hnc : HasNoCyclotomicFactors P) :
    1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hle : 1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    one_le_mahlerMeasure_of_ne_zero hm.ne_zero
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hX : ¬ X ∣ P := by
    intro hdvd
    rw [X_dvd_iff] at hdvd
    exact h0 hdvd
  have hpdeg : P.degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero]
    exact_mod_cast (by omega : P.natDegree ≠ 0)
  obtain ⟨n, hn, hdvd⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one heq.symm hX hpdeg
  exact hnc n hn hdvd

/-- Every nonconstant monic reciprocal polynomial in $\mathbb{Z}[X]$ with no cyclotomic factors has
Mahler measure strictly greater than $1$. -/
theorem one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors {P : ℤ[X]} (hm : P.Monic)
    (hr : IsReciprocal P) (hd : 1 ≤ P.natDegree) (hnc : HasNoCyclotomicFactors P) :
    1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
  one_lt_mahlerMeasure_of_hasNoCyclotomicFactors hm hd
    (by rw [hr.coeff_zero_eq_one hm]; exact one_ne_zero) hnc

/-- Every monic reciprocal quadratic in $\mathbb{Z}[X]$ has the form $X^2 + a X + 1$. -/
theorem eq_quadratic_of_monic_reciprocal_natDegree_two {P : ℤ[X]} (hm : P.Monic)
    (hr : IsReciprocal P) (hd : P.natDegree = 2) :
    P = X ^ 2 + C (P.coeff 1) * X + 1 := by
  have h0 : P.coeff 0 = 1 := hr.coeff_zero_eq_one hm
  have h2 : P.coeff 2 = 1 := by rw [← hd, hm.coeff_natDegree]
  ext n
  rcases n with _ | _ | _ | n
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one, h0]
    norm_num
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    norm_num
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one, h2]
    norm_num
  · have hlt : P.natDegree < n + 3 := by omega
    simp only [coeff_eq_zero_of_natDegree_lt hlt, coeff_add, coeff_X_pow, coeff_C_mul,
      coeff_X, coeff_one]
    norm_num

/-- If the reciprocal quadratic $X^2 + a X + 1 \in \mathbb{Z}[X]$ has no cyclotomic factors, then
$|a| \ge 3$ (excluding $\Phi_1^2, \Phi_6, \Phi_4, \Phi_3, \Phi_2^2$ at $a = -2, -1, 0, 1, 2$). -/
theorem three_le_abs_of_quadratic_hasNoCyclotomicFactors {a : ℤ}
    (hnc : HasNoCyclotomicFactors (X ^ 2 + C a * X + 1)) : 3 ≤ |a| := by
  have hmon : (X ^ 2 + C a * X + 1 : ℤ[X]).Monic := by monicity!
  have hnoroot := (hasNoCyclotomicFactors_iff_no_rootOfUnity hmon).mp hnc
  have hfalse (z : ℂ) (n : ℕ) (hn : 0 < n)
      (hz : z ^ 2 + (a : ℂ) * z + 1 = 0) (hpow : z ^ n = 1) : False := by
    have haeval : aeval z (X ^ 2 + C a * X + 1 : ℤ[X]) = 0 := by simpa using hz
    exact hnoroot z (mem_aroots.mpr ⟨hmon.ne_zero, haeval⟩) n hn hpow
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  by_contra hlt
  push Not at hlt
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
  interval_cases a
  · exact hfalse 1 1 (by decide) (by norm_num) (by norm_num)
  · let z₆ : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
    have hz₆ : z₆ ^ 2 + ((-1 : ℤ) : ℂ) * z₆ + 1 = 0 := by
      calc
        z₆ ^ 2 + ((-1 : ℤ) : ℂ) * z₆ + 1 =
            (Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 + 3) / 4 := by
          dsimp [z₆]; push_cast; ring
        _ = 0 := by rw [Complex.I_sq, hsq3]; norm_num
    have hpow₆ : z₆ ^ 6 = 1 := by
      have hz3 : z₆ ^ 3 = -1 := by
        have h : z₆ ^ 3 + 1 = (z₆ + 1) * (z₆ ^ 2 + ((-1 : ℤ) : ℂ) * z₆ + 1) := by
          push_cast; ring
        rw [hz₆, mul_zero] at h
        linear_combination h
      calc
        z₆ ^ 6 = (z₆ ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hz3]; norm_num
    exact hfalse z₆ 6 (by decide) hz₆ hpow₆
  · exact hfalse Complex.I 4 (by decide) (by simp) Complex.I_pow_four
  · let z₃ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
    have hz₃ : z₃ ^ 2 + ((1 : ℤ) : ℂ) * z₃ + 1 = 0 := by
      calc
        z₃ ^ 2 + ((1 : ℤ) : ℂ) * z₃ + 1 =
            (Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 + 3) / 4 := by
          dsimp [z₃]; push_cast; ring
        _ = 0 := by rw [Complex.I_sq, hsq3]; norm_num
    have hpow₃ : z₃ ^ 3 = 1 := by
      have h : z₃ ^ 3 - 1 = (z₃ - 1) * (z₃ ^ 2 + ((1 : ℤ) : ℂ) * z₃ + 1) := by
        push_cast; ring
      rw [hz₃, mul_zero] at h
      linear_combination h
    exact hfalse z₃ 3 (by decide) hz₃ hpow₃
  · exact hfalse (-1) 2 (by decide) (by norm_num) (by norm_num)

/-- Closed-form Mahler measure of $X^2 + a X + 1 \in \mathbb{Z}[X]$ whenever $|a| \ge 2$:
$$M(X^2 + a X + 1) = \frac{|a| + \sqrt{a^2 - 4}}{2}.$$ -/
theorem mahlerMeasure_quadratic_of_two_le_abs {a : ℤ} (ha : 2 ≤ |a|) :
    ((X ^ 2 + C a * X + 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure =
      (|(a : ℝ)| + Real.sqrt ((a : ℝ) ^ 2 - 4)) / 2 := by
  have ha_real : (2 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
  have hdisc_nonneg : 0 ≤ (a : ℝ) ^ 2 - 4 := by
    have hsq : (4 : ℝ) ≤ |(a : ℝ)| ^ 2 := by nlinarith
    rw [sq_abs] at hsq
    linarith
  set s : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (a : ℝ) ^ 2 - 4 := Real.sq_sqrt hdisc_nonneg
  let r₁ : ℝ := (-(a : ℝ) + s) / 2
  let r₂ : ℝ := (-(a : ℝ) - s) / 2
  have hvieta_sum : r₁ + r₂ = -(a : ℝ) := by dsimp [r₁, r₂]; ring
  have hvieta_mul : r₁ * r₂ = 1 := by
    dsimp [r₁, r₂]
    nlinarith [hs_sq]
  have hmap : (X ^ 2 + C a * X + 1 : ℤ[X]).map (Int.castRingHom ℂ) =
      (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      Polynomial.map_one, Int.coe_castRingHom]
    have hsumC : (a : ℂ) = -((r₁ : ℂ) + (r₂ : ℂ)) := by
      exact_mod_cast (neg_eq_iff_eq_neg.mpr hvieta_sum).symm
    have hmulC : (1 : ℂ) = (r₁ : ℂ) * (r₂ : ℂ) := by
      exact_mod_cast hvieta_mul.symm
    rw [hsumC, map_neg, map_add, ← C_1, hmulC, map_mul]
    ring
  rw [hmap, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt 0 a with ha_pos | ha_neg
  · have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by
      rwa [abs_of_nonneg (by exact_mod_cast ha_pos)] at ha_real
    have hs_lt_a : s < (a : ℝ) := by
      have hlt : s ^ 2 < (a : ℝ) ^ 2 := by linarith
      nlinarith
    have hr₂_neg : r₂ ≤ -1 := by dsimp [r₂]; linarith
    have habs_r₂ : |r₂| = ((a : ℝ) + s) / 2 := by
      rw [abs_of_nonpos (by linarith)]
      dsimp [r₂]; ring
    have hr₁_nonpos : r₁ ≤ 0 := by dsimp [r₁]; linarith
    have hr₁_ge_neg1 : -1 ≤ r₁ := by
      have : r₁ * (-r₂) = -1 := by linarith [hvieta_mul]
      nlinarith
    have habs_r₁ : |r₁| ≤ 1 := abs_le.mpr ⟨hr₁_ge_neg1, by linarith⟩
    rw [max_eq_left habs_r₁, max_eq_right (by linarith : 1 ≤ |r₂|), one_mul, habs_r₂,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ a)]
  · have ha_le_neg2 : (a : ℝ) ≤ -2 := by
      have : -(a : ℝ) ≥ 2 := by
        rwa [abs_of_neg (by exact_mod_cast ha_neg)] at ha_real
      linarith
    have hs_lt_nega : s < -(a : ℝ) := by
      have hlt : s ^ 2 < (-(a : ℝ)) ^ 2 := by linarith
      nlinarith
    have hr₁_ge1 : 1 ≤ r₁ := by dsimp [r₁]; linarith
    have habs_r₁ : |r₁| = (-(a : ℝ) + s) / 2 := abs_of_nonneg (by linarith)
    have hr₂_pos : 0 ≤ r₂ := by dsimp [r₂]; linarith
    have hr₂_le1 : r₂ ≤ 1 := by nlinarith [hvieta_mul, hr₁_ge1, hr₂_pos]
    have habs_r₂ : |r₂| ≤ 1 := abs_le.mpr ⟨by linarith, hr₂_le1⟩
    rw [max_eq_right (by linarith : 1 ≤ |r₁|), max_eq_left habs_r₂, mul_one, habs_r₁,
      abs_of_neg (by linarith : (a : ℝ) < 0)]

/-- Every quadratic $X^2 + a X + 1 \in \mathbb{Z}[X]$ with no cyclotomic factors has Mahler measure
at least $(3 + \sqrt{5}) / 2$. -/
theorem three_add_sqrt_five_div_two_le_mahlerMeasure_quadratic {a : ℤ}
    (hnc : HasNoCyclotomicFactors (X ^ 2 + C a * X + 1)) :
    (3 + Real.sqrt 5) / 2 ≤
      ((X ^ 2 + C a * X + 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure := by
  have ha3 : 3 ≤ |a| := three_le_abs_of_quadratic_hasNoCyclotomicFactors hnc
  rw [mahlerMeasure_quadratic_of_two_le_abs (by omega)]
  have ha_real : (3 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha3
  have hsq : (5 : ℝ) ≤ (a : ℝ) ^ 2 - 4 := by
    have : (9 : ℝ) ≤ |(a : ℝ)| ^ 2 := by nlinarith
    rw [sq_abs] at this
    linarith
  have hsqrt : Real.sqrt 5 ≤ Real.sqrt ((a : ℝ) ^ 2 - 4) := Real.sqrt_le_sqrt hsq
  linarith

/-- If $|a| \ge 4$, then $X^2 + a X + 1 \in \mathbb{Z}[X]$ has Mahler measure at least
$2 + \sqrt{3}$. -/
theorem two_add_sqrt_three_le_mahlerMeasure_quadratic {a : ℤ} (ha : 4 ≤ |a|) :
    2 + Real.sqrt 3 ≤
      ((X ^ 2 + C a * X + 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [mahlerMeasure_quadratic_of_two_le_abs (by omega)]
  have ha_real : (4 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
  have hsq : (2 * Real.sqrt 3) ^ 2 ≤ (a : ℝ) ^ 2 - 4 := by
    have h1 : (2 * Real.sqrt 3) ^ 2 = 12 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 : (16 : ℝ) ≤ |(a : ℝ)| ^ 2 := by nlinarith
    rw [sq_abs] at h2
    linarith
  have hsqrt : 2 * Real.sqrt 3 ≤ Real.sqrt ((a : ℝ) ^ 2 - 4) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-! ### Part 2: Polynomial collections `\mathscr{P}`, `\mathscr{P}_{m,r}`, `\mathscr{P}_{m,a,b}` -/

/-- The ambient class $\mathscr{P}$ of all monic, irreducible, reciprocal, non-cyclotomic
polynomials in $\mathbb{Z}[X]$ of degree at least $2$. -/
def classP : Set ℤ[X] :=
  {P : ℤ[X] | P.Monic ∧ Irreducible P ∧ IsReciprocal P ∧ IsNonCyclotomic P ∧ 2 ≤ P.natDegree}

/-- Unfolding equation for `classP`. -/
theorem classP_def :
    classP = {P : ℤ[X] |
      P.Monic ∧ Irreducible P ∧ IsReciprocal P ∧ IsNonCyclotomic P ∧ 2 ≤ P.natDegree} := by
  rfl

/-- Membership characterization for `classP`. -/
@[simp]
theorem mem_classP_iff {P : ℤ[X]} :
    P ∈ classP ↔
      P.Monic ∧ Irreducible P ∧ IsReciprocal P ∧ IsNonCyclotomic P ∧ 2 ≤ P.natDegree := by
  rfl

/-- Every $P \in \mathscr{P}$ has no cyclotomic factors in $\mathbb{Z}[X]$. -/
theorem hasNoCyclotomicFactors_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) :
    HasNoCyclotomicFactors P := by
  rcases mem_classP_iff.mp hP with ⟨hm, hirr, -, hnc, -⟩
  exact (hasNoCyclotomicFactors_iff_isNonCyclotomic hm hirr).mpr hnc

/-- Every $P \in \mathscr{P}$ has even degree. -/
theorem even_natDegree_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) : Even P.natDegree := by
  rcases mem_classP_iff.mp hP with ⟨hm, -, hr, -, -⟩
  exact even_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors hm hr
    (hasNoCyclotomicFactors_of_mem_classP hP)

/-- Every $P \in \mathscr{P}$ has constant term $1$. -/
theorem coeff_zero_eq_one_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) : P.coeff 0 = 1 := by
  rcases mem_classP_iff.mp hP with ⟨hm, -, hr, -, -⟩
  exact hr.coeff_zero_eq_one hm

/-- The single-residue polynomial class $\mathscr{P}_{m,r}$ consisting of all $P \in \mathscr{P}$
whose interior coefficients $a_j$ ($1 \le j \le \deg P - 1$) satisfy $a_j \equiv r \pmod m$. -/
def singleResidueClass (m : ℕ) (r : ℤ) : Set ℤ[X] :=
  {P ∈ classP | ∀ j : ℕ, 1 ≤ j → j ≤ P.natDegree - 1 → P.coeff j ≡ r [ZMOD (m : ℤ)]}

/-- Unfolding equation for `singleResidueClass`. -/
theorem singleResidueClass_def (m : ℕ) (r : ℤ) :
    singleResidueClass m r =
      {P ∈ classP | ∀ j : ℕ, 1 ≤ j → j ≤ P.natDegree - 1 → P.coeff j ≡ r [ZMOD (m : ℤ)]} := by
  rfl

/-- Membership characterization for `singleResidueClass`. -/
@[simp]
theorem mem_singleResidueClass_iff {m : ℕ} {r : ℤ} {P : ℤ[X]} :
    P ∈ singleResidueClass m r ↔
      P ∈ classP ∧ ∀ j : ℕ, 1 ≤ j → j ≤ P.natDegree - 1 → P.coeff j ≡ r [ZMOD (m : ℤ)] := by
  rfl

/-- The fixed-degree two-residue polynomial class $\mathscr{P}_{m,a,b}(d)$ consisting of all
$P \in \mathscr{P}$ of degree $2 d$ whose odd-indexed coefficients satisfy
$c_{2 j + 1} \equiv a \pmod m$ ($0 \le j < d$) and whose interior even-indexed coefficients satisfy
$c_{2 j} \equiv b \pmod m$ ($1 \le j \le d - 1$). -/
def twoResidueClassDeg (m : ℕ) (a b : ℤ) (d : ℕ) : Set ℤ[X] :=
  {P ∈ classP | P.natDegree = 2 * d ∧
    (∀ j < d, P.coeff (2 * j + 1) ≡ a [ZMOD (m : ℤ)]) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff (2 * j) ≡ b [ZMOD (m : ℤ)])}

/-- Unfolding equation for `twoResidueClassDeg`. -/
theorem twoResidueClassDeg_def (m : ℕ) (a b : ℤ) (d : ℕ) :
    twoResidueClassDeg m a b d =
      {P ∈ classP | P.natDegree = 2 * d ∧
        (∀ j < d, P.coeff (2 * j + 1) ≡ a [ZMOD (m : ℤ)]) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff (2 * j) ≡ b [ZMOD (m : ℤ)])} := by
  rfl

/-- Membership characterization for `twoResidueClassDeg`. -/
@[simp]
theorem mem_twoResidueClassDeg_iff {m : ℕ} {a b : ℤ} {d : ℕ} {P : ℤ[X]} :
    P ∈ twoResidueClassDeg m a b d ↔
      P ∈ classP ∧ P.natDegree = 2 * d ∧
        (∀ j < d, P.coeff (2 * j + 1) ≡ a [ZMOD (m : ℤ)]) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff (2 * j) ≡ b [ZMOD (m : ℤ)]) := by
  rfl

/-- The union $\mathscr{P}_{m,a,b} = \bigcup_{d \ge 1} \mathscr{P}_{m,a,b}(d)$ across all even
degrees $2 d \ge 2$. -/
def twoResidueClass (m : ℕ) (a b : ℤ) : Set ℤ[X] :=
  ⋃ d ∈ {d : ℕ | 1 ≤ d}, twoResidueClassDeg m a b d

/-- Unfolding equation for `twoResidueClass`. -/
theorem twoResidueClass_def (m : ℕ) (a b : ℤ) :
    twoResidueClass m a b = ⋃ d ∈ {d : ℕ | 1 ≤ d}, twoResidueClassDeg m a b d := by
  rfl

/-- Membership characterization for `twoResidueClass`. -/
@[simp]
theorem mem_twoResidueClass_iff {m : ℕ} {a b : ℤ} {P : ℤ[X]} :
    P ∈ twoResidueClass m a b ↔ ∃ d : ℕ, 1 ≤ d ∧ P ∈ twoResidueClassDeg m a b d := by
  simp only [twoResidueClass, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-! ### Part 3: Minimal modular representative and explicit constants of Corollary 1.1 -/

/-- Minimal-absolute-value representative $c \equiv r - 1 \pmod m$ in $(-m / 2, m / 2]$. -/
def minModRep (m : ℕ) (r : ℤ) : ℤ :=
  let u := (r - 1) % (m : ℤ)
  if 2 * u ≤ (m : ℤ) then u else u - (m : ℤ)

/-- Unfolding equation for `minModRep`. -/
theorem minModRep_def (m : ℕ) (r : ℤ) :
    minModRep m r =
      (let u := (r - 1) % (m : ℤ); if 2 * u ≤ (m : ℤ) then u else u - (m : ℤ)) := by
  rfl

/-- Minimal modular distance $\delta = |c| = \min_{t \in \mathbb{Z}} |r - 1 + t m|$. -/
def minModDist (m : ℕ) (r : ℤ) : ℕ :=
  (minModRep m r).natAbs

/-- Unfolding equation for `minModDist`. -/
theorem minModDist_def (m : ℕ) (r : ℤ) : minModDist m r = (minModRep m r).natAbs := by
  rfl

/-- `minModRep m r` is congruent to `r - 1` modulo `m`. -/
theorem minModRep_modEq (m : ℕ) (r : ℤ) : minModRep m r ≡ r - 1 [ZMOD (m : ℤ)] := by
  rw [minModRep_def]
  dsimp only
  split_ifs
  · exact Int.mod_modEq (r - 1) m
  · have hsub : (r - 1) % (m : ℤ) - (m : ℤ) ≡ (r - 1) % (m : ℤ) - 0 [ZMOD (m : ℤ)] :=
      (Int.ModEq.refl _).sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
    rw [sub_zero] at hsub
    exact hsub.trans (Int.mod_modEq (r - 1) m)

/-- For $m \ge 1$, the minimal modular distance satisfies $2 \delta \le m$. -/
theorem two_mul_minModDist_le {m : ℕ} (hm : 1 ≤ m) (r : ℤ) : 2 * minModDist m r ≤ m := by
  rw [minModDist_def, minModRep_def]
  set u := (r - 1) % (m : ℤ)
  have hu0 : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have hum : u < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  dsimp only
  split_ifs <;> omega

/-- `minModDist m r` is the least natural number of the form `(r - 1 + t * m).natAbs`. -/
theorem isLeast_minModDist {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    IsLeast {k : ℕ | ∃ t : ℤ, k = (r - 1 + t * (m : ℤ)).natAbs} (minModDist m r) := by
  refine ⟨?_, ?_⟩
  · have hmod := (minModRep_modEq m r).symm
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨t, ht⟩ := hmod
    refine ⟨t, ?_⟩
    rw [minModDist_def]
    congr 1
    linarith
  · rintro _ ⟨t, rfl⟩
    rw [minModDist_def, minModRep_def]
    set u := (r - 1) % (m : ℤ)
    have hu0 : 0 ≤ u := Int.emod_nonneg _ (by omega)
    have hum : u < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    set v := r - 1 + t * (m : ℤ)
    have hv_mod : v % (m : ℤ) = u := by
      simp [v, u, Int.add_mul_emod_self_right]
    set q := v / (m : ℤ)
    have hv_div : v = u + q * (m : ℤ) := by
      have h := Int.mul_ediv_add_emod v m
      rw [hv_mod, mul_comm] at h
      linarith
    dsimp only
    rcases lt_trichotomy q 0 with hq_neg | hq0 | hq_pos
    · rcases eq_or_lt_of_le (by omega : q ≤ -1) with hq_neg1 | hq_lt
      · have hv_eq : v = u - (m : ℤ) := by nlinarith
        rw [hv_eq]
        split_ifs <;> omega
      · have hv_le : v ≤ -(m : ℤ) := by nlinarith
        split_ifs <;> omega
    · have hv_eq : v = u := by nlinarith
      rw [hv_eq]
      split_ifs <;> omega
    · have hv_ge : (m : ℤ) ≤ v := by nlinarith
      split_ifs <;> omega

/-- `|minModRep m r|` is the least integer of the form `|r - 1 + t * m|` ($t \in \mathbb{Z}$). -/
theorem isLeast_abs_minModRep {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    IsLeast {x : ℤ | ∃ t : ℤ, x = |r - 1 + t * (m : ℤ)|} |minModRep m r| := by
  obtain ⟨⟨t₀, ht₀⟩, hmin⟩ := isLeast_minModDist hm r
  refine ⟨⟨t₀, ?_⟩, ?_⟩
  · rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← minModDist_def, ht₀]
  · rintro _ ⟨t, rfl⟩
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← minModDist_def]
    exact Int.ofNat_le.mpr (hmin ⟨t, rfl⟩)

/-- At $r = 0$ with $m \ge 2$, the minimal modular distance $\delta$ equals $1$. -/
@[simp]
theorem minModDist_zero {m : ℕ} (hm : 2 ≤ m) : minModDist m 0 = 1 := by
  rw [minModDist_def, minModRep_def]
  have hmod : ((-1 : ℤ) % (m : ℤ)) = (m : ℤ) - 1 := by
    have h1 : (-1 : ℤ) = (m : ℤ) - 1 + (-1) * (m : ℤ) := by ring
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  dsimp only
  rw [zero_sub, hmod]
  split_ifs <;> omega

/-- At $r = 1$, the minimal modular distance $\delta$ equals $0$. -/
@[simp]
theorem minModDist_one (m : ℕ) : minModDist m 1 = 0 := by
  simp [minModDist_def, minModRep_def]

/-- At $r = 2$ with $m \ge 3$, the minimal modular distance $\delta$ equals $1$. -/
@[simp]
theorem minModDist_two {m : ℕ} (hm : 3 ≤ m) : minModDist m 2 = 1 := by
  rw [minModDist_def, minModRep_def]
  have hmod : ((2 - 1 : ℤ) % (m : ℤ)) = 1 := Int.emod_eq_of_lt zero_le_one (by omega)
  dsimp only
  rw [hmod]
  split_ifs <;> omega

/-- Exhaustive 5-way classification of residue pairs `(m, r)` with `2 ≤ m` and `r < m` matching the
five branches of `c_{r, m}`. -/
theorem singleResidue_five_cases {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    r = 0 ∨ r = 1 ∨ (r = 2 ∧ 3 ≤ m) ∨
      (4 ≤ m ∧ Even m ∧ minModDist m (r : ℤ) = m / 2) ∨
      (3 ≤ r ∧ 2 ≤ minModDist m (r : ℤ) ∧ 2 * minModDist m (r : ℤ) < m) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Or.inl rfl
  rcases eq_or_ne r 1 with rfl | hr1
  · exact Or.inr (Or.inl rfl)
  rcases eq_or_ne r 2 with rfl | hr2
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  have hr3 : 3 ≤ r := by omega
  have hm4 : 4 ≤ m := by omega
  have hmod : (((r : ℤ) - 1) % (m : ℤ)) = (r : ℤ) - 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hrep : minModRep m (r : ℤ) =
      if 2 * ((r : ℤ) - 1) ≤ (m : ℤ) then (r : ℤ) - 1 else (r : ℤ) - 1 - (m : ℤ) := by
    rw [minModRep_def]
    dsimp only
    rw [hmod]
  rcases lt_trichotomy (2 * (r - 1)) m with hlt | heq | hgt
  · right; right; right; right
    have hδ : minModDist m (r : ℤ) = r - 1 := by
      rw [minModDist_def, hrep]
      split_ifs <;> omega
    exact ⟨hr3, by omega, by omega⟩
  · right; right; right; left
    have hδ : minModDist m (r : ℤ) = r - 1 := by
      rw [minModDist_def, hrep]
      split_ifs <;> omega
    exact ⟨hm4, ⟨r - 1, by omega⟩, by omega⟩
  · right; right; right; right
    have hδ : minModDist m (r : ℤ) = m + 1 - r := by
      rw [minModDist_def, hrep]
      split_ifs <;> omega
    exact ⟨hr3, by omega, by omega⟩

/-- The logarithmic gap parameter $\Delta(m, \delta) = \log(m / (2 \delta))$. -/
noncomputable def etaDelta (m δ : ℕ) : ℝ :=
  Real.log ((m : ℝ) / (2 * (δ : ℝ)))

/-- Unfolding equation for `etaDelta`. -/
theorem etaDelta_def (m δ : ℕ) : etaDelta m δ = Real.log ((m : ℝ) / (2 * (δ : ℝ))) := by
  rfl

/-- Whenever $\delta \ge 1$ and $2 \delta < m$, we have $\Delta(m, \delta) > 0$. -/
theorem etaDelta_pos {m δ : ℕ} (hδ : 1 ≤ δ) (hm : 2 * δ < m) : 0 < etaDelta m δ := by
  rw [etaDelta_def]
  refine Real.log_pos ?_
  rw [one_lt_div (by positivity)]
  exact_mod_cast hm

/-- The equidistribution discrepancy constant $K_\delta = 36 \pi / (\delta - 1)$. -/
noncomputable def etaK (δ : ℕ) : ℝ :=
  36 * Real.pi / ((δ : ℝ) - 1)

/-- Unfolding equation for `etaK`. -/
theorem etaK_def (δ : ℕ) : etaK δ = 36 * Real.pi / ((δ : ℝ) - 1) := by
  rfl

/-- Whenever $\delta \ge 2$, we have $K_\delta > 0$. -/
theorem etaK_pos {δ : ℕ} (hδ : 2 ≤ δ) : 0 < etaK δ := by
  rw [etaK_def]
  have hsub : (0 : ℝ) < (δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    linarith
  positivity

/-- Defining threshold predicate for $D_0(m, \delta)$: $D_0 \ge 4$ is even and satisfies
$8 K_\delta \sqrt{\log(D_0 + 1) / D_0} \le \Delta / 4$. -/
def MeetsEtaThreshold (m δ D₀ : ℕ) : Prop :=
  4 ≤ D₀ ∧ Even D₀ ∧
    8 * etaK δ * Real.sqrt (Real.log ((D₀ : ℝ) + 1) / (D₀ : ℝ)) ≤ etaDelta m δ / 4

/-- Unfolding equation for `MeetsEtaThreshold`. -/
theorem meetsEtaThreshold_def (m δ D₀ : ℕ) :
    MeetsEtaThreshold m δ D₀ =
      (4 ≤ D₀ ∧ Even D₀ ∧
        8 * etaK δ * Real.sqrt (Real.log ((D₀ : ℝ) + 1) / (D₀ : ℝ)) ≤ etaDelta m δ / 4) := by
  rfl

/-- Simp characterization for `MeetsEtaThreshold`. -/
@[simp]
theorem meetsEtaThreshold_iff {m δ D₀ : ℕ} :
    MeetsEtaThreshold m δ D₀ ↔
      4 ≤ D₀ ∧ Even D₀ ∧
        8 * etaK δ * Real.sqrt (Real.log ((D₀ : ℝ) + 1) / (D₀ : ℝ)) ≤ etaDelta m δ / 4 := by
  rfl

/-- Existence of an even integer $D_0 \ge 4$ satisfying `MeetsEtaThreshold m δ D₀` whenever
$\delta \ge 2$ and $2 \delta < m$. -/
theorem exists_meetsEtaThreshold {m δ : ℕ} (hδ : 2 ≤ δ) (hm : 2 * δ < m) :
    ∃ D₀ : ℕ, MeetsEtaThreshold m δ D₀ := by
  have hΔ : 0 < etaDelta m δ := etaDelta_pos (by omega) hm
  have hK : 0 < etaK δ := etaK_pos hδ
  set c : ℝ := etaDelta m δ / 4 / (8 * etaK δ)
  have hc : 0 < c := by positivity
  have htend_base := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have htend_nat : Filter.Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 5 : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ?_
    refine ⟨⌈B⌉₊, fun k hk ↦ ?_⟩
    have hB : B ≤ (k : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hk)
    linarith
  have htend := htend_base.comp htend_nat
  have hev := (htend.eventually (gt_mem_nhds (sq_pos_of_pos hc))).exists
  obtain ⟨k, hk⟩ := hev
  refine ⟨2 * k + 4, by omega, ⟨k + 2, by omega⟩, ?_⟩
  dsimp only [Function.comp_apply] at hk
  have hcast1 : ((2 * k + 4 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 5 := by push_cast; ring
  have hcast2 : 1 * (2 * (k : ℝ) + 5) + -1 = ((2 * k + 4 : ℕ) : ℝ) := by push_cast; ring
  rw [pow_one, hcast2, ← hcast1] at hk
  have hsqrt : Real.sqrt (Real.log (((2 * k + 4 : ℕ) : ℝ) + 1) / ((2 * k + 4 : ℕ) : ℝ)) ≤ c :=
    (Real.sqrt_le_iff).mpr ⟨hc.le, hk.le⟩
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 8 * etaK δ)
  have hcancel : 8 * etaK δ * c = etaDelta m δ / 4 := by
    dsimp [c]
    field_simp [hK.ne']
  rwa [hcancel] at hmul

/-- The least even integer $D_0 = D_0(m, \delta) \ge 4$ satisfying
$8 K_\delta \sqrt{\log(D_0 + 1) / D_0} \le \Delta / 4$ when $\delta \ge 2$ and $2 \delta < m$
(totalized to $4$ outside that domain). -/
noncomputable def etaD0 (m δ : ℕ) : ℕ := by
  classical
  exact if h : 2 ≤ δ ∧ 2 * δ < m then Nat.find (exists_meetsEtaThreshold h.1 h.2) else 4

/-- `etaD0 m δ` is always at least $4$. -/
theorem four_le_etaD0 (m δ : ℕ) : 4 ≤ etaD0 m δ := by
  classical
  rw [etaD0]
  split_ifs with h
  · exact (Nat.find_spec (exists_meetsEtaThreshold h.1 h.2)).1
  · exact le_rfl

/-- `etaD0 m δ` is always even. -/
theorem even_etaD0 (m δ : ℕ) : Even (etaD0 m δ) := by
  classical
  rw [etaD0]
  split_ifs with h
  · exact (Nat.find_spec (exists_meetsEtaThreshold h.1 h.2)).2.1
  · decide

/-- When $\delta \ge 2$ and $2 \delta < m$, `etaD0 m δ` satisfies `MeetsEtaThreshold`. -/
theorem meetsEtaThreshold_etaD0 {m δ : ℕ} (hδ : 2 ≤ δ) (hm : 2 * δ < m) :
    MeetsEtaThreshold m δ (etaD0 m δ) := by
  classical
  rw [etaD0]
  split_ifs with h
  · exact Nat.find_spec (exists_meetsEtaThreshold h.1 h.2)
  · exact False.elim (h ⟨hδ, hm⟩)

/-- Threshold inequality $8 K_\delta \sqrt{\log(D_0 + 1) / D_0} \le \Delta / 4$ at
$D_0 = \mathrm{etaD0}(m, \delta)$. -/
theorem etaD0_bound {m δ : ℕ} (hδ : 2 ≤ δ) (hm : 2 * δ < m) :
    8 * etaK δ * Real.sqrt (Real.log ((etaD0 m δ : ℝ) + 1) / (etaD0 m δ : ℝ)) ≤
      etaDelta m δ / 4 :=
  (meetsEtaThreshold_etaD0 hδ hm).2.2

/-- Minimality of `etaD0 m δ` among all even integers $D_0 \ge 4$ satisfying the threshold bound. -/
theorem isLeast_etaD0 {m δ : ℕ} (hδ : 2 ≤ δ) (hm : 2 * δ < m) :
    IsLeast {D₀ : ℕ | MeetsEtaThreshold m δ D₀} (etaD0 m δ) := by
  classical
  refine ⟨meetsEtaThreshold_etaD0 hδ hm, fun D₀ hD₀ ↦ ?_⟩
  rw [etaD0]
  split_ifs with h
  · exact Nat.find_min' (exists_meetsEtaThreshold h.1 h.2) hD₀
  · exact False.elim (h ⟨hδ, hm⟩)

/-- The real function $x \mapsto \log(x + 1) / x$ is strictly decreasing on $(0, \infty)$
(and in particular for all $x \ge 2$). -/
theorem strictAntiOn_log_add_one_div :
    StrictAntiOn (fun x : ℝ ↦ Real.log (x + 1) / x) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ ne_of_gt hx
    exact ContinuousOn.log (continuousOn_id.add continuousOn_const) fun x hx ↦ by
      have : (0 : ℝ) < x := hx
      linarith
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hx1_pos : 0 < x + 1 := by linarith
    have hderiv_log : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (x + 1)) x := by
      simpa using ((hasDerivAt_id x).add_const (1 : ℝ)).log hx1_pos.ne'
    have hderiv_quot : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1) / t)
        ((1 / (x + 1) * x - Real.log (x + 1) * 1) / x ^ 2) x :=
      hderiv_log.div (hasDerivAt_id x) hx_pos.ne'
    rw [hderiv_quot.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hx_pos)
    have hlog_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
    have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr hlog_pos.ne')
    rw [Real.exp_neg, Real.exp_log hx1_pos] at hexp
    have hinv_eq : 1 - (x + 1)⁻¹ = 1 / (x + 1) * x := by
      field_simp [hx1_pos.ne']
      ring
    linarith

/-- Monotonicity of the threshold bound: because $\log(x + 1) / x$ is strictly decreasing for
$x \ge 2$, the threshold inequality holds for every integer $d \ge D_0(m, \delta)$. -/
theorem etaD0_bound_of_le {m δ d : ℕ} (hδ : 2 ≤ δ) (hm : 2 * δ < m) (hd : etaD0 m δ ≤ d) :
    8 * etaK δ * Real.sqrt (Real.log ((d : ℝ) + 1) / (d : ℝ)) ≤ etaDelta m δ / 4 := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact etaD0_bound hδ hm
  · have hD0_ge4 : 4 ≤ etaD0 m δ := four_le_etaD0 m δ
    have hD0_pos : (0 : ℝ) < (etaD0 m δ : ℝ) := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 4 ≤ d := hD0_ge4.trans hd
      positivity
    have hlt_real : (etaD0 m δ : ℝ) < (d : ℝ) := by exact_mod_cast hlt
    have hanti := strictAntiOn_log_add_one_div hD0_pos hd_pos hlt_real
    have hsqrt_le : Real.sqrt (Real.log ((d : ℝ) + 1) / (d : ℝ)) ≤
        Real.sqrt (Real.log ((etaD0 m δ : ℝ) + 1) / (etaD0 m δ : ℝ)) :=
      Real.sqrt_le_sqrt hanti.le
    exact (mul_le_mul_of_nonneg_left hsqrt_le (etaK_pos hδ |> fun h ↦ by positivity)).trans
      (etaD0_bound hδ hm)

/-- The finite index set $\{d \in \mathbb{N} \mid 4 \le d < D_0 \text{ and } d \text{ even}\}$ in
the definition of $V(D_0)$. -/
def etaVSet (D₀ : ℕ) : Finset ℕ :=
  (Finset.Ico 4 D₀).filter Even

/-- Unfolding equation for `etaVSet`. -/
theorem etaVSet_def (D₀ : ℕ) : etaVSet D₀ = (Finset.Ico 4 D₀).filter Even := by
  rfl

/-- Membership in `etaVSet D₀`. -/
@[simp]
theorem mem_etaVSet_iff {D₀ d : ℕ} : d ∈ etaVSet D₀ ↔ 4 ≤ d ∧ d < D₀ ∧ Even d := by
  simp [etaVSet, and_assoc]

/-- Voutier's degree-bound term $\frac{1}{4} (\log \log d / \log d)^3$ appearing in $V(D_0)$. -/
noncomputable def etaVTerm (d : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3

/-- Unfolding equation for `etaVTerm`. -/
theorem etaVTerm_def (d : ℕ) :
    etaVTerm d = (1 / 4 : ℝ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 := by
  rfl

private lemma etaVTerm_pos_of_three_le {d : ℕ} (hd : 3 ≤ d) : 0 < etaVTerm d := by
  rw [etaVTerm_def]
  have hexp_lt_three : Real.exp 1 < 3 := by
    have h1 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]) 6
    rw [← Real.exp_nat_mul] at h1
    have hmul : (6 : ℕ) * -(1 / 6 : ℝ) = -1 := by norm_num
    rw [hmul, Real.exp_neg] at h1
    have h2 : (3 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := by
      simpa only [one_div] using lt_of_lt_of_le (by norm_num : (1 / 3 : ℝ) < (5 / 6) ^ 6) h1
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).mp h2
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_gt1 : 1 < Real.log (d : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp_lt_three hd_real)
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlog_gt1
  have hloglog_pos : 0 < Real.log (Real.log (d : ℝ)) := Real.log_pos hlog_gt1
  positivity

/-- The extended real quantity $V(D_0) \in \mathbb{R} \cup \{+\infty\}$ given by the minimum of
`etaVTerm d` over even $4 \le d < D_0$, with the minimum of the empty set equal to
$\top = +\infty$. -/
noncomputable def etaVTop (D₀ : ℕ) : WithTop ℝ :=
  (etaVSet D₀).inf fun d ↦ ((etaVTerm d : ℝ) : WithTop ℝ)

/-- Unfolding equation for `etaVTop`. -/
theorem etaVTop_def (D₀ : ℕ) :
    etaVTop D₀ = (etaVSet D₀).inf fun d ↦ ((etaVTerm d : ℝ) : WithTop ℝ) := by
  rfl

/-- When $D_0 \le 4$, `etaVSet D₀` is empty and `etaVTop D₀ = ⊤` ($+\infty$). -/
@[simp]
theorem etaVTop_of_le_four {D₀ : ℕ} (hD₀ : D₀ ≤ 4) : etaVTop D₀ = ⊤ := by
  have hempty : etaVSet D₀ = ∅ := by
    ext d
    simp only [mem_etaVSet_iff, Finset.notMem_empty, iff_false]
    omega
  simp [etaVTop, hempty]

/-- The explicit logarithmic Mahler-measure bound $\eta(m, \delta)$:
$$\eta(m, \delta) = \min\left\{\log\frac{3}{2},\ \log\frac{3 + \sqrt{5}}{2},\ V(D_0),\
  \frac{\Delta}{40},\ \frac{9 \Delta^2}{128 K_\delta^2}\right\}.$$ -/
noncomputable def eta (m δ : ℕ) : ℝ :=
  let base := min (Real.log (3 / 2))
    (min (Real.log ((3 + Real.sqrt 5) / 2))
      (min (etaDelta m δ / 40) (9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2))))
  if h : (etaVSet (etaD0 m δ)).Nonempty then
    min base ((etaVSet (etaD0 m δ)).inf' h etaVTerm)
  else
    base

/-- Unfolding equation for `eta`. -/
theorem eta_def (m δ : ℕ) :
    eta m δ =
      (let base := min (Real.log (3 / 2))
        (min (Real.log ((3 + Real.sqrt 5) / 2))
          (min (etaDelta m δ / 40) (9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2))))
      if h : (etaVSet (etaD0 m δ)).Nonempty then
        min base ((etaVSet (etaD0 m δ)).inf' h etaVTerm)
      else
        base) := by
  rfl

/-- Greatest-lower-bound characterization of `eta m δ` across all five branches. -/
theorem le_eta_iff {m δ : ℕ} {c : ℝ} :
    c ≤ eta m δ ↔
      c ≤ Real.log (3 / 2) ∧
        c ≤ Real.log ((3 + Real.sqrt 5) / 2) ∧
        (∀ d ∈ etaVSet (etaD0 m δ), c ≤ etaVTerm d) ∧
        c ≤ etaDelta m δ / 40 ∧
        c ≤ 9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2) := by
  rw [eta_def]
  dsimp only
  split_ifs with h
  · simp only [le_min_iff, Finset.le_inf'_iff]
    tauto
  · have hempty : ∀ d ∈ etaVSet (etaD0 m δ), c ≤ etaVTerm d := by
      intro d hd
      exact False.elim (h ⟨d, hd⟩)
    simp only [le_min_iff]
    tauto

/-- Coerced to `WithTop ℝ`, `eta m δ` equals the literal 5-way minimum with `etaVTop (etaD0 m δ)`
(where the empty-set minimum is $\top = +\infty$). -/
theorem coe_eta_eq_min_withTop (m δ : ℕ) :
    ((eta m δ : ℝ) : WithTop ℝ) =
      min ((Real.log (3 / 2) : ℝ) : WithTop ℝ)
        (min ((Real.log ((3 + Real.sqrt 5) / 2) : ℝ) : WithTop ℝ)
          (min (etaVTop (etaD0 m δ))
            (min ((etaDelta m δ / 40 : ℝ) : WithTop ℝ)
              ((9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2) : ℝ) : WithTop ℝ)))) := by
  refine le_antisymm ?_ ?_
  · simp only [le_min_iff, WithTop.coe_le_coe, etaVTop_def, Finset.le_inf_iff]
    obtain ⟨h1, h2, h3, h4, h5⟩ := le_eta_iff.mp (le_rfl : eta m δ ≤ eta m δ)
    exact ⟨h1, h2, h3, h4, h5⟩
  · rw [eta_def]
    dsimp only
    split_ifs with h
    · obtain ⟨d₀, hd₀, hmin⟩ := Finset.exists_mem_eq_inf' h etaVTerm
      have hV : etaVTop (etaD0 m δ) ≤ ((etaVTerm d₀ : ℝ) : WithTop ℝ) :=
        Finset.inf_le hd₀
      rw [hmin]
      simp only [WithTop.coe_min, le_min_iff]
      refine ⟨⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))),
        (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))⟩,
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans hV))⟩
    · simp only [WithTop.coe_min, le_min_iff]
      exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))),
        (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- Upper bound `eta m δ ≤ log(3 / 2)`. -/
theorem eta_le_log_three_div_two (m δ : ℕ) : eta m δ ≤ Real.log (3 / 2) :=
  (le_eta_iff.mp le_rfl).1

/-- Upper bound `eta m δ ≤ log((3 + √5) / 2)`. -/
theorem eta_le_log_three_add_sqrt_five_div_two (m δ : ℕ) :
    eta m δ ≤ Real.log ((3 + Real.sqrt 5) / 2) :=
  (le_eta_iff.mp le_rfl).2.1

/-- Upper bound `eta m δ ≤ etaVTerm d` for every `d ∈ etaVSet (etaD0 m δ)`. -/
theorem eta_le_etaVTerm {m δ d : ℕ} (hd : d ∈ etaVSet (etaD0 m δ)) : eta m δ ≤ etaVTerm d :=
  (le_eta_iff.mp le_rfl).2.2.1 d hd

/-- Upper bound `eta m δ ≤ etaDelta m δ / 40`. -/
theorem eta_le_etaDelta_div_forty (m δ : ℕ) : eta m δ ≤ etaDelta m δ / 40 :=
  (le_eta_iff.mp le_rfl).2.2.2.1

/-- Upper bound `eta m δ ≤ 9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2)`. -/
theorem eta_le_nine_mul_etaDelta_sq (m δ : ℕ) :
    eta m δ ≤ 9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2) :=
  (le_eta_iff.mp le_rfl).2.2.2.2

/-- Strict positivity $\eta(m, \delta) > 0$ whenever $\delta \ge 2$ and $2 \delta < m$. -/
theorem eta_pos {m δ : ℕ} (hδ : 2 ≤ δ) (hm : 2 * δ < m) : 0 < eta m δ := by
  have hΔ : 0 < etaDelta m δ := etaDelta_pos (by omega) hm
  have hK : 0 < etaK δ := etaK_pos hδ
  have h1 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log ((3 + Real.sqrt 5) / 2) := by
    refine Real.log_pos ?_
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have h4 : 0 < etaDelta m δ / 40 := by positivity
  have h5 : 0 < 9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2) := by positivity
  rw [eta_def]
  dsimp only
  have hbase : 0 < min (Real.log (3 / 2))
      (min (Real.log ((3 + Real.sqrt 5) / 2))
        (min (etaDelta m δ / 40) (9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2)))) :=
    lt_min h1 (lt_min h2 (lt_min h4 h5))
  split_ifs with h
  · refine lt_min hbase ?_
    rw [Finset.lt_inf'_iff]
    intro d hd
    have hd4 : 4 ≤ d := (mem_etaVSet_iff.mp hd).1
    exact etaVTerm_pos_of_three_le (by omega)
  · exact hbase

/-- The explicit Mahler-measure lower bound $c_{r, m}$ across all residue classes $0 \le r < m$
($m \ge 2$). -/
noncomputable def singleResidueBound (m r : ℕ) : ℝ :=
  let δ := minModDist m (r : ℤ)
  if r = 0 then
    Real.sqrt ((m : ℝ) ^ 2 + 1) / 2
  else if r = 1 then
    (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ (2 / 3 : ℝ)
  else if r = 2 ∧ 3 ≤ m then
    (m : ℝ) ^ (1 / 123341 : ℝ)
  else if 4 ≤ m ∧ Even m ∧ δ = m / 2 then
    (Real.sqrt (((m : ℝ) / 2) ^ 2 + 1) / 2) ^ (2 / 3 : ℝ)
  else
    Real.exp (eta m δ)

/-- Unfolding equation for `singleResidueBound`. -/
theorem singleResidueBound_def (m r : ℕ) :
    singleResidueBound m r =
      (let δ := minModDist m (r : ℤ)
      if r = 0 then
        Real.sqrt ((m : ℝ) ^ 2 + 1) / 2
      else if r = 1 then
        (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ (2 / 3 : ℝ)
      else if r = 2 ∧ 3 ≤ m then
        (m : ℝ) ^ (1 / 123341 : ℝ)
      else if 4 ≤ m ∧ Even m ∧ δ = m / 2 then
        (Real.sqrt (((m : ℝ) / 2) ^ 2 + 1) / 2) ^ (2 / 3 : ℝ)
      else
        Real.exp (eta m δ)) := by
  rfl

/-- At $r = 0$, $c_{0, m} = \sqrt{m^2 + 1} / 2$. -/
@[simp]
theorem singleResidueBound_zero (m : ℕ) :
    singleResidueBound m 0 = Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 := by
  simp [singleResidueBound]

/-- At $r = 1$, $c_{1, m} = (\sqrt{m^2 + 1} / 2)^{2 / 3}$. -/
@[simp]
theorem singleResidueBound_one (m : ℕ) :
    singleResidueBound m 1 = (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ (2 / 3 : ℝ) := by
  simp [singleResidueBound]

/-- At $r = 2$ with $m \ge 3$, $c_{2, m} = m^{1 / 123341}$. -/
theorem singleResidueBound_two {m : ℕ} (hm : 3 ≤ m) :
    singleResidueBound m 2 = (m : ℝ) ^ (1 / 123341 : ℝ) := by
  simp [singleResidueBound, hm]

/-- Half-modulus even branch of $c_{r, m}$ when $m \ge 4$ is even and $\delta = m / 2$. -/
theorem singleResidueBound_of_even_half {m r : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hδ : minModDist m (r : ℤ) = m / 2) :
    singleResidueBound m r = (Real.sqrt (((m : ℝ) / 2) ^ 2 + 1) / 2) ^ (2 / 3 : ℝ) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h0 := minModDist_zero (m := m) (by omega)
    push_cast at hδ
    omega
  have hr1 : r ≠ 1 := by
    rintro rfl
    have h1 := minModDist_one m
    push_cast at hδ
    omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 := minModDist_two (m := m) (by omega)
    push_cast at hδ
    omega
  simp [singleResidueBound, hr0, hr1, hr2, hm, heven, hδ]

/-- Generic branch $c_{r, m} = \exp(\eta(m, \delta))$ when $\delta \ge 2$ and $2 \delta < m$. -/
theorem singleResidueBound_of_generic {m r : ℕ} (hδ : 2 ≤ minModDist m (r : ℤ))
    (hm : 2 * minModDist m (r : ℤ) < m) :
    singleResidueBound m r = Real.exp (eta m (minModDist m (r : ℤ))) := by
  have hm5 : 5 ≤ m := by omega
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h0 := minModDist_zero (m := m) (by omega)
    push_cast at hδ
    omega
  have hr1 : r ≠ 1 := by
    rintro rfl
    have h1 := minModDist_one m
    push_cast at hδ
    omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 := minModDist_two (m := m) (by omega)
    push_cast at hδ
    omega
  have hnot_half : ¬ (4 ≤ m ∧ Even m ∧ minModDist m (r : ℤ) = m / 2) := by
    rintro ⟨-, ⟨k, rfl⟩, hhalf⟩
    omega
  simp [singleResidueBound, hr0, hr1, hr2, hnot_half]

/-- For every modulus $m \ge 2$ and every residue $0 \le r < m$, the explicit constant $c_{r,m}$
satisfies $1 < c_{r,m}$. -/
theorem one_lt_singleResidueBound {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    1 < singleResidueBound m r := by
  have hsqrt_gt1 {x : ℝ} (hx : 2 ≤ x) : 1 < Real.sqrt (x ^ 2 + 1) / 2 := by
    have h4 : (2 : ℝ) ^ 2 < x ^ 2 + 1 := by nlinarith
    have hlt : (2 : ℝ) < Real.sqrt (x ^ 2 + 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) h4
    linarith
  rcases singleResidue_five_cases hm hr with
    rfl | rfl | ⟨rfl, hm3⟩ | ⟨hm4, heven, hδ⟩ | ⟨_, hδ2, h2δ⟩
  · rw [singleResidueBound_zero]
    exact hsqrt_gt1 (by exact_mod_cast hm)
  · rw [singleResidueBound_one]
    exact Real.one_lt_rpow (hsqrt_gt1 (by exact_mod_cast hm)) (by norm_num)
  · rw [singleResidueBound_two hm3]
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < m)) (by norm_num)
  · rw [singleResidueBound_of_even_half hm4 heven hδ]
    have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    exact Real.one_lt_rpow (hsqrt_gt1 (by linarith)) (by norm_num)
  · rw [singleResidueBound_of_generic hδ2 h2δ, Real.one_lt_exp_iff]
    exact eta_pos hδ2 h2δ

/-! ### Part 4: Comparison and example polynomial families and the quartic root `\rho` -/

/-- The single-residue example family $P_{d, A}(X) = X^d + A \sum_{j=1}^{d-1} X^j + 1$. -/
noncomputable def singleClassFamilyPoly (d : ℕ) (A : ℤ) : ℤ[X] :=
  X ^ d + C A * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ j) + 1

/-- Unfolding equation for `singleClassFamilyPoly`. -/
theorem singleClassFamilyPoly_def (d : ℕ) (A : ℤ) :
    singleClassFamilyPoly d A = X ^ d + C A * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ j) + 1 := by
  rfl

/-- The single-residue comparison polynomial $R_{d, c}(X) = P_{d, 1 + c}(X)$. -/
noncomputable def comparisonPoly (d : ℕ) (c : ℤ) : ℤ[X] :=
  singleClassFamilyPoly d (1 + c)

/-- Unfolding equation for `comparisonPoly`. -/
theorem comparisonPoly_def (d : ℕ) (c : ℤ) :
    comparisonPoly d c = singleClassFamilyPoly d (1 + c) := by
  rfl

/-- The sparse multiple $A_{d, c}(X) = X^{d + 1} + c X^d - c X - 1 \in \mathbb{Z}[X]$. -/
noncomputable def auxSparsePoly (d : ℕ) (c : ℤ) : ℤ[X] :=
  X ^ (d + 1) + C c * X ^ d - C c * X - 1

/-- Unfolding equation for `auxSparsePoly`. -/
theorem auxSparsePoly_def (d : ℕ) (c : ℤ) :
    auxSparsePoly d c = X ^ (d + 1) + C c * X ^ d - C c * X - 1 := by
  rfl

private lemma mul_X_sub_one_sum_Icc_pow (k : ℕ) :
    (X - 1 : ℤ[X]) * (∑ j ∈ Finset.Icc 1 k, X ^ j) = X ^ (k + 1) - X := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : (k + 1) ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot_mem, mul_add, ih]
    ring

/-- Geometric telescoping identity $(X - 1) P_{d, A}(X) = X^{d + 1} + (A - 1) X^d - (A - 1) X - 1$
for every $d \ge 1$. -/
theorem mul_X_sub_one_singleClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A : ℤ) :
    (X - 1) * singleClassFamilyPoly d A =
      X ^ (d + 1) + C (A - 1) * X ^ d - C (A - 1) * X - 1 := by
  have hgeom : (X - 1 : ℤ[X]) * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ j) = X ^ d - X := by
    have h := mul_X_sub_one_sum_Icc_pow (d - 1)
    rwa [Nat.sub_add_cancel hd] at h
  rw [singleClassFamilyPoly_def]
  calc
    (X - 1 : ℤ[X]) * (X ^ d + C A * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ j) + 1) =
        (X - 1) * X ^ d + C A * ((X - 1) * ∑ j ∈ Finset.Icc 1 (d - 1), X ^ j) + (X - 1) := by ring
    _ = (X - 1) * X ^ d + C A * (X ^ d - X) + (X - 1) := by rw [hgeom]
    _ = X ^ (d + 1) + C (A - 1) * X ^ d - C (A - 1) * X - 1 := by
        rw [map_sub, C_1]
        ring

/-- Sparse factorization $(X - 1) R_{d, c}(X) = A_{d, c}(X)$ for all $d \ge 1$. -/
theorem mul_X_sub_one_comparisonPoly {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    (X - 1) * comparisonPoly d c = auxSparsePoly d c := by
  rw [comparisonPoly_def, mul_X_sub_one_singleClassFamilyPoly hd, auxSparsePoly_def]
  have hsub : 1 + c - 1 = c := by ring
  rw [hsub]

/-- The two-residue example family
$$P_{d, A, B}(X) = X^{2 d} + A \sum_{j=0}^{d-1} X^{2 j + 1} + B \sum_{j=1}^{d-1} X^{2 j} + 1.$$ -/
noncomputable def twoClassFamilyPoly (d : ℕ) (A B : ℤ) : ℤ[X] :=
  X ^ (2 * d) + C A * (∑ j ∈ Finset.range d, X ^ (2 * j + 1)) +
    C B * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j)) + 1

/-- Unfolding equation for `twoClassFamilyPoly`. -/
theorem twoClassFamilyPoly_def (d : ℕ) (A B : ℤ) :
    twoClassFamilyPoly d A B =
      X ^ (2 * d) + C A * (∑ j ∈ Finset.range d, X ^ (2 * j + 1)) +
        C B * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j)) + 1 := by
  rfl

private lemma mul_X_sq_sub_one_sum_Icc_even (k : ℕ) :
    (X ^ 2 - 1 : ℤ[X]) * (∑ j ∈ Finset.Icc 1 k, X ^ (2 * j)) = X ^ (2 * (k + 1)) - X ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : (k + 1) ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot_mem, mul_add, ih]
    ring

/-- Sparse telescoping identity
$$(X^2 - 1) P_{d, A, B}(X) = X^{2 d} (X^2 + A X + B - 1) - ((B - 1) X^2 + A X + 1)$$
for every integer $d \ge 1$. -/
theorem mul_X_sq_sub_one_twoClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    (X ^ 2 - 1) * twoClassFamilyPoly d A B =
      X ^ (2 * d) * (X ^ 2 + C A * X + C (B - 1)) - (C (B - 1) * X ^ 2 + C A * X + 1) := by
  have hodd : (X ^ 2 - 1 : ℤ[X]) * (∑ j ∈ Finset.range d, X ^ (2 * j + 1)) =
      X ^ (2 * d + 1) - X := by
    induction d with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
        ring
      · rw [Finset.sum_range_succ, mul_add, ih (by omega)]
        ring
  have heven : (X ^ 2 - 1 : ℤ[X]) * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j)) =
      X ^ (2 * d) - X ^ 2 := by
    have h := mul_X_sq_sub_one_sum_Icc_even (d - 1)
    rwa [Nat.sub_add_cancel hd] at h
  rw [twoClassFamilyPoly_def]
  calc
    (X ^ 2 - 1 : ℤ[X]) *
        (X ^ (2 * d) + C A * (∑ j ∈ Finset.range d, X ^ (2 * j + 1)) +
          C B * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j)) + 1) =
        (X ^ 2 - 1) * X ^ (2 * d) +
          C A * ((X ^ 2 - 1) * ∑ j ∈ Finset.range d, X ^ (2 * j + 1)) +
          C B * ((X ^ 2 - 1) * ∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j)) + (X ^ 2 - 1) := by ring
    _ = (X ^ 2 - 1) * X ^ (2 * d) + C A * (X ^ (2 * d + 1) - X) +
          C B * (X ^ (2 * d) - X ^ 2) + (X ^ 2 - 1) := by rw [hodd, heven]
    _ = X ^ (2 * d) * (X ^ 2 + C A * X + C (B - 1)) -
          (C (B - 1) * X ^ 2 + C A * X + 1) := by
        rw [map_sub, C_1]
        ring

/-- Limiting Mahler-measure value $R_{A, B} = \frac{A + \sqrt{A^2 - 4(B - 1)}}{2}$ for the
two-residue family $P_{d, A, B}$. -/
noncomputable def twoClassLimitRoot (A B : ℤ) : ℝ :=
  ((A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 4 * ((B : ℝ) - 1))) / 2

/-- Unfolding equation for `twoClassLimitRoot`. -/
theorem twoClassLimitRoot_def (A B : ℤ) :
    twoClassLimitRoot A B = ((A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 4 * ((B : ℝ) - 1))) / 2 := by
  rfl

/-- At $B = 1$ with $A \ge 0$, the limiting Mahler-measure formula gives $R_{A, 1} = A$. -/
@[simp]
theorem twoClassLimitRoot_one_right {A : ℤ} (hA : 0 ≤ A) :
    twoClassLimitRoot A 1 = (A : ℝ) := by
  rw [twoClassLimitRoot_def]
  simp only [Int.cast_one, sub_self, mul_zero, sub_zero]
  rw [Real.sqrt_sq (by exact_mod_cast hA)]
  ring

/-- The reciprocal quartic $X^4 - X^3 - X^2 - X + 1 \in \mathbb{Z}[X]$ defining the constant
$\rho$. -/
noncomputable def quarticRhoPoly : ℤ[X] :=
  X ^ 4 - X ^ 3 - X ^ 2 - X + 1

/-- Unfolding equation for `quarticRhoPoly`. -/
theorem quarticRhoPoly_def : quarticRhoPoly = X ^ 4 - X ^ 3 - X ^ 2 - X + 1 := by
  rfl

/-- The largest real root $\rho$ of $X^4 - X^3 - X^2 - X + 1$. -/
noncomputable def quarticRho : ℝ :=
  sSup {x : ℝ | aeval x quarticRhoPoly = 0}

/-- Unfolding equation for `quarticRho`. -/
theorem quarticRho_def : quarticRho = sSup {x : ℝ | aeval x quarticRhoPoly = 0} := by
  rfl

private lemma aeval_quarticRhoPoly (x : ℝ) :
    aeval x quarticRhoPoly = x ^ 4 - x ^ 3 - x ^ 2 - x + 1 := by
  simp [quarticRhoPoly]

private lemma exists_root_quarticRhoPoly_Ioo :
    ∃ x₀ : ℝ, 17 / 10 < x₀ ∧ x₀ < 2 ∧ aeval x₀ quarticRhoPoly = 0 := by
  have hcont : Continuous fun x : ℝ ↦ aeval x quarticRhoPoly := by
    simp only [aeval_quarticRhoPoly]
    fun_prop
  have h17 : aeval (17 / 10 : ℝ) quarticRhoPoly < 0 := by
    rw [aeval_quarticRhoPoly]
    norm_num
  have h2 : 0 < aeval (2 : ℝ) quarticRhoPoly := by
    rw [aeval_quarticRhoPoly]
    norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (aeval (17 / 10 : ℝ) quarticRhoPoly)
      (aeval (2 : ℝ) quarticRhoPoly) := ⟨h17.le, h2.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
    intermediate_value_Icc (by norm_num : (17 / 10 : ℝ) ≤ 2) hcont.continuousOn hmem
  refine ⟨x₀, ?_, ?_, hx₀_zero⟩
  · refine lt_of_le_of_ne hx₀_mem.1 ?_
    rintro rfl
    exact h17.ne hx₀_zero
  · refine lt_of_le_of_ne hx₀_mem.2 ?_
    rintro rfl
    exact h2.ne' hx₀_zero

/-- `quarticRho` is the greatest real root of `quarticRhoPoly`. -/
theorem isGreatest_quarticRho :
    IsGreatest {x : ℝ | aeval x quarticRhoPoly = 0} quarticRho := by
  let Q : ℝ[X] := quarticRhoPoly.map (algebraMap ℤ ℝ)
  have hmon : quarticRhoPoly.Monic := by
    rw [quarticRhoPoly_def]
    monicity!
  have hQ_ne : Q ≠ 0 := (hmon.map (algebraMap ℤ ℝ)).ne_zero
  have hset_eq : {x : ℝ | aeval x quarticRhoPoly = 0} = (Q.roots.toFinset : Set ℝ) := by
    ext x
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ_ne,
      IsRoot.def, eval_map, ← aeval_def]
  have hfin : {x : ℝ | aeval x quarticRhoPoly = 0}.Finite := by
    rw [hset_eq]
    exact Finset.finite_toSet _
  obtain ⟨x₀, -, -, hx₀⟩ := exists_root_quarticRhoPoly_Ioo
  have hne : {x : ℝ | aeval x quarticRhoPoly = 0}.Nonempty := ⟨x₀, hx₀⟩
  rw [quarticRho_def]
  exact ⟨hfin.isCompact.sSup_mem hne, fun x hx ↦ le_csSup hfin.bddAbove hx⟩

/-- `quarticRho` is a real root of $X^4 - X^3 - X^2 - X + 1$. -/
@[simp]
theorem aeval_quarticRho : aeval quarticRho quarticRhoPoly = 0 :=
  isGreatest_quarticRho.1

/-- Explicit enclosure $17 / 10 < \rho < 2$ for the largest real root $\rho$ of
$X^4 - X^3 - X^2 - X + 1$. -/
theorem quarticRho_bounds : 17 / 10 < quarticRho ∧ quarticRho < 2 := by
  obtain ⟨hmem, hmax⟩ := isGreatest_quarticRho
  obtain ⟨x₀, hx₀_gt, -, hx₀_root⟩ := exists_root_quarticRhoPoly_Ioo
  refine ⟨lt_of_lt_of_le hx₀_gt (hmax hx₀_root), ?_⟩
  by_contra hge2
  push Not at hge2
  have hpos : 0 < aeval quarticRho quarticRhoPoly := by
    rw [aeval_quarticRhoPoly]
    have hexpand : quarticRho ^ 4 - quarticRho ^ 3 - quarticRho ^ 2 - quarticRho + 1 =
        (quarticRho - 2) ^ 4 + 7 * (quarticRho - 2) ^ 3 + 17 * (quarticRho - 2) ^ 2 +
          15 * (quarticRho - 2) + 3 := by ring
    have hsub : 0 ≤ quarticRho - 2 := sub_nonneg.mpr hge2
    rw [hexpand]
    positivity
  exact hpos.ne' hmem

end Papers.arxiv_2610_33631
