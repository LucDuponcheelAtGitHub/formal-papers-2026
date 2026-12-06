module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "The generating function
   of A348410 in OEIS using the diagonal method and another sequence (A001008) from OEIS",
   arXiv:2605.21255, https://arxiv.org/abs/2605.21255. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.BivariateDiagonal
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2605_21255.Defs
public import TauCeti.Analysis.Contour.Residue.Quotient
public import TauCeti.Analysis.Contour.Residue.Theorem

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.ComputeDegree
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Diagonal Extraction, Root Expansions, and Residue Formula for A348410

Formalizes the diagonalization derivation of the generating function of OEIS sequence A348410 in
Helmut Prodinger's note (`arXiv:2605.21255`), proved under standard Lean axioms: formal diagonal
identities and rational representation in `smallRootSeries`, formal Laurent and Puiseux expansions
of `largeRootOne`, `puiseuxRootTwo`, and `puiseuxRootThree`, and the complex-analytic contour
integral, root separation, and Cauchy residue evaluation of `complexGeneratingG`.

## Main declarations

- `Papers.arxiv_2605_21255.diagonal_bivariateSeries`,
  `Papers.arxiv_2605_21255.lagrangeDiagonal_baseFactor`,
  `Papers.arxiv_2605_21255.a348410Series_denom_mul_eq`,
  `Papers.arxiv_2605_21255.a348410Series_denom_mul_eq_factored`,
  `Papers.arxiv_2605_21255.a348410Series_eq_div_smallRootSeries`.
- `Papers.arxiv_2605_21255.largeRootOne`, `Papers.arxiv_2605_21255.largeRootOne_quartic_eq`,
  `Papers.arxiv_2605_21255.puiseuxRootTwo`, `Papers.arxiv_2605_21255.puiseuxRootThree`,
  `Papers.arxiv_2605_21255.puiseuxRootTwo_quartic_eq`,
  `Papers.arxiv_2605_21255.puiseuxRootThree_quartic_eq`.
- `Papers.arxiv_2605_21255.complexBivariateF`, `Papers.arxiv_2605_21255.complexGeneratingG`,
  `Papers.arxiv_2605_21255.complexSmallRoot`,
  `Papers.arxiv_2605_21255.complexGeneratingG_eq_circleIntegral`,
  `Papers.arxiv_2605_21255.exists_largeRoots_kernelDenomPoly`,
  `Papers.arxiv_2605_21255.complexGeneratingG_eq_residue`,
  `Papers.arxiv_2605_21255.complexGeneratingG_eq_div_complexSmallRoot`.

## Source correspondence

Compiled source `A348410.tex` (`arXiv:2605.21255`):
- Lines 128–130 & 166:
  `bivariateSeries_eq_geometricBivariate`..`a348410Series_eq_div_smallRootSeries`.
- Lines 146–151: `largeRootOne`..`order_largeRootOne`,
  `puiseuxRootTwo`..`order_puiseuxRootTwo`, `puiseuxRootThree`..`order_puiseuxRootThree`.
- Lines 125 & 135–167: `complexBivariateF`..`complexGeneratingG_eq_div_complexSmallRoot`.
-/

public section

namespace Papers.arxiv_2605_21255

open PowerSeries

/-! ### 1. Formal diagonal and algebraic rational formula -/

/-- `bivariateSeries R` coincides with `MvPowerSeries.geometricBivariate (baseFactor R)`. -/
theorem bivariateSeries_eq_geometricBivariate (R : Type*) [CommRing R] :
    bivariateSeries R = MvPowerSeries.geometricBivariate (baseFactor R) := by ext d; simp

/-- Applying `MvPowerSeries.diagonal` to `bivariateSeries R` extracts `a348410Series R`. -/
theorem diagonal_bivariateSeries (R : Type*) [CommRing R] :
    MvPowerSeries.diagonal R (bivariateSeries R) = a348410Series R := by ext n; simp

/-- The univariate Lagrange diagonal of `baseFactor R` equals `a348410Series R`. -/
theorem lagrangeDiagonal_baseFactor (R : Type*) [CommRing R] :
    PowerSeries.lagrangeDiagonal (baseFactor R) = a348410Series R := by
  rw [← PowerSeries.diagonal_geometricBivariate_eq_lagrangeDiagonal,
    ← bivariateSeries_eq_geometricBivariate, diagonal_bivariateSeries]

private theorem lagrangeParam_baseFactor (R : Type*) [CommRing R] :
    PowerSeries.lagrangeParam (baseFactor R) (by simp) = X - X ^ 2 - X ^ 3 + X ^ 4 := by
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr
    (constantCoeff_baseFactor R ▸ isUnit_one)).mul_right_cancel ?_
  rw [PowerSeries.lagrangeParam_mul_self,
    show (X - X ^ 2 - X ^ 3 + X ^ 4 : R⟦X⟧) * baseFactor R =
      X * ((1 - X - X ^ 2 + X ^ 3) * baseFactor R) by ring,
    one_sub_X_sub_X_sq_add_X_cube_mul_baseFactor, mul_one]

/-- Division-free algebraic identity $(1 - X s_4 - 4 X^2 s_4^2) g(X) = 1 - X^2 s_4^2$ over any
commutative ring $R$. -/
theorem a348410Series_denom_mul_eq (R : Type*) [CommRing R] :
    (1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2) * a348410Series R =
      1 - X ^ 2 * smallRootSeries R ^ 2 := by
  let T : R⟦X⟧ := PowerSeries.lagrangeSeries (baseFactor R) (by simp)
  have hT : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries (baseFactor R) (by simp)
  have hdP : d⁄dX (PowerSeries.lagrangeParam (baseFactor R) (by simp)) =
      (1 - X) * (1 - X - 4 * X ^ 2) := by
    rw [lagrangeParam_baseFactor]
    simp only [map_add, map_sub, PowerSeries.derivative_X, PowerSeries.derivative_pow,
      Nat.cast_ofNat]; ring
  have hsubP : (d⁄dX (PowerSeries.lagrangeParam (baseFactor R) (by simp))).subst T =
      (1 - X * smallRootSeries R) *
        (1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2) := by
    rw [hdP, ← PowerSeries.coe_substAlgHom hT]
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.substAlgHom_X]
    dsimp only [T]; rw [← X_mul_smallRootSeries R]; ring
  have hhk := PowerSeries.lagrangeDiagonal_mul_subst_mul_derivative_lagrangeParam_eq_one
    (baseFactor R) (by simp)
  rw [lagrangeDiagonal_baseFactor, ← smallRootSeries_def R, hsubP] at hhk
  have hms := mul_smallRootSeries_eq_one R
  linear_combination
    (1 + X * smallRootSeries R) * (1 - X * smallRootSeries R) * hhk -
      (1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2) * a348410Series R * hms

/-- Factored numerator form $(1 - X s_4 - 4 X^2 s_4^2) g(X) = (1 + s_4 X)(1 - s_4 X)$. -/
theorem a348410Series_denom_mul_eq_factored (R : Type*) [CommRing R] :
    (1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2) * a348410Series R =
      (1 + smallRootSeries R * X) * (1 - smallRootSeries R * X) := by
  rw [a348410Series_denom_mul_eq]; ring

/-- Over any field $K$, $g(X) = (1 - s_4(X)^2 X^2) (1 - X s_4(X) - 4 X^2 s_4(X)^2)^{-1}$. -/
theorem a348410Series_eq_div_smallRootSeries (K : Type*) [Field K] :
    a348410Series K =
      (1 - smallRootSeries K ^ 2 * X ^ 2) *
        (1 - X * smallRootSeries K - 4 * X ^ 2 * smallRootSeries K ^ 2)⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      (1 - X * smallRootSeries K - 4 * X ^ 2 * smallRootSeries K ^ 2) ≠ 0 := by simp [pow_two]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm, a348410Series_denom_mul_eq]; ring

/-! ### 2. Formal Laurent and Puiseux expansions of the unbounded roots $s_1, s_2, s_3$ -/

private theorem laurent_quartic_of_powerSeries_eq {R : Type*} [CommRing R] {u : R⟦X⟧} {m : ℕ}
    {Z s : LaurentSeries R} (hu : u - u ^ 2 - u ^ 3 + u ^ 4 = X ^ m)
    (hZ_def : Z = ((X : R⟦X⟧) : LaurentSeries R) ^ m)
    (hs_def : s = (u : LaurentSeries R) * HahnSeries.single (-(m : ℤ)) 1) :
    -1 + s - Z * s ^ 2 - Z ^ 2 * s ^ 3 + Z ^ 3 * s ^ 4 = 0 := by
  have hZ : Z = HahnSeries.single (m : ℤ) 1 := by
    rw [hZ_def, PowerSeries.coe_X, ← RatFunc.single_one_eq_pow]
  have h1 : HahnSeries.single (m : ℤ) (1 : R) * HahnSeries.single (-(m : ℤ)) 1 = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  have hZs : Z * s = (u : LaurentSeries R) := by
    rw [hs_def, hZ, mul_comm (u : LaurentSeries R), ← mul_assoc, h1, one_mul]
  have hp : ∀ k : ℕ, Z ^ k * s ^ (k + 1) =
      ((u ^ (k + 1) : R⟦X⟧) : LaurentSeries R) * HahnSeries.single (-(m : ℤ)) 1 := fun k ↦ by
    rw [pow_succ, ← mul_assoc, ← mul_pow, hZs, hs_def, ← mul_assoc, ← pow_succ,
      ← PowerSeries.coe_pow]
  have hp1 := hp 1; rw [pow_one] at hp1
  have hcomb : ((u - u ^ 2 - u ^ 3 + u ^ 4 : R⟦X⟧) : LaurentSeries R) *
      HahnSeries.single (-(m : ℤ)) 1 = 1 := by rw [hu, PowerSeries.coe_pow, ← hZ_def, hZ, h1]
  simp only [PowerSeries.coe_add, PowerSeries.coe_sub] at hcomb
  rw [hp1, hp 2, hp 3, hs_def]; linear_combination hcomb

private theorem coeff_mul_expand {R : Type*} [CommRing R] (f g : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (f * g) =
      ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i f * PowerSeries.coeff (k - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem coeff_mul_single_neg {R : Type*} [CommRing R] (f : R⟦X⟧) (m k : ℤ) :
    HahnSeries.coeff ((f : LaurentSeries R) * HahnSeries.single (-m) 1) k =
      HahnSeries.coeff (f : LaurentSeries R) (k + m) := by
  nth_rw 1 [show k = (k + m) + (-m) by omega]; rw [HahnSeries.coeff_mul_single_add, mul_one]

private theorem coeff_mul_single_neg_nat {R : Type*} [CommRing R] (f : R⟦X⟧) (m k : ℤ)
    (n : ℕ) (hn : k + m = (n : ℤ)) :
    HahnSeries.coeff ((f : LaurentSeries R) * HahnSeries.single (-m) 1) k =
      PowerSeries.coeff n f := by
  rw [coeff_mul_single_neg, hn, LaurentSeries.coeff_coe_powerSeries]

private theorem order_eq_of_coeff_ne_zero {R : Type*} [CommRing R] {x : LaurentSeries R} {g : ℤ}
    (hne : HahnSeries.coeff x g ≠ 0) (hvan : ∀ k < g, HahnSeries.coeff x k = 0) :
    x.order = g := by
  have hle := HahnSeries.order_le_of_coeff_ne_zero hne
  by_contra hlt_ne
  exact HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero hne)
    (hvan x.order (lt_of_le_of_ne hle hlt_ne))

private noncomputable def largeRootOneShift : ℚ⟦X⟧ :=
  PowerSeries.lagrangeSeries (((-1 + X) * (2 - X) ^ 2 : ℚ⟦X⟧)⁻¹) (by simp [pow_two, map_ofNat])

private theorem largeRootOneShift_eq :
    ((-1 + largeRootOneShift) * (2 - largeRootOneShift) ^ 2) * largeRootOneShift = X := by
  let q : ℚ⟦X⟧ := (-1 + X) * (2 - X) ^ 2
  have hv : PowerSeries.HasSubst largeRootOneShift :=
    PowerSeries.hasSubst_lagrangeSeries q⁻¹ (by simp [q, pow_two, map_ofNat])
  have hsub := congrArg (PowerSeries.substAlgHom hv)
    (PowerSeries.mul_inv_cancel q (by simp [q, pow_two, map_ofNat]))
  simp only [q, map_mul, map_add, map_sub, map_neg, map_one, map_pow, map_ofNat,
    PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at hsub
  have hlag : largeRootOneShift = X * (q⁻¹).subst largeRootOneShift :=
    PowerSeries.lagrangeSeries_eq_X_mul_subst q⁻¹ (by simp [q, pow_two, map_ofNat])
  calc
    ((-1 + largeRootOneShift) * (2 - largeRootOneShift) ^ 2) * largeRootOneShift
      = X * (((-1 + largeRootOneShift) * (2 - largeRootOneShift) ^ 2) *
          (q⁻¹).subst largeRootOneShift) := by nth_rw 3 [hlag]; ring
    _ = X := by rw [hsub, mul_one]

/-- Formal Laurent root $s_1(X) = -X^{-1} - \frac{1}{4} + \frac{1}{8} X - \frac{27}{256} X^2 +
\dots \in \mathbb{Q}\llparenthesis X \rrparenthesis$. -/
noncomputable def largeRootOne : LaurentSeries ℚ :=
  ((-1 + largeRootOneShift : ℚ⟦X⟧) : LaurentSeries ℚ) * HahnSeries.single (-1) 1

/-- `largeRootOne` satisfies $-1 + s_1 - X s_1^2 - X^2 s_1^3 + X^3 s_1^4 = 0$. -/
theorem largeRootOne_quartic_eq :
    -1 + largeRootOne - ((X : ℚ⟦X⟧) : LaurentSeries ℚ) * largeRootOne ^ 2 -
      ((X : ℚ⟦X⟧) : LaurentSeries ℚ) ^ 2 * largeRootOne ^ 3 +
      ((X : ℚ⟦X⟧) : LaurentSeries ℚ) ^ 3 * largeRootOne ^ 4 = 0 :=
  laurent_quartic_of_powerSeries_eq (u := -1 + largeRootOneShift) (m := 1)
    (by rw [pow_one]; linear_combination largeRootOneShift_eq) (pow_one _).symm rfl

private theorem coeff_largeRootOneShift :
    PowerSeries.coeff 0 largeRootOneShift = 0 ∧ PowerSeries.coeff 1 largeRootOneShift = -1 / 4 ∧
    PowerSeries.coeff 2 largeRootOneShift = 1 / 8 ∧
    PowerSeries.coeff 3 largeRootOneShift = -27 / 256 := by
  have hc0 : PowerSeries.coeff 0 largeRootOneShift = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_lagrangeSeries _ _
  have heq : (-4 : ℚ) • largeRootOneShift + (8 : ℚ) • (largeRootOneShift * largeRootOneShift) -
      (5 : ℚ) • (largeRootOneShift * (largeRootOneShift * largeRootOneShift)) +
      (largeRootOneShift * largeRootOneShift) * (largeRootOneShift * largeRootOneShift) = X := by
    simp only [Algebra.smul_def, algebraMap_eq, map_neg, map_ofNat]
    linear_combination largeRootOneShift_eq
  have h1 := congrArg (PowerSeries.coeff 1) heq
  have h2 := congrArg (PowerSeries.coeff 2) heq
  have h3 := congrArg (PowerSeries.coeff 3) heq
  simp only [map_add, map_sub, map_smul, smul_eq_mul, coeff_mul_expand, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, hc0, PowerSeries.coeff_X] at h1 h2 h3
  norm_num at h1; have hc1 : PowerSeries.coeff 1 largeRootOneShift = -1 / 4 := by linarith
  rw [hc1] at h2 h3; norm_num at h2
  have hc2 : PowerSeries.coeff 2 largeRootOneShift = 1 / 8 := by linarith
  rw [hc2] at h3; norm_num at h3
  exact ⟨hc0, hc1, hc2, by linarith⟩

/-- All Laurent coefficients of `largeRootOne` strictly below degree `-1` vanish. -/
theorem coeff_largeRootOne_of_lt_neg_one {k : ℤ} (hk : k < -1) :
    HahnSeries.coeff largeRootOne k = 0 := by
  rw [largeRootOne, coeff_mul_single_neg, PowerSeries.coeff_coe]
  exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim

/-- Coefficient $[X^{-1}] s_1(X) = -1$ of `largeRootOne`. -/
@[simp] theorem coeff_neg_one_largeRootOne : HahnSeries.coeff largeRootOne (-1) = -1 := by
  rw [largeRootOne, coeff_mul_single_neg_nat _ 1 (-1) 0 (by omega), map_add, map_neg,
    PowerSeries.coeff_one, coeff_largeRootOneShift.1]; norm_num

/-- Constant coefficient $[X^0] s_1(X) = -1/4$ of `largeRootOne`. -/
@[simp] theorem coeff_zero_largeRootOne : HahnSeries.coeff largeRootOne 0 = -1 / 4 := by
  rw [largeRootOne, coeff_mul_single_neg_nat _ 1 0 1 (by omega)]
  simp [coeff_largeRootOneShift.2.1]

/-- Linear coefficient $[X^1] s_1(X) = 1/8$ of `largeRootOne`. -/
@[simp] theorem coeff_one_largeRootOne : HahnSeries.coeff largeRootOne 1 = 1 / 8 := by
  rw [largeRootOne, coeff_mul_single_neg_nat _ 1 1 2 (by omega)]
  simp [coeff_largeRootOneShift.2.2.1]

/-- Quadratic coefficient $[X^2] s_1(X) = -27/256$ of `largeRootOne`. -/
@[simp] theorem coeff_two_largeRootOne : HahnSeries.coeff largeRootOne 2 = -27 / 256 := by
  rw [largeRootOne, coeff_mul_single_neg_nat _ 1 2 3 (by omega)]
  simp [coeff_largeRootOneShift.2.2.2]

/-- The Laurent valuation order of `largeRootOne` is `-1`. -/
@[simp] theorem order_largeRootOne : largeRootOne.order = -1 :=
  order_eq_of_coeff_ne_zero (by simp) fun _ hk ↦ coeff_largeRootOne_of_lt_neg_one hk

private noncomputable def puiseuxFactor : ℝ⟦X⟧ :=
  PowerSeries.C (Real.sqrt 2) *
    (PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ)).subst
      (PowerSeries.logOf (1 + PowerSeries.C (3 / 2 : ℝ) * X + PowerSeries.C (1 / 2 : ℝ) * X ^ 2))

private theorem constantCoeff_puiseuxFactor :
    PowerSeries.constantCoeff puiseuxFactor = Real.sqrt 2 := by
  let q : ℝ⟦X⟧ := 1 + PowerSeries.C (3 / 2 : ℝ) * X + PowerSeries.C (1 / 2 : ℝ) * X ^ 2
  have hL0 : PowerSeries.constantCoeff (PowerSeries.logOf q) = 0 :=
    PowerSeries.constantCoeff_logOf (by simp [q, pow_two])
  have hL : PowerSeries.HasSubst (PowerSeries.logOf q) := .of_constantCoeff_zero' hL0
  let E : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ)
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff (E - 1) = 0 by
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_exp, map_one, sub_self])
  have hsub := congrArg (PowerSeries.substAlgHom hL) (show E = 1 + X * g by linear_combination hg)
  simp only [map_add, map_one, map_mul, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom]
    at hsub
  change PowerSeries.constantCoeff
    (PowerSeries.C (Real.sqrt 2) * E.subst (PowerSeries.logOf q)) = _
  rw [hsub, map_mul, PowerSeries.constantCoeff_C, map_add, map_one, map_mul, hL0, zero_mul,
    add_zero, mul_one]

private theorem puiseuxFactor_sq : puiseuxFactor ^ 2 = (1 + X) * (2 + X) := by
  let q : ℝ⟦X⟧ := 1 + PowerSeries.C (3 / 2 : ℝ) * X + PowerSeries.C (1 / 2 : ℝ) * X ^ 2
  have hq : PowerSeries.constantCoeff q = 1 := by simp [q, pow_two]
  have hq1 : PowerSeries.HasSubst (q - 1) := .of_constantCoeff_zero' (by simp [hq])
  have hL : PowerSeries.HasSubst (PowerSeries.logOf q) :=
    .of_constantCoeff_zero' (PowerSeries.constantCoeff_logOf hq)
  let E : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ)
  have hE_sq : E ^ 2 = PowerSeries.exp ℝ := by
    rw [pow_two, PowerSeries.exp_mul_exp_eq_exp_add]; norm_num
  have hexpL : (PowerSeries.exp ℝ).subst (PowerSeries.logOf q) = q := by
    rw [PowerSeries.logOf_eq,
      ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hq1 (PowerSeries.exp ℝ),
      PowerSeries.subst_exp_log, ← PowerSeries.coe_substAlgHom hq1, map_add, map_one,
      PowerSeries.substAlgHom_X]; ring
  calc
    puiseuxFactor ^ 2
      = PowerSeries.C (Real.sqrt 2 ^ 2) * (E ^ 2).subst (PowerSeries.logOf q) := by
        change (PowerSeries.C (Real.sqrt 2) * E.subst (PowerSeries.logOf q)) ^ 2 = _
        rw [mul_pow, ← map_pow, ← PowerSeries.coe_substAlgHom hL, ← map_pow,
          PowerSeries.coe_substAlgHom]
    _ = PowerSeries.C 2 * q := by rw [Real.sq_sqrt (by positivity), hE_sq, hexpL]
    _ = (1 + X) * (2 + X) := by
      rw [show (1 + X) * (2 + X : ℝ⟦X⟧) = PowerSeries.C 2 + PowerSeries.C 3 * X + X ^ 2 by
        simp only [map_ofNat]; ring]
      ext n; simp [q, PowerSeries.coeff_C_mul, PowerSeries.coeff_C]; split_ifs <;> ring

private noncomputable def puiseuxShiftTwo : ℝ⟦X⟧ :=
  PowerSeries.lagrangeSeries puiseuxFactor⁻¹
    (by simp [constantCoeff_puiseuxFactor, Real.sqrt_ne_zero'.mpr])

private noncomputable def puiseuxShiftThree : ℝ⟦X⟧ :=
  PowerSeries.rescale (-1 : ℝ) puiseuxShiftTwo

private theorem puiseuxShiftTwo_eq :
    (1 + puiseuxShiftTwo) * (2 + puiseuxShiftTwo) * puiseuxShiftTwo ^ 2 = X ^ 2 := by
  have hη0 : PowerSeries.constantCoeff puiseuxFactor ≠ 0 := by
    rw [constantCoeff_puiseuxFactor]; positivity
  have hw : PowerSeries.HasSubst puiseuxShiftTwo :=
    PowerSeries.hasSubst_lagrangeSeries puiseuxFactor⁻¹ _
  have hsub1 := congrArg (PowerSeries.substAlgHom hw) (PowerSeries.mul_inv_cancel _ hη0)
  simp only [map_mul, map_one, PowerSeries.coe_substAlgHom] at hsub1
  have hlag : puiseuxShiftTwo = X * (puiseuxFactor⁻¹).subst puiseuxShiftTwo :=
    PowerSeries.lagrangeSeries_eq_X_mul_subst puiseuxFactor⁻¹ _
  have hwη : puiseuxFactor.subst puiseuxShiftTwo * puiseuxShiftTwo = X := by
    calc
      puiseuxFactor.subst puiseuxShiftTwo * puiseuxShiftTwo
        = X * (puiseuxFactor.subst puiseuxShiftTwo *
            (puiseuxFactor⁻¹).subst puiseuxShiftTwo) := by nth_rw 2 [hlag]; ring
      _ = X := by rw [hsub1, mul_one]
  have hsub2 := congrArg (PowerSeries.substAlgHom hw) puiseuxFactor_sq
  simp only [map_pow, map_mul, map_add, map_one, map_ofNat, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hsub2
  rw [show (1 + puiseuxShiftTwo) * (2 + puiseuxShiftTwo) * puiseuxShiftTwo ^ 2 =
    (puiseuxFactor.subst puiseuxShiftTwo * puiseuxShiftTwo) ^ 2 by rw [mul_pow, hsub2], hwη]

private theorem puiseuxShiftThree_eq :
    (1 + puiseuxShiftThree) * (2 + puiseuxShiftThree) * puiseuxShiftThree ^ 2 = X ^ 2 := by
  have h := congrArg (PowerSeries.rescale (-1 : ℝ)) puiseuxShiftTwo_eq
  simpa only [puiseuxShiftThree, map_mul, map_add, map_one, map_ofNat, map_pow,
    PowerSeries.rescale_X, map_neg, neg_one_mul, neg_sq] using h

/-- Formal Puiseux root $s_2(V) = V^{-2} + \frac{\sqrt{2}}{2} V^{-1} - \frac{3}{8} +
\frac{37 \sqrt{2}}{128} V + \dots \in \mathbb{R}\llparenthesis V \rrparenthesis$ ($z = V^2$). -/
noncomputable def puiseuxRootTwo : LaurentSeries ℝ :=
  ((1 + puiseuxShiftTwo : ℝ⟦X⟧) : LaurentSeries ℝ) * HahnSeries.single (-2) 1

/-- Conjugate formal Puiseux root $s_3(V) = V^{-2} - \frac{\sqrt{2}}{2} V^{-1} - \frac{3}{8} -
\frac{37 \sqrt{2}}{128} V + \dots \in \mathbb{R}\llparenthesis V \rrparenthesis$ ($z = V^2$). -/
noncomputable def puiseuxRootThree : LaurentSeries ℝ :=
  ((1 + puiseuxShiftThree : ℝ⟦X⟧) : LaurentSeries ℝ) * HahnSeries.single (-2) 1

/-- `puiseuxRootTwo` satisfies $-1 + s_2 - V^2 s_2^2 - V^4 s_2^3 + V^6 s_2^4 = 0$
($z = V^2$). -/
theorem puiseuxRootTwo_quartic_eq :
    -1 + puiseuxRootTwo - ((X : ℝ⟦X⟧) : LaurentSeries ℝ) ^ 2 * puiseuxRootTwo ^ 2 -
      ((X : ℝ⟦X⟧) : LaurentSeries ℝ) ^ 4 * puiseuxRootTwo ^ 3 +
      ((X : ℝ⟦X⟧) : LaurentSeries ℝ) ^ 6 * puiseuxRootTwo ^ 4 = 0 := by
  have h := laurent_quartic_of_powerSeries_eq (u := 1 + puiseuxShiftTwo) (m := 2)
    (s := puiseuxRootTwo) (by linear_combination puiseuxShiftTwo_eq) rfl rfl
  rw [← pow_mul, ← pow_mul] at h; exact h

/-- `puiseuxRootThree` satisfies $-1 + s_3 - V^2 s_3^2 - V^4 s_3^3 + V^6 s_3^4 = 0$
($z = V^2$). -/
theorem puiseuxRootThree_quartic_eq :
    -1 + puiseuxRootThree - ((X : ℝ⟦X⟧) : LaurentSeries ℝ) ^ 2 * puiseuxRootThree ^ 2 -
      ((X : ℝ⟦X⟧) : LaurentSeries ℝ) ^ 4 * puiseuxRootThree ^ 3 +
      ((X : ℝ⟦X⟧) : LaurentSeries ℝ) ^ 6 * puiseuxRootThree ^ 4 = 0 := by
  have h := laurent_quartic_of_powerSeries_eq (u := 1 + puiseuxShiftThree) (m := 2)
    (s := puiseuxRootThree) (by linear_combination puiseuxShiftThree_eq) rfl rfl
  rw [← pow_mul, ← pow_mul] at h; exact h

private theorem coeff_puiseuxShiftTwo :
    PowerSeries.coeff 0 puiseuxShiftTwo = 0 ∧
    PowerSeries.coeff 1 puiseuxShiftTwo = Real.sqrt 2 / 2 ∧
    PowerSeries.coeff 2 puiseuxShiftTwo = -3 / 8 ∧
    PowerSeries.coeff 3 puiseuxShiftTwo = 37 * Real.sqrt 2 / 128 := by
  have hc0 : PowerSeries.coeff 0 puiseuxShiftTwo = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_lagrangeSeries _ _
  have hc1 : PowerSeries.coeff 1 puiseuxShiftTwo = Real.sqrt 2 / 2 := by
    rw [puiseuxShiftTwo, PowerSeries.coeff_one_lagrangeSeries, PowerSeries.constantCoeff_inv,
      constantCoeff_puiseuxFactor]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]; rw [Real.sq_sqrt (by positivity)]
  have heq : (2 : ℝ) • (puiseuxShiftTwo * puiseuxShiftTwo) +
      (3 : ℝ) • (puiseuxShiftTwo * (puiseuxShiftTwo * puiseuxShiftTwo)) +
      (puiseuxShiftTwo * puiseuxShiftTwo) * (puiseuxShiftTwo * puiseuxShiftTwo) = X ^ 2 := by
    simp only [Algebra.smul_def, algebraMap_eq, map_ofNat]; linear_combination puiseuxShiftTwo_eq
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ', hs2, mul_comm]
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h3 := congrArg (PowerSeries.coeff 3) heq
  have h4 := congrArg (PowerSeries.coeff 4) heq
  simp only [map_add, map_smul, smul_eq_mul, coeff_mul_expand, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, hc0, hc1, PowerSeries.coeff_X_pow] at h3 h4
  norm_num at h3; ring_nf at h3; rw [hs3] at h3
  have hc2 : PowerSeries.coeff 2 puiseuxShiftTwo = -3 / 8 := mul_left_cancel₀ hs2_ne (by linarith)
  rw [hc2] at h4; norm_num at h4; ring_nf at h4; rw [hs2, hs4] at h4
  have h37 : Real.sqrt 2 * (37 * Real.sqrt 2 / 128) = 37 / 64 := by ring_nf; rw [hs2]; norm_num
  exact ⟨hc0, hc1, hc2, mul_left_cancel₀ hs2_ne (by linarith)⟩

/-- All Puiseux coefficients of `puiseuxRootTwo` strictly below degree `-2` vanish. -/
theorem coeff_puiseuxRootTwo_of_lt_neg_two {k : ℤ} (hk : k < -2) :
    HahnSeries.coeff puiseuxRootTwo k = 0 := by
  rw [puiseuxRootTwo, coeff_mul_single_neg, PowerSeries.coeff_coe]
  exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim

/-- Coefficient $[V^{-2}] s_2(V) = 1$ of `puiseuxRootTwo`. -/
@[simp] theorem coeff_neg_two_puiseuxRootTwo : HahnSeries.coeff puiseuxRootTwo (-2) = 1 := by
  rw [puiseuxRootTwo, coeff_mul_single_neg_nat _ 2 (-2) 0 (by omega), map_add,
    PowerSeries.coeff_one, coeff_puiseuxShiftTwo.1]; norm_num

/-- Coefficient $[V^{-1}] s_2(V) = \frac{\sqrt{2}}{2}$ of `puiseuxRootTwo`. -/
@[simp] theorem coeff_neg_one_puiseuxRootTwo :
    HahnSeries.coeff puiseuxRootTwo (-1) = Real.sqrt 2 / 2 := by
  rw [puiseuxRootTwo, coeff_mul_single_neg_nat _ 2 (-1) 1 (by omega)]
  simp [coeff_puiseuxShiftTwo.2.1]

/-- Constant coefficient $[V^0] s_2(V) = -\frac{3}{8}$ of `puiseuxRootTwo`. -/
@[simp] theorem coeff_zero_puiseuxRootTwo : HahnSeries.coeff puiseuxRootTwo 0 = -3 / 8 := by
  rw [puiseuxRootTwo, coeff_mul_single_neg_nat _ 2 0 2 (by omega)]
  simp [coeff_puiseuxShiftTwo.2.2.1]

/-- Linear coefficient $[V^1] s_2(V) = \frac{37 \sqrt{2}}{128}$ of `puiseuxRootTwo`. -/
@[simp] theorem coeff_one_puiseuxRootTwo :
    HahnSeries.coeff puiseuxRootTwo 1 = 37 * Real.sqrt 2 / 128 := by
  rw [puiseuxRootTwo, coeff_mul_single_neg_nat _ 2 1 3 (by omega)]
  simp [coeff_puiseuxShiftTwo.2.2.2]

/-- The Laurent valuation order of `puiseuxRootTwo` in $V = \sqrt{z}$ is `-2`. -/
@[simp] theorem order_puiseuxRootTwo : puiseuxRootTwo.order = -2 :=
  order_eq_of_coeff_ne_zero (by simp) fun _ hk ↦ coeff_puiseuxRootTwo_of_lt_neg_two hk

/-- All Puiseux coefficients of `puiseuxRootThree` strictly below degree `-2` vanish. -/
theorem coeff_puiseuxRootThree_of_lt_neg_two {k : ℤ} (hk : k < -2) :
    HahnSeries.coeff puiseuxRootThree k = 0 := by
  rw [puiseuxRootThree, coeff_mul_single_neg, PowerSeries.coeff_coe]
  exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim

/-- Coefficient $[V^{-2}] s_3(V) = 1$ of `puiseuxRootThree`. -/
@[simp] theorem coeff_neg_two_puiseuxRootThree : HahnSeries.coeff puiseuxRootThree (-2) = 1 := by
  rw [puiseuxRootThree, coeff_mul_single_neg_nat _ 2 (-2) 0 (by omega), map_add,
    PowerSeries.coeff_one, puiseuxShiftThree, PowerSeries.coeff_rescale, coeff_puiseuxShiftTwo.1]
  norm_num

/-- Coefficient $[V^{-1}] s_3(V) = -\frac{\sqrt{2}}{2}$ of `puiseuxRootThree`. -/
@[simp] theorem coeff_neg_one_puiseuxRootThree :
    HahnSeries.coeff puiseuxRootThree (-1) = -(Real.sqrt 2 / 2) := by
  rw [puiseuxRootThree, coeff_mul_single_neg_nat _ 2 (-1) 1 (by omega)]
  simp [puiseuxShiftThree, coeff_puiseuxShiftTwo.2.1]

/-- Constant coefficient $[V^0] s_3(V) = -\frac{3}{8}$ of `puiseuxRootThree`. -/
@[simp] theorem coeff_zero_puiseuxRootThree : HahnSeries.coeff puiseuxRootThree 0 = -3 / 8 := by
  rw [puiseuxRootThree, coeff_mul_single_neg_nat _ 2 0 2 (by omega)]
  simp [puiseuxShiftThree, coeff_puiseuxShiftTwo.2.2.1]

/-- Linear coefficient $[V^1] s_3(V) = -\frac{37 \sqrt{2}}{128}$ of `puiseuxRootThree`. -/
@[simp] theorem coeff_one_puiseuxRootThree :
    HahnSeries.coeff puiseuxRootThree 1 = -(37 * Real.sqrt 2 / 128) := by
  rw [puiseuxRootThree, coeff_mul_single_neg_nat _ 2 1 3 (by omega), map_add,
    PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add, puiseuxShiftThree,
    PowerSeries.coeff_rescale, coeff_puiseuxShiftTwo.2.2.2]; ring

/-- The Laurent valuation order of `puiseuxRootThree` in $V = \sqrt{z}$ is `-2`. -/
@[simp] theorem order_puiseuxRootThree : puiseuxRootThree.order = -2 :=
  order_eq_of_coeff_ne_zero (by simp) fun _ hk ↦ coeff_puiseuxRootThree_of_lt_neg_two hk

/-! ### 3. Complex-analytic bivariate function, root separation, and residue formula -/

/-- Complex-analytic bivariate generating function
$F(x, y) = \sum_{n \ge 0} y^n (1 - x)^{-n} (1 - x^2)^{-n}$. -/
noncomputable def complexBivariateF (x y : ℂ) : ℂ :=
  ∑' n : ℕ, y ^ n * (1 - x)⁻¹ ^ n * (1 - x ^ 2)⁻¹ ^ n

/-- Explicit unfolding formula for `complexBivariateF`. -/
theorem complexBivariateF_def (x y : ℂ) :
    complexBivariateF x y = ∑' n : ℕ, y ^ n * (1 - x)⁻¹ ^ n * (1 - x ^ 2)⁻¹ ^ n := by rfl

/-- Geometric convergence of `complexBivariateF x y` to
$(1 + x)(1 - x)^2 / (1 - x - x^2 + x^3 - y)$ on $|x| < 1$, $|y| < |(1 - x)(1 - x^2)|$. -/
theorem hasSum_complexBivariateF {x y : ℂ} (hx : ‖x‖ < 1)
    (hy : ‖y‖ < ‖(1 - x) * (1 - x ^ 2)‖) :
    HasSum (fun n : ℕ ↦ y ^ n * (1 - x)⁻¹ ^ n * (1 - x ^ 2)⁻¹ ^ n)
      ((1 + x) * (1 - x) ^ 2 / (1 - x - x ^ 2 + x ^ 3 - y)) := by
  let D : ℂ := (1 - x) * (1 - x ^ 2)
  have hD_ne : D ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hx; linarith)
    (sub_ne_zero.mpr fun h ↦ by
      have h2 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg x]
      rw [← h, norm_one] at h2; linarith)
  have hgeom := hasSum_geometric_of_norm_lt_one
    (show ‖y / D‖ < 1 by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hD_ne)).mpr hy)
  have hterm : (fun n : ℕ ↦ (y / D) ^ n) =
      fun n : ℕ ↦ y ^ n * (1 - x)⁻¹ ^ n * (1 - x ^ 2)⁻¹ ^ n := by
    ext n; simp only [D, div_eq_mul_inv, mul_inv, mul_pow]; ring
  have hval : (1 - y / D)⁻¹ = (1 + x) * (1 - x) ^ 2 / (1 - x - x ^ 2 + x ^ 3 - y) := by
    rw [show 1 - y / D = (D - y) / D by rw [sub_div, div_self hD_ne], inv_div]
    congr 1 <;> (dsimp only [D]; ring)
  rwa [hterm, hval] at hgeom

/-- Rational closed form $F(x, y) = \frac{(1 + x)(1 - x)^2}{1 - x - x^2 + x^3 - y}$. -/
theorem complexBivariateF_eq_div {x y : ℂ} (hx : ‖x‖ < 1)
    (hy : ‖y‖ < ‖(1 - x) * (1 - x ^ 2)‖) :
    complexBivariateF x y = (1 + x) * (1 - x) ^ 2 / (1 - x - x ^ 2 + x ^ 3 - y) :=
  (hasSum_complexBivariateF hx hy).tsum_eq

/-- Substituted rational kernel identity
$F(z t, t^{-1}) t^{-1} = \frac{(1 + t z)(1 - t z)^2}{-1 + t - z^2 t^3 - z t^2 + z^3 t^4}$. -/
theorem complexBivariateF_kernel_eq {z t : ℂ} (ht : t ≠ 0) (hzt : ‖z * t‖ < 1)
    (htinv : ‖t⁻¹‖ < ‖(1 - z * t) * (1 - (z * t) ^ 2)‖) :
    complexBivariateF (z * t) t⁻¹ * t⁻¹ =
      ((1 + t * z) * (1 - t * z) ^ 2) / (-1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4) := by
  rw [complexBivariateF_eq_div hzt htinv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
    show (1 - z * t - (z * t) ^ 2 + (z * t) ^ 3 - t⁻¹) * t =
      -1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4 by
    rw [sub_mul, inv_mul_cancel₀ ht]; ring]
  congr 1; ring

/-- Complex-analytic diagonal generating function $g(z) = \sum_{n \ge 0} a_n z^n$. -/
noncomputable def complexGeneratingG (z : ℂ) : ℂ :=
  ∑' n : ℕ, (a348410 n : ℂ) * z ^ n

/-- Explicit unfolding formula for `complexGeneratingG`. -/
theorem complexGeneratingG_def (z : ℂ) :
    complexGeneratingG z = ∑' n : ℕ, (a348410 n : ℂ) * z ^ n := by rfl

private noncomputable def baseAnalyticFactor (w : ℂ) : ℂ := ((1 - w) * (1 - w ^ 2))⁻¹

private theorem iteratedDeriv_baseAnalyticFactor_pow_div_factorial (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ baseAnalyticFactor w ^ n) 0 / (n.factorial : ℂ) =
      (a348410 n : ℂ) := by
  let Q : Polynomial ℂ := ((1 - Polynomial.X) * (1 - Polynomial.X ^ 2)) ^ n
  have hQ0 : Q.eval (0 : ℂ) ≠ 0 := by simp [Q]
  let P : Polynomial ℂ := 1
  have hfun : (fun w : ℂ ↦ P.eval w / Q.eval w) =
      fun w : ℂ ↦ baseAnalyticFactor w ^ n := by
    ext w
    simp only [P, Q, baseAnalyticFactor, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, one_div, inv_pow]
  obtain ⟨R, hR⟩ := Polynomial.X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul (P := P) hQ0 (n + 1)
  simp only [map_zero, sub_zero, hfun] at hR
  let S : Polynomial ℂ := ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (iteratedDeriv j (fun w ↦ baseAnalyticFactor w ^ n) 0 / (j.factorial : ℂ)) *
      Polynomial.X ^ j
  have hR_ps := congrArg (fun p : Polynomial ℂ ↦ (p : ℂ⟦X⟧)) hR
  simp only [P, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X] at hR_ps
  have hQbf : (Q : ℂ⟦X⟧) * baseFactor ℂ ^ n = 1 := by
    rw [show (Q : ℂ⟦X⟧) = ((1 - X) * (1 - X ^ 2)) ^ n by simp [Q], ← mul_pow,
      one_sub_X_mul_one_sub_X_sq_mul_baseFactor, one_pow]
  have hmul := congrArg (· * baseFactor ℂ ^ n) hR_ps
  rw [show (1 - (S : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)) * baseFactor ℂ ^ n = baseFactor ℂ ^ n - (S : ℂ⟦X⟧) by
    rw [sub_mul, one_mul, mul_assoc, hQbf, mul_one], mul_assoc] at hmul
  have hcoeff := congrArg (PowerSeries.coeff n) hmul
  rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
    ← cast_a348410 ℂ n, Polynomial.coeff_coe, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_iff_pos_right, zero_lt_one,
    ↓reduceIte] at hcoeff
  linear_combination -hcoeff

private theorem baseFactor_closedBall_bounds {z t : ℂ} (hz : ‖z‖ < 1 / 32)
    (ht : t ∈ Metric.closedBall (0 : ℂ) 2) :
    1 / 2 < ‖(1 - z * t) * (1 - (z * t) ^ 2)‖ ∧ (1 - z * t) * (1 - (z * t) ^ 2) ≠ 0 := by
  have ht2 : ‖t‖ ≤ 2 := by simpa using ht
  have hzt : ‖z * t‖ ≤ 1 / 16 := by rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg t]
  have h1 : 15 / 16 ≤ ‖1 - z * t‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * t); rw [norm_one] at h; linarith
  have h2 : 255 / 256 ≤ ‖1 - (z * t) ^ 2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((z * t) ^ 2)
    rw [norm_one, norm_pow] at h; nlinarith [norm_nonneg (z * t)]
  have hprod : 1 / 2 < ‖(1 - z * t) * (1 - (z * t) ^ 2)‖ := by rw [norm_mul]; nlinarith
  exact ⟨hprod, norm_ne_zero_iff.mp (by linarith)⟩

/-- For $|z| < 1/32$, $\sum_{n \ge 0} a_n z^n$ converges to the Hautus–Klarner circle integral
over $|t| = 2$. -/
theorem hasSum_complexGeneratingG_circleIntegral {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    HasSum (fun n : ℕ ↦ (a348410 n : ℂ) * z ^ n)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ t in C(0, 2),
          ((1 + t * z) * (1 - t * z) ^ 2) /
            (-1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4)) := by
  have hdiff : DifferentiableOn ℂ (fun t ↦ baseAnalyticFactor (z * t))
      (Metric.closedBall 0 2) := fun t ht ↦
    ((show DifferentiableAt ℂ (fun w ↦ (1 - z * w) * (1 - (z * w) ^ 2)) t by fun_prop).inv
      (baseFactor_closedBall_bounds hz ht).2).differentiableWithinAt
  have hbound : ∀ t ∈ Metric.sphere (0 : ℂ) 2, ‖baseAnalyticFactor (z * t)‖ < 2 := fun t ht ↦ by
    have hb := (baseFactor_closedBall_bounds hz (Metric.sphere_subset_closedBall ht)).1
    rw [baseAnalyticFactor, norm_inv]
    exact (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hhk := Complex.hasSum_circleIntegral_geometric_diagonal (by norm_num : (0 : ℝ) < 2)
    hdiff hbound
  simp only [iteratedDeriv_baseAnalyticFactor_pow_div_factorial] at hhk
  have hint : (∮ t in C(0, 2), (t - baseAnalyticFactor (z * t))⁻¹) =
      ∮ t in C(0, 2),
        ((1 + t * z) * (1 - t * z) ^ 2) /
          (-1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4) := by
    refine circleIntegral.integral_congr (by norm_num) fun t ht ↦ ?_
    have hne := (baseFactor_closedBall_bounds hz (Metric.sphere_subset_closedBall ht)).2
    dsimp only [baseAnalyticFactor]
    rw [show t - ((1 - z * t) * (1 - (z * t) ^ 2))⁻¹ =
        (t * ((1 - z * t) * (1 - (z * t) ^ 2)) - 1) / ((1 - z * t) * (1 - (z * t) ^ 2)) by
      rw [sub_div, mul_div_cancel_right₀ t hne, one_div], inv_div]
    congr 1 <;> ring
  rwa [hint] at hhk

/-- Hautus–Klarner circle integral representation of `complexGeneratingG z` for $|z| < 1/32$. -/
theorem complexGeneratingG_eq_circleIntegral {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    complexGeneratingG z =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ t in C(0, 2),
          ((1 + t * z) * (1 - t * z) ^ 2) /
            (-1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4) :=
  (hasSum_complexGeneratingG_circleIntegral hz).tsum_eq

/-- The complex-analytic small root $s_4(z) = \sum_{n \ge 0} ([X^n] s_4) z^n$. -/
noncomputable def complexSmallRoot (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff (R := ℤ) n (smallRootSeries ℤ)) : ℂ) * z ^ n

/-- Explicit unfolding formula for `complexSmallRoot`. -/
theorem complexSmallRoot_def (z : ℂ) :
    complexSmallRoot z =
      ∑' n : ℕ, ((PowerSeries.coeff (R := ℤ) n (smallRootSeries ℤ)) : ℂ) * z ^ n := by rfl

private theorem norm_coeff_smallRootSeries_le (n : ℕ) :
    ‖((PowerSeries.coeff (R := ℤ) n (smallRootSeries ℤ)) : ℂ)‖ ≤ 8 ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · have hrel := nsmul_coeff_smallRootSeries ℤ n
    rw [nsmul_eq_mul, Int.cast_id, bivariateCoeff_eq_sum_choose n (by omega),
      Nat.add_sub_cancel] at hrel
    have hpos_n : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range (n / 2 + 1),
        ((n + k).choose k : ℤ) * ((n + (n - 2 * k)).choose (n - 2 * k) : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_le : (∑ k ∈ Finset.range (n / 2 + 1),
        ((n + k).choose k : ℤ) * ((n + (n - 2 * k)).choose (n - 2 * k) : ℤ)) ≤
        ((n + 1 : ℕ) : ℤ) * (8 : ℤ) ^ n := by
      refine (Finset.sum_le_card_nsmul _ _ ((8 : ℤ) ^ n) fun k hk ↦ ?_).trans ?_
      · rw [Finset.mem_range] at hk
        exact_mod_cast (Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
          (Nat.choose_le_two_pow _ _)).trans ((Nat.pow_add 2 _ _).symm.le.trans
            ((Nat.pow_le_pow_right (by omega)
              (by omega : n + k + (n + (n - 2 * k)) ≤ 3 * n)).trans (by rw [Nat.pow_mul])))
      · simp only [Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n / 2 + 1 ≤ n + 1))
          (by positivity)
    rw [← hrel] at hnonneg hsum_le
    have h0 := nonneg_of_mul_nonneg_right hnonneg hpos_n
    have h8 := le_of_mul_le_mul_left hsum_le hpos_n
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast h8

/-- Value $s_4(0) = 1$ of `complexSmallRoot`. -/
@[simp] theorem complexSmallRoot_zero : complexSmallRoot 0 = 1 := by
  rw [complexSmallRoot_def, tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro n hn; simp [zero_pow hn]

private theorem norm_complexSmallRoot_sub_one_le {z : ℂ} (hz : ‖z‖ < 1 / 8) :
    ‖complexSmallRoot z - 1‖ ≤ (8 * ‖z‖) / (1 - 8 * ‖z‖) := by
  let f : ℕ → ℂ := fun n ↦ ((PowerSeries.coeff (R := ℤ) n (smallRootSeries ℤ)) : ℂ) * z ^ n
  have hr0 : 0 ≤ 8 * ‖z‖ := by positivity
  have hr1 : 8 * ‖z‖ < 1 := by linarith
  have hfb : ∀ n : ℕ, ‖f n‖ ≤ (8 * ‖z‖) ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_coeff_smallRootSeries_le n)
      (pow_nonneg (norm_nonneg z) n)
  have hf_sum : Summable (fun n ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfb (summable_geometric_of_lt_one hr0 hr1)
  have hf0 : f 0 = 1 := by simp [f, PowerSeries.coeff_zero_eq_constantCoeff]
  rw [show complexSmallRoot z - 1 = ∑' n : ℕ, f (n + 1) by
    change (∑' n : ℕ, f n) - 1 = _; rw [(Summable.of_norm hf_sum).tsum_eq_zero_add, hf0]; ring]
  have htail : Summable (fun n : ℕ ↦ ‖f (n + 1)‖) := hf_sum.comp_injective Nat.succ_injective
  have hgeom : HasSum (fun n : ℕ ↦ (8 * ‖z‖) ^ (n + 1)) ((8 * ‖z‖) / (1 - 8 * ‖z‖)) := by
    simpa only [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left (8 * ‖z‖)
  exact (norm_tsum_le_tsum_norm htail).trans
    ((htail.tsum_le_tsum (fun n ↦ hfb (n + 1)) hgeom.summable).trans hgeom.tsum_eq.le)

/-- For $|z| < 1/32$, $|s_4(z) - 1| < 1/2$. -/
theorem norm_complexSmallRoot_sub_one_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    ‖complexSmallRoot z - 1‖ < 1 / 2 :=
  (norm_complexSmallRoot_sub_one_le (by linarith)).trans_lt
    (by rw [div_lt_iff₀ (by linarith)]; linarith)

private theorem norm_complexSmallRoot_lt {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    ‖complexSmallRoot z‖ < 3 / 2 := by
  have h := norm_complexSmallRoot_sub_one_lt_half hz
  have htri := norm_add_le (complexSmallRoot z - 1) 1
  rw [sub_add_cancel, norm_one] at htri; linarith

/-- For $|z| < 1/32$, $s_4(z) \in \mathrm{ball}(0, 2)$. -/
theorem complexSmallRoot_mem_ball_two {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    complexSmallRoot z ∈ Metric.ball (0 : ℂ) 2 := by
  rw [Metric.mem_ball, dist_zero_right]; linarith [norm_complexSmallRoot_lt hz]

/-- `complexSmallRoot z` converges to `1` as $z \to 0$. -/
theorem tendsto_complexSmallRoot_zero :
    Filter.Tendsto complexSmallRoot (nhds 0) (nhds 1) := by
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  refine ⟨min (1 / 32) (ε / 16), by positivity, fun {z} hz ↦ ?_⟩
  rw [dist_zero_right] at hz; rw [Complex.dist_eq]
  have hz32 : ‖z‖ < 1 / 32 := lt_of_lt_of_le hz (min_le_left _ _)
  have hzε : ‖z‖ < ε / 16 := lt_of_lt_of_le hz (min_le_right _ _)
  exact (norm_complexSmallRoot_sub_one_le (by linarith)).trans_lt
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith)

/-- `complexSmallRoot` is continuous at `0`. -/
theorem continuousAt_complexSmallRoot_zero : ContinuousAt complexSmallRoot 0 := by
  rw [ContinuousAt, complexSmallRoot_zero]; exact tendsto_complexSmallRoot_zero

private noncomputable def evalPS (z : ℂ) (p : ℂ⟦X⟧) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n p * z ^ n

private def AbsConvAt (z : ℂ) (p : ℂ⟦X⟧) : Prop :=
  Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n p * z ^ n‖)

private theorem coeff_mul_range_mul_pow {z : ℂ} (p q : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (p * q) * z ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff k p * z ^ k) * (PowerSeries.coeff (n - k) q * z ^ (n - k)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : z ^ n = z ^ k * z ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [hpow]; exact mul_mul_mul_comm _ _ _ _

private theorem absConvAt_add {z : ℂ} {p q : ℂ⟦X⟧} (hp : AbsConvAt z p) (hq : AbsConvAt z q) :
    AbsConvAt z (p + q) ∧ evalPS z (p + q) = evalPS z p + evalPS z q :=
  ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [map_add, add_mul]; exact norm_add_le _ _) (hp.add hq),
   by simp only [evalPS, map_add, add_mul]; exact (Summable.of_norm hp).tsum_add (.of_norm hq)⟩

private theorem absConvAt_mul {z : ℂ} {p q : ℂ⟦X⟧} (hp : AbsConvAt z p) (hq : AbsConvAt z q) :
    AbsConvAt z (p * q) ∧ evalPS z (p * q) = evalPS z p * evalPS z q :=
  ⟨(summable_norm_sum_mul_range_of_summable_norm hp hq).congr fun n ↦ by
      rw [← coeff_mul_range_mul_pow],
   by rw [evalPS, evalPS, evalPS, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hp hq]
      exact tsum_congr (coeff_mul_range_mul_pow p q)⟩

private theorem absConvAt_pow {z : ℂ} {p : ℂ⟦X⟧} (hp : AbsConvAt z p) (k : ℕ) :
    AbsConvAt z (p ^ k) ∧ evalPS z (p ^ k) = evalPS z p ^ k := by
  induction k with
  | zero =>
    exact ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [PowerSeries.coeff_one, hn],
      by rw [pow_zero, pow_zero, evalPS, tsum_eq_single 0]; · simp
         intro n hn; simp [PowerSeries.coeff_one, hn]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]; obtain ⟨hm, hem⟩ := absConvAt_mul ih.1 hp
    exact ⟨hm, hem.trans (by rw [ih.2])⟩

/-- For $|z| < 1/32$, `complexSmallRoot z` satisfies
$-1 + s_4(z) - z s_4(z)^2 - z^2 s_4(z)^3 + z^3 s_4(z)^4 = 0$. -/
theorem complexSmallRoot_quartic_eq {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    -1 + complexSmallRoot z - z * complexSmallRoot z ^ 2 -
      z ^ 2 * complexSmallRoot z ^ 3 + z ^ 3 * complexSmallRoot z ^ 4 = 0 := by
  have hcast : ∀ n : ℕ, PowerSeries.coeff n (smallRootSeries ℂ) =
      ((PowerSeries.coeff (R := ℤ) n (smallRootSeries ℤ)) : ℂ) := fun n ↦ by
    rw [← map_smallRootSeries (Int.castRingHom ℂ), PowerSeries.coeff_map]; rfl
  have hs_eval : evalPS z (smallRootSeries ℂ) = complexSmallRoot z := by
    simp [evalPS, complexSmallRoot_def, hcast]
  have hs : AbsConvAt z (smallRootSeries ℂ) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [hcast, norm_mul, norm_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (norm_coeff_smallRootSeries_le n)
          (pow_nonneg (norm_nonneg z) n))
      (summable_geometric_of_lt_one (r := 8 * ‖z‖) (by positivity) (by linarith))
  have h1 : AbsConvAt z 1 ∧ evalPS z 1 = 1 := by simpa using absConvAt_pow hs 0
  have hX : AbsConvAt z X ∧ evalPS z X = z :=
    ⟨summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [PowerSeries.coeff_X, hn],
     by rw [evalPS, tsum_eq_single 1]; · simp
        intro n hn; simp [PowerSeries.coeff_X, hn]⟩
  have hbal : smallRootSeries ℂ + X ^ 3 * smallRootSeries ℂ ^ 4 =
      1 + X * smallRootSeries ℂ ^ 2 + X ^ 2 * smallRootSeries ℂ ^ 3 := by
    linear_combination smallRootSeries_quartic_eq ℂ
  obtain ⟨hs2, hes2⟩ := absConvAt_pow hs 2; obtain ⟨hs3, hes3⟩ := absConvAt_pow hs 3
  obtain ⟨hs4, hes4⟩ := absConvAt_pow hs 4
  obtain ⟨hX2, heX2⟩ := absConvAt_pow hX.1 2; obtain ⟨hX3, heX3⟩ := absConvAt_pow hX.1 3
  obtain ⟨ht2, het2⟩ := absConvAt_mul hX.1 hs2; obtain ⟨ht3, het3⟩ := absConvAt_mul hX2 hs3
  obtain ⟨ht4, het4⟩ := absConvAt_mul hX3 hs4
  have hlhs := (absConvAt_add hs ht4).2
  have hr12 := absConvAt_add h1.1 ht2; have hrhs := (absConvAt_add hr12.1 ht3).2
  have heq := congrArg (evalPS z) hbal
  rw [hlhs, hrhs, hr12.2, h1.2, het2, het3, het4, hes2, hes3, hes4, heX2, heX3, hX.2, hs_eval]
    at heq
  linear_combination heq

/-- Root separation bound: for $|z| < 1/32$, every root $t \ne s_4(z)$ of `kernelDenomPoly z`
satisfies $\frac{1}{4 |z|} \le |t|$. -/
theorem norm_ge_inv_four_norm_of_eval_kernelDenomPoly_eq_zero {z t : ℂ} (hz : ‖z‖ < 1 / 32)
    (hroot : (kernelDenomPoly z).eval t = 0) (hne : t ≠ complexSmallRoot z) :
    1 / (4 * ‖z‖) ≤ ‖t‖ := by
  let s₄ : ℂ := complexSmallRoot z
  have hs₄_eq := complexSmallRoot_quartic_eq hz
  rw [eval_kernelDenomPoly] at hroot
  have hs₄_norm : ‖s₄‖ < 3 / 2 := norm_complexSmallRoot_lt hz
  let u : ℂ := z * t; let v : ℂ := z * s₄
  have hv : ‖v‖ < 1 / 4 := by dsimp only [v]; rw [norm_mul]; nlinarith [norm_nonneg z]
  have hzt_ge : 1 / 4 ≤ ‖u‖ := by
    by_contra hu_lt; push Not at hu_lt
    have hfac : (t - s₄) * (1 - (u + v) - (u ^ 2 + u * v + v ^ 2) +
        (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)) = 0 := by
      dsimp only [u, v]; linear_combination hroot - hs₄_eq
    rcases mul_eq_zero.mp hfac with hts | hrem
    · exact hne (sub_eq_zero.mp hts)
    · have hp1 : ‖u + v‖ < 1 / 2 := (norm_add_le u v).trans_lt (by linarith)
      have hp2 : ‖u ^ 2 + u * v + v ^ 2‖ < 3 / 16 := by
        have h1 := norm_add_le (u ^ 2 + u * v) (v ^ 2); have h2 := norm_add_le (u ^ 2) (u * v)
        simp only [norm_pow, norm_mul] at h1 h2; nlinarith [norm_nonneg u, norm_nonneg v]
      have hp3 : ‖u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3‖ < 1 / 16 := by
        have h1 := norm_add_le (u ^ 3 + u ^ 2 * v + u * v ^ 2) (v ^ 3)
        have h2 := norm_add_le (u ^ 3 + u ^ 2 * v) (u * v ^ 2)
        have h3 := norm_add_le (u ^ 3) (u ^ 2 * v)
        have hu2 : ‖u‖ ^ 2 < 1 / 16 := by nlinarith [norm_nonneg u]
        have hv2 : ‖v‖ ^ 2 < 1 / 16 := by nlinarith [norm_nonneg v]
        simp only [norm_pow, norm_mul] at h1 h2 h3; nlinarith [norm_nonneg u, norm_nonneg v]
      have hpert : ‖(u + v) + (u ^ 2 + u * v + v ^ 2) -
          (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)‖ < 1 := by
        have h1 := norm_sub_le ((u + v) + (u ^ 2 + u * v + v ^ 2))
          (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)
        have h2 := norm_add_le (u + v) (u ^ 2 + u * v + v ^ 2); linarith
      have heq1 : (1 : ℂ) = (u + v) + (u ^ 2 + u * v + v ^ 2) -
          (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by linear_combination hrem
      rw [← heq1, norm_one] at hpert; linarith
  dsimp only [u] at hzt_ge; rw [norm_mul] at hzt_ge
  have hz_pos : 0 < ‖z‖ := by
    by_contra hz0
    rw [le_antisymm (not_lt.mp hz0) (norm_nonneg z), zero_mul] at hzt_ge; linarith
  rw [div_le_iff₀ (by positivity)]; linarith

/-- For $|z| < 1/32$, every root $t \ne s_4(z)$ of `kernelDenomPoly z` satisfies $2 < |t|$. -/
theorem two_lt_norm_of_eval_kernelDenomPoly_eq_zero {z t : ℂ} (hz : ‖z‖ < 1 / 32)
    (hroot : (kernelDenomPoly z).eval t = 0) (hne : t ≠ complexSmallRoot z) : 2 < ‖t‖ := by
  have hge := norm_ge_inv_four_norm_of_eval_kernelDenomPoly_eq_zero hz hroot hne
  have hz_pos : 0 < ‖z‖ := by
    by_contra hz0
    have hz_eq : z = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hz0) (norm_nonneg z))
    subst hz_eq; rw [eval_kernelDenomPoly] at hroot
    simp only [zero_mul, zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0), sub_zero,
      add_zero] at hroot
    exact hne (by rw [complexSmallRoot_zero]; linear_combination hroot)
  exact (by rw [lt_div_iff₀ (by positivity)]; linarith : 2 < 1 / (4 * ‖z‖)).trans_le hge

private theorem deriv_kernelDenom_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    1 - z * complexSmallRoot z ≠ 0 ∧
      1 - z * complexSmallRoot z - 4 * z ^ 2 * complexSmallRoot z ^ 2 ≠ 0 := by
  let u : ℂ := z * complexSmallRoot z
  have hs₄_norm : ‖complexSmallRoot z‖ < 3 / 2 := norm_complexSmallRoot_lt hz
  have hu : ‖u‖ < 3 / 64 := by dsimp only [u]; rw [norm_mul]; nlinarith [norm_nonneg z]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have heq : u = 1 := by dsimp only [u]; linear_combination -h0
    rw [heq, norm_one] at hu; linarith
  · have heq : (1 : ℂ) = u + 4 * u ^ 2 := by dsimp only [u]; linear_combination h0
    have hlt : ‖u + 4 * u ^ 2‖ < 1 := by
      have h1 := norm_add_le u (4 * u ^ 2)
      rw [show ‖4 * u ^ 2‖ = 4 * ‖u‖ ^ 2 by rw [norm_mul, norm_pow, Complex.norm_ofNat]] at h1
      nlinarith [norm_nonneg u]
    rw [← heq, norm_one] at hlt; linarith

private theorem hasDerivAt_kernelDen (z t : ℂ) :
    HasDerivAt (fun w : ℂ ↦ -1 + w - z ^ 2 * w ^ 3 - z * w ^ 2 + z ^ 3 * w ^ 4)
      ((1 - z * t) * (1 - z * t - 4 * z ^ 2 * t ^ 2)) t := by
  rw [show (fun w : ℂ ↦ -1 + w - z ^ 2 * w ^ 3 - z * w ^ 2 + z ^ 3 * w ^ 4) =
      fun w : ℂ ↦ (kernelDenomPoly z).eval w by ext w; rw [eval_kernelDenomPoly]; ring,
    ← eval_derivative_kernelDenomPoly]
  exact (kernelDenomPoly z).hasDerivAt t

/-- Differentiation identity for any linear factorization of the quartic denominator:
$z^3 (s_4 - s_1)(s_4 - s_2)(s_4 - s_3) = (1 - z s_4)(1 - z s_4 - 4 z^2 s_4^2)$. -/
theorem factored_denom_at_complexSmallRoot_eq {z s₁ s₂ s₃ : ℂ}
    (hfac : ∀ t : ℂ, -1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4 =
      z ^ 3 * (t - s₁) * (t - s₂) * (t - s₃) * (t - complexSmallRoot z)) :
    z ^ 3 * (complexSmallRoot z - s₁) * (complexSmallRoot z - s₂) * (complexSmallRoot z - s₃) =
      (1 - z * complexSmallRoot z) *
        (1 - z * complexSmallRoot z - 4 * z ^ 2 * complexSmallRoot z ^ 2) := by
  let s₄ : ℂ := complexSmallRoot z
  have hd_lhs := hasDerivAt_kernelDen z s₄
  let q : ℂ → ℂ := fun t ↦ z ^ 3 * (t - s₁) * (t - s₂) * (t - s₃)
  have hd_rhs : HasDerivAt (fun t : ℂ ↦ q t * (t - s₄)) (q s₄) s₄ := by
    simpa [sub_self, mul_zero, mul_one, zero_add] using
      (show DifferentiableAt ℂ q s₄ by dsimp only [q]; fun_prop).hasDerivAt.fun_mul
        ((hasDerivAt_id s₄).sub_const s₄)
  rw [funext hfac] at hd_lhs; exact hd_rhs.unique hd_lhs

/-- For $z \ne 0$ and $|z| < 1/32$, the quartic denominator factors over $\mathbb{C}$ into
$z^3 (t - s_1)(t - s_2)(t - s_3)(t - s_4(z))$ with $|s_1|, |s_2|, |s_3| > 2$. -/
theorem exists_largeRoots_kernelDenomPoly {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 32) :
    ∃ s₁ s₂ s₃ : ℂ, 2 < ‖s₁‖ ∧ 2 < ‖s₂‖ ∧ 2 < ‖s₃‖ ∧
      (∀ t : ℂ, -1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4 =
        z ^ 3 * (t - s₁) * (t - s₂) * (t - s₃) * (t - complexSmallRoot z)) ∧
      z ^ 3 * (complexSmallRoot z - s₁) * (complexSmallRoot z - s₂) * (complexSmallRoot z - s₃) =
        (1 - z * complexSmallRoot z) *
          (1 - z * complexSmallRoot z - 4 * z ^ 2 * complexSmallRoot z ^ 2) := by
  let s₄ : ℂ := complexSmallRoot z
  let Q₃ : Polynomial ℂ :=
    Polynomial.C (z ^ 3) * Polynomial.X ^ 3 +
      Polynomial.C (z ^ 3 * s₄ - z ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (z ^ 3 * s₄ ^ 2 - z ^ 2 * s₄ - z) * Polynomial.X +
      Polynomial.C (z ^ 3 * s₄ ^ 3 - z ^ 2 * s₄ ^ 2 - z * s₄ + 1)
  have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
  have hdeg : Q₃.natDegree = 3 := by dsimp only [Q₃]; compute_degree!
  have hlead : Q₃.leadingCoeff = z ^ 3 := by
    change Q₃.coeff Q₃.natDegree = z ^ 3; rw [hdeg]
    simp only [Q₃, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  have hsp : Q₃.Splits := IsAlgClosed.splits Q₃
  obtain ⟨s₁, s₂, s₃, hroots⟩ :=
    Multiset.card_eq_three.mp (hsp.natDegree_eq_card_roots.symm.trans hdeg)
  have hQ_eval : ∀ t : ℂ, Q₃.eval t = z ^ 3 * (t - s₁) * (t - s₂) * (t - s₃) := fun t ↦ by
    rw [hsp.eval_eq_prod_roots, hlead, hroots]; simp [mul_assoc]
  have hfac : ∀ t : ℂ, -1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4 =
      z ^ 3 * (t - s₁) * (t - s₂) * (t - s₃) * (t - s₄) := fun t ↦ by
    rw [← hQ_eval t]
    simp only [Q₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    dsimp only [s₄]; linear_combination complexSmallRoot_quartic_eq hz
  have hQs4_ne : Q₃.eval s₄ ≠ 0 := by
    rw [hQ_eval, factored_denom_at_complexSmallRoot_eq hfac]
    exact mul_ne_zero (deriv_kernelDenom_ne_zero hz).1 (deriv_kernelDenom_ne_zero hz).2
  have hlarge : ∀ s : ℂ, Q₃.eval s = 0 → 2 < ‖s‖ := fun s hs ↦ by
    have hP : (kernelDenomPoly z).eval s = 0 := by
      rw [eval_kernelDenomPoly]
      have hf := hfac s; rw [← hQ_eval s, hs, zero_mul] at hf; linear_combination hf
    exact two_lt_norm_of_eval_kernelDenomPoly_eq_zero hz hP fun h ↦
      hQs4_ne (by dsimp only [s₄]; rwa [← h])
  exact ⟨s₁, s₂, s₃, hlarge s₁ (by rw [hQ_eval]; simp), hlarge s₂ (by rw [hQ_eval]; simp),
    hlarge s₃ (by rw [hQ_eval]; simp), hfac, factored_denom_at_complexSmallRoot_eq hfac⟩

/-- Residue formula: for $|z| < 1/32$, $g(z)$ equals the complex residue at $t = s_4(z)$ of the
substituted rational kernel $F(z t, t^{-1}) t^{-1}$. -/
theorem complexGeneratingG_eq_residue {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    complexGeneratingG z =
      TauCeti.Contour.residue
        (fun t ↦ ((1 + t * z) * (1 - t * z) ^ 2) /
          (-1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4))
        (complexSmallRoot z) := by
  let num : ℂ → ℂ := fun t ↦ (1 + t * z) * (1 - t * z) ^ 2
  let den : ℂ → ℂ := fun t ↦ -1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4
  let kern : ℂ → ℂ := fun t ↦ num t / den t
  have hnum_an : ∀ t : ℂ, AnalyticAt ℂ num t := fun _ ↦ by dsimp only [num]; fun_prop
  have hden_an : ∀ t : ℂ, AnalyticAt ℂ den t := fun _ ↦ by dsimp only [den]; fun_prop
  have hmero : MeromorphicOn kern (Metric.closedBall 0 2) := fun t _ ↦
    (hnum_an t).meromorphicAt.div (hden_an t).meromorphicAt
  have hS_sub : (({complexSmallRoot z} : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 2 := by
    simp [complexSmallRoot_mem_ball_two hz]
  have hsupp : ∀ t ∈ Metric.closedBall (0 : ℂ) 2,
      meromorphicOrderAt kern t < 0 → t ∈ ({complexSmallRoot z} : Finset ℂ) := by
    intro t ht hord; rw [Finset.mem_singleton]; by_contra hne
    have hden_ne : den t ≠ 0 := fun h0 ↦ by
      have hP : (kernelDenomPoly z).eval t = 0 := by
        rw [eval_kernelDenomPoly]; linear_combination h0
      have hgt := two_lt_norm_of_eval_kernelDenomPoly_eq_zero hz hP hne
      have hle : ‖t‖ ≤ 2 := by simpa using ht
      linarith
    exact not_le.mpr hord ((hnum_an t).div (hden_an t) hden_ne).meromorphicOrderAt_nonneg
  have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    (by norm_num : (0 : ℝ) < 2) ({complexSmallRoot z} : Finset ℂ) hmero hS_sub hsupp
  simp only [Finset.sum_singleton] at hres
  rw [complexGeneratingG_eq_circleIntegral hz]
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral kern 0 2 = _
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [hres, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

private theorem residue_kernel_eq_quotient {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    TauCeti.Contour.residue
      (fun t ↦ ((1 + t * z) * (1 - t * z) ^ 2) /
        (-1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4))
      (complexSmallRoot z) =
    ((1 + complexSmallRoot z * z) * (1 - complexSmallRoot z * z) ^ 2) /
      ((1 - z * complexSmallRoot z) *
        (1 - z * complexSmallRoot z - 4 * z ^ 2 * complexSmallRoot z ^ 2)) := by
  let s₄ : ℂ := complexSmallRoot z
  let num : ℂ → ℂ := fun t ↦ (1 + t * z) * (1 - t * z) ^ 2
  let den : ℂ → ℂ := fun t ↦ -1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4
  have hnum_an : AnalyticAt ℂ num s₄ := by dsimp only [num]; fun_prop
  have hden_an : AnalyticAt ℂ den s₄ := by dsimp only [den]; fun_prop
  have hden0 : den s₄ = 0 := by
    dsimp only [den, s₄]; linear_combination complexSmallRoot_quartic_eq hz
  have hden_deriv : deriv den s₄ = (1 - z * s₄) * (1 - z * s₄ - 4 * z ^ 2 * s₄ ^ 2) :=
    (hasDerivAt_kernelDen z s₄).deriv
  have hderiv_ne : deriv den s₄ ≠ 0 := by
    rw [hden_deriv]
    exact mul_ne_zero (deriv_kernelDenom_ne_zero hz).1 (deriv_kernelDenom_ne_zero hz).2
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hnum_an hden_an hden0 hderiv_ne,
    hden_deriv]

/-- Simple-pole evaluation of `complexGeneratingG z` in terms of any linear factorization
$z^3 (t - s_1)(t - s_2)(t - s_3)(t - s_4(z))$ of the quartic denominator. -/
theorem complexGeneratingG_eq_factored_eval {z s₁ s₂ s₃ : ℂ} (hz : ‖z‖ < 1 / 32)
    (hfac : ∀ t : ℂ, -1 + t - z ^ 2 * t ^ 3 - z * t ^ 2 + z ^ 3 * t ^ 4 =
      z ^ 3 * (t - s₁) * (t - s₂) * (t - s₃) * (t - complexSmallRoot z)) :
    complexGeneratingG z =
      ((1 + complexSmallRoot z * z) * (1 - complexSmallRoot z * z) ^ 2) /
        (z ^ 3 * (complexSmallRoot z - s₁) * (complexSmallRoot z - s₂) *
          (complexSmallRoot z - s₃)) := by
  rw [complexGeneratingG_eq_residue hz, residue_kernel_eq_quotient hz,
    factored_denom_at_complexSmallRoot_eq hfac]

/-- Complex-analytic rational formula
$g(z) = \frac{1 - s_4(z)^2 z^2}{1 - z s_4(z) - 4 z^2 s_4(z)^2}$ for $|z| < 1/32$. -/
theorem complexGeneratingG_eq_div_complexSmallRoot {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    complexGeneratingG z =
      (1 - complexSmallRoot z ^ 2 * z ^ 2) /
        (1 - z * complexSmallRoot z - 4 * z ^ 2 * complexSmallRoot z ^ 2) := by
  rw [complexGeneratingG_eq_residue hz, residue_kernel_eq_quotient hz]
  obtain ⟨h1, h2⟩ := deriv_kernelDenom_ne_zero hz
  have h1' : 1 - complexSmallRoot z * z ≠ 0 := by rw [mul_comm]; exact h1
  field_simp [h1, h1', h2]; ring

end Papers.arxiv_2605_21255
