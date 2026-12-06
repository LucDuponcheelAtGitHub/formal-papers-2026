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
public import Papers.arxiv_2605_21255.Defs

/-!
# Algebraic Equation and Holonomic Recurrence for OEIS Sequence A348410

This module establishes the polynomial reduction in the small formal root $s_4(z)$, the quartic
algebraic equation satisfied by the ordinary generating series $g(z) = \sum_{n \ge 0} a_n z^n$ of
OEIS sequence A348410, and the order-$4$ holonomic recurrence for its coefficients $a_m$ derived
in Helmut Prodinger's note (`arXiv:2605.21255`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_21255.smallRootPolyNumer`, `Papers.arxiv_2605_21255.algebraicDenom`,
  `Papers.arxiv_2605_21255.smallRootPolyNumer_mul_eq_algebraicDenom_mul`,
  `Papers.arxiv_2605_21255.algebraicDenom_mul_a348410Series`,
  `Papers.arxiv_2605_21255.a348410Series_eq_poly_smallRootSeries_div`,
  `Papers.arxiv_2605_21255.eq_smallRootPolyNumer_div`:
  degree-$3$ polynomial reduction of $g(z)$ in $s_4(z)$ over $256 z^2 + 107 z - 32$.
- `Papers.arxiv_2605_21255.a348410Quartic`,
  `Papers.arxiv_2605_21255.a348410Series_quartic_eq`,
  `Papers.arxiv_2605_21255.a348410Quartic_eq_zero_of_param`,
  `Papers.arxiv_2605_21255.eq_a348410Series_iff_quartic`,
  `Papers.arxiv_2605_21255.existsUnique_a348410Series_quartic`:
  quartic algebraic equation for $g(z)$ and formal power series uniqueness under $g(0) = 1$.
- `Papers.arxiv_2605_21255.a348410DiffOp`,
  `Papers.arxiv_2605_21255.a348410DiffOp_a348410Series`,
  `Papers.arxiv_2605_21255.a348410RecurrenceLhs`,
  `Papers.arxiv_2605_21255.a348410RecurrenceLhs_eq_ite`,
  `Papers.arxiv_2605_21255.a348410_holonomic_recurrence`:
  inhomogeneous order-$3$ linear differential equation for $g(z)$ and order-$4$ holonomic
  recurrence for $a_m$.

## Source correspondence

Compiled source `A348410.tex` (`arXiv:2605.21255`):
- Lines 168–171 (degree-$3$ polynomial reduction of $g(z)$ in $s_4(z)$):
  `smallRootPolyNumer`, `algebraicDenom`, `smallRootPolyNumer_mul_eq_algebraicDenom_mul`,
  `algebraicDenom_X_mul_a348410Series`, `algebraicDenom_mul_a348410Series`,
  `a348410Series_eq_poly_smallRootSeries_div`, `eq_smallRootPolyNumer_div`.
- Lines 172–175 (quartic algebraic equation for $g(z)$):
  `a348410Quartic`, `a348410Quartic_a348410Series`, `a348410Series_quartic_eq`,
  `a348410Quartic_eq_zero_of_param`, `eq_a348410Series_iff_quartic`,
  `existsUnique_a348410Series_quartic`.
- Lines 176–180 (order-$4$ holonomic recurrence for $a_m$):
  `a348410DiffOp`, `a348410DiffOp_a348410Series`, `a348410RecurrenceLhs`,
  `coeff_add_two_a348410DiffOp_a348410Series`, `a348410RecurrenceLhs_eq_ite`,
  `a348410RecurrenceLhs_zero`, `a348410RecurrenceLhs_zero_ne_zero`,
  `a348410RecurrenceLhs_succ`, `a348410_holonomic_recurrence`.

## Formalization notes

In lines 176–180 of `A348410.tex` (`arXiv:2605.21255`), the
displayed order-$4$ holonomic recurrence is written without an explicit lower bound on the index
$m$. Because the inhomogeneous order-$3$ differential relation for $g(z)$ has right-hand side
$-38400 + 47040 z + 2010 z^2$ of degree $2$, extracting $[z^{m+2}]$ yields `2010 ≠ 0` at $m = 0$
(`a348410RecurrenceLhs_zero`, `a348410RecurrenceLhs_zero_ne_zero`) and `0` for every $m \ge 1$
(`a348410_holonomic_recurrence`). See `## Formalization Notes` in
`Papers/arxiv_2605_21255/README.md`.
-/

public section

namespace Papers.arxiv_2605_21255

open PowerSeries

/-! ### Internal parameter-series helpers -/

private theorem X_eq_poly_mul_smallRootSeries (R : Type*) [CommRing R] :
    (X : R⟦X⟧) =
      X * smallRootSeries R - (X * smallRootSeries R) ^ 2 -
        (X * smallRootSeries R) ^ 3 + (X * smallRootSeries R) ^ 4 := by
  linear_combination -X * smallRootSeries_quartic_eq R

private theorem denom_mul_a348410Series_eq (R : Type*) [CommRing R] :
    (1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2) * a348410Series R =
      1 - X ^ 2 * smallRootSeries R ^ 2 := by
  let φ : R⟦X⟧ := baseFactor R
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simp [φ]
  let T : R⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
  have hTs : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries φ hφ
  have hdiag : PowerSeries.lagrangeDiagonal φ = a348410Series R := by
    ext n
    rw [PowerSeries.coeff_lagrangeDiagonal, coeff_a348410Series, cast_a348410]
  have hT_eq : T = X * smallRootSeries R := (X_mul_smallRootSeries R).symm
  have hsubst_φ : φ.subst T = smallRootSeries R := (smallRootSeries_def R).symm
  have hparam : PowerSeries.lagrangeParam φ hφ = X - X ^ 2 - X ^ 3 + X ^ 4 := by
    have hunit : IsUnit φ := PowerSeries.isUnit_iff_constantCoeff.mpr hφ
    refine hunit.mul_right_cancel ?_
    rw [PowerSeries.lagrangeParam_mul_self]
    have hbf := one_sub_X_sub_X_sq_add_X_cube_mul_baseFactor R
    change (1 - X - X ^ 2 + X ^ 3 : R⟦X⟧) * φ = 1 at hbf
    symm
    calc
      (X - X ^ 2 - X ^ 3 + X ^ 4 : R⟦X⟧) * φ
        = X * ((1 - X - X ^ 2 + X ^ 3) * φ) := by ring
      _ = X := by rw [hbf, mul_one]
  have hdparam : d⁄dX (PowerSeries.lagrangeParam φ hφ) =
      (1 - X) * (1 - X - 4 * X ^ 2) := by
    rw [hparam]
    simp only [map_add, map_sub, PowerSeries.derivative_X, PowerSeries.derivative_pow,
      Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hsubst_dparam :
      (d⁄dX (PowerSeries.lagrangeParam φ hφ)).subst T =
        (1 - X * smallRootSeries R) *
          (1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2) := by
    rw [hdparam, ← PowerSeries.coe_substAlgHom hTs]
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.substAlgHom_X, hT_eq]
    ring
  have hhk := PowerSeries.lagrangeDiagonal_mul_subst_mul_derivative_lagrangeParam_eq_one φ hφ
  rw [hdiag, hsubst_φ, hsubst_dparam] at hhk
  have hs4 := mul_smallRootSeries_eq_one R
  linear_combination
    (1 - X ^ 2 * smallRootSeries R ^ 2) * hhk -
      ((1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2) * a348410Series R) * hs4

/-! ### 1. Degree-3 polynomial reduction of $g(z)$ in $s_4(z)$ -/

/-- The numerator expression
$-(40 z^3 s^3 + 16 z^4 s^3 + 28 z^3 s^2 - 32 z^2 s^2 - 40 z s - 67 z^2 s + 32 - 35 z - 64 z^2)$
in the degree-$3$ polynomial reduction of $g(z)$ in terms of the small root $s = s_4(z)$. -/
def smallRootPolyNumer {R : Type*} [CommRing R] (z s : R) : R :=
  -(40 * z ^ 3 * s ^ 3 + 16 * z ^ 4 * s ^ 3 + 28 * z ^ 3 * s ^ 2 -
    32 * z ^ 2 * s ^ 2 - 40 * z * s - 67 * z ^ 2 * s + 32 - 35 * z - 64 * z ^ 2)

/-- Explicit unfolding formula for `smallRootPolyNumer`. -/
theorem smallRootPolyNumer_def {R : Type*} [CommRing R] (z s : R) :
    smallRootPolyNumer z s =
      -(40 * z ^ 3 * s ^ 3 + 16 * z ^ 4 * s ^ 3 + 28 * z ^ 3 * s ^ 2 -
        32 * z ^ 2 * s ^ 2 - 40 * z * s - 67 * z ^ 2 * s + 32 - 35 * z - 64 * z ^ 2) := by rfl

/-- Evaluating `smallRootPolyNumer` at $z = 0$ yields $-32$. -/
@[simp, grind =]
theorem smallRootPolyNumer_zero_left {R : Type*} [CommRing R] (s : R) :
    smallRootPolyNumer 0 s = -32 := by rw [smallRootPolyNumer_def]; ring

/-- The quadratic denominator $256 z^2 + 107 z - 32$ appearing in the polynomial reduction and
quartic algebraic equation of $g(z)$. -/
def algebraicDenom {R : Type*} [CommRing R] (z : R) : R :=
  256 * z ^ 2 + 107 * z - 32

/-- Explicit unfolding formula for `algebraicDenom`. -/
theorem algebraicDenom_def {R : Type*} [CommRing R] (z : R) :
    algebraicDenom z = 256 * z ^ 2 + 107 * z - 32 := by rfl

/-- Evaluating `algebraicDenom` at $z = 0$ yields $-32$. -/
@[simp, grind =]
theorem algebraicDenom_zero {R : Type*} [CommRing R] :
    algebraicDenom (0 : R) = -32 := by rw [algebraicDenom_def]; ring

/-- Division-free polynomial reduction identity modulo the quartic root relation
$-1 + s - z s^2 - z^2 s^3 + z^3 s^4 = 0$. -/
theorem smallRootPolyNumer_mul_eq_algebraicDenom_mul {R : Type*} [CommRing R] {z s : R}
    (hs : -1 + s - z * s ^ 2 - z ^ 2 * s ^ 3 + z ^ 3 * s ^ 4 = 0) :
    smallRootPolyNumer z s * (1 - z * s - 4 * z ^ 2 * s ^ 2) =
      algebraicDenom z * (1 - s ^ 2 * z ^ 2) := by
  rw [smallRootPolyNumer_def, algebraicDenom_def]
  linear_combination (64 * z ^ 3 * s + 160 * z ^ 2 * s + 192 * z ^ 2 + 72 * z) * hs

/-- Compact formal power series polynomial reduction
`algebraicDenom X * a348410Series R = smallRootPolyNumer X (smallRootSeries R)` over any
commutative ring $R$. -/
theorem algebraicDenom_X_mul_a348410Series (R : Type*) [CommRing R] :
    algebraicDenom (X : R⟦X⟧) * a348410Series R =
      smallRootPolyNumer X (smallRootSeries R) := by
  let B : R⟦X⟧ := 1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2
  have hB : IsUnit B := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [B, pow_two])
  refine hB.mul_right_cancel ?_
  calc
    algebraicDenom (X : R⟦X⟧) * a348410Series R * B
      = algebraicDenom (X : R⟦X⟧) * (B * a348410Series R) := by ring
    _ = algebraicDenom (X : R⟦X⟧) * (1 - smallRootSeries R ^ 2 * X ^ 2) := by
        rw [denom_mul_a348410Series_eq R]; ring
    _ = smallRootPolyNumer X (smallRootSeries R) * B :=
        (smallRootPolyNumer_mul_eq_algebraicDenom_mul (smallRootSeries_quartic_eq R)).symm

/-- Division-free degree-$3$ polynomial representation of $g(X)$ in terms of `smallRootSeries R`
over any commutative ring $R$. -/
theorem algebraicDenom_mul_a348410Series (R : Type*) [CommRing R] :
    (256 * X ^ 2 + 107 * X - 32) * a348410Series R =
      -(40 * X ^ 3 * smallRootSeries R ^ 3 + 16 * X ^ 4 * smallRootSeries R ^ 3 +
        28 * X ^ 3 * smallRootSeries R ^ 2 - 32 * X ^ 2 * smallRootSeries R ^ 2 -
        40 * X * smallRootSeries R - 67 * X ^ 2 * smallRootSeries R +
        32 - 35 * X - 64 * X ^ 2) := by
  rw [← algebraicDenom_def, ← smallRootPolyNumer_def]; exact algebraicDenom_X_mul_a348410Series R

/-- Over any field $K$ of characteristic zero, the generating series `a348410Series K` is given by
the degree-$3$ polynomial expression in `smallRootSeries K` divided by $256 X^2 + 107 X - 32$. -/
theorem a348410Series_eq_poly_smallRootSeries_div (K : Type*) [Field K] [CharZero K] :
    a348410Series K =
      -(40 * X ^ 3 * smallRootSeries K ^ 3 + 16 * X ^ 4 * smallRootSeries K ^ 3 +
        28 * X ^ 3 * smallRootSeries K ^ 2 - 32 * X ^ 2 * smallRootSeries K ^ 2 -
        40 * X * smallRootSeries K - 67 * X ^ 2 * smallRootSeries K +
        32 - 35 * X - 64 * X ^ 2) * (256 * X ^ 2 + 107 * X - 32)⁻¹ := by
  have hconst : PowerSeries.constantCoeff (256 * X ^ 2 + 107 * X - 32 : K⟦X⟧) ≠ 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, map_ofNat]
    norm_num
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact algebraicDenom_mul_a348410Series K

/-- Pointwise polynomial reduction over any field $K$: whenever $(z, s)$ satisfies the quartic
root equation $-1 + s - z s^2 - z^2 s^3 + z^3 s^4 = 0$ with nonzero denominators
$1 - z s - 4 z^2 s^2 \ne 0$ and $256 z^2 + 107 z - 32 \ne 0$, the rational value
$g = \frac{1 - s^2 z^2}{1 - z s - 4 z^2 s^2}$ equals
`smallRootPolyNumer z s / algebraicDenom z`. -/
theorem eq_smallRootPolyNumer_div {K : Type*} [Field K] {z s g : K}
    (hs : -1 + s - z * s ^ 2 - z ^ 2 * s ^ 3 + z ^ 3 * s ^ 4 = 0)
    (hB : 1 - z * s - 4 * z ^ 2 * s ^ 2 ≠ 0)
    (hD : 256 * z ^ 2 + 107 * z - 32 ≠ 0)
    (hg : g = (1 - s ^ 2 * z ^ 2) / (1 - z * s - 4 * z ^ 2 * s ^ 2)) :
    g = smallRootPolyNumer z s / algebraicDenom z := by
  have hDA : algebraicDenom z ≠ 0 := by rwa [algebraicDenom_def]
  rw [eq_div_iff hDA, mul_comm]
  refine mul_right_cancel₀ hB ?_
  have hgB : (1 - z * s - 4 * z ^ 2 * s ^ 2) * g = 1 - s ^ 2 * z ^ 2 := by
    rw [hg, mul_div_cancel₀ _ hB]
  calc
    algebraicDenom z * g * (1 - z * s - 4 * z ^ 2 * s ^ 2)
      = algebraicDenom z * ((1 - z * s - 4 * z ^ 2 * s ^ 2) * g) := by ring
    _ = algebraicDenom z * (1 - s ^ 2 * z ^ 2) := by rw [hgB]
    _ = smallRootPolyNumer z s * (1 - z * s - 4 * z ^ 2 * s ^ 2) :=
        (smallRootPolyNumer_mul_eq_algebraicDenom_mul hs).symm

/-! ### 2. Quartic algebraic equation for $g(z)$ -/

/-- The quartic algebraic polynomial expression
$(256 z^2 + 107 z - 32) g^4 + (-256 z^2 - 107 z + 32) g^3 + 12 z (8 z + 3) g^2
- 4 z (4 z + 1) g + z^2$ annihilating the generating function $g(z)$ of A348410. -/
def a348410Quartic {R : Type*} [CommRing R] (z g : R) : R :=
  (256 * z ^ 2 + 107 * z - 32) * g ^ 4 + (-256 * z ^ 2 - 107 * z + 32) * g ^ 3 +
    12 * z * (8 * z + 3) * g ^ 2 - 4 * z * (4 * z + 1) * g + z ^ 2

/-- Explicit unfolding formula for `a348410Quartic`. -/
theorem a348410Quartic_def {R : Type*} [CommRing R] (z g : R) :
    a348410Quartic z g =
      (256 * z ^ 2 + 107 * z - 32) * g ^ 4 + (-256 * z ^ 2 - 107 * z + 32) * g ^ 3 +
        12 * z * (8 * z + 3) * g ^ 2 - 4 * z * (4 * z + 1) * g + z ^ 2 := by rfl

/-- Evaluating `a348410Quartic` at $z = 0$ yields $-32 g^4 + 32 g^3$. -/
@[simp, grind =]
theorem a348410Quartic_zero_left {R : Type*} [CommRing R] (g : R) :
    a348410Quartic 0 g = -32 * g ^ 4 + 32 * g ^ 3 := by rw [a348410Quartic_def]; ring

private theorem pow_four_mul_a348410Quartic_eq_zero {R : Type*} [CommRing R] {z s g : R}
    (hs : -1 + s - z * s ^ 2 - z ^ 2 * s ^ 3 + z ^ 3 * s ^ 4 = 0)
    (hg : (1 - z * s - 4 * z ^ 2 * s ^ 2) * g = 1 - s ^ 2 * z ^ 2) :
    (1 - z * s - 4 * z ^ 2 * s ^ 2) ^ 4 * a348410Quartic z g = 0 := by
  let u : R := z * s
  let B : R := 1 - u - 4 * u ^ 2
  have hz : z = u - u ^ 2 - u ^ 3 + u ^ 4 := by dsimp only [u]; linear_combination -z * hs
  have hBg : B * g = 1 - u ^ 2 := by dsimp only [B, u]; linear_combination hg
  have hBg2 : B ^ 2 * g ^ 2 = (1 - u ^ 2) ^ 2 := by rw [← mul_pow, hBg]
  have hBg3 : B ^ 3 * g ^ 3 = (1 - u ^ 2) ^ 3 := by rw [← mul_pow, hBg]
  have hBg4 : B ^ 4 * g ^ 4 = (1 - u ^ 2) ^ 4 := by rw [← mul_pow, hBg]
  have hB_eq : 1 - z * s - 4 * z ^ 2 * s ^ 2 = B := by dsimp only [B, u]; ring
  have hexpand : B ^ 4 * a348410Quartic z g =
      (256 * z ^ 2 + 107 * z - 32) * (B ^ 4 * g ^ 4) +
        (-256 * z ^ 2 - 107 * z + 32) * B * (B ^ 3 * g ^ 3) +
        12 * z * (8 * z + 3) * B ^ 2 * (B ^ 2 * g ^ 2) -
        4 * z * (4 * z + 1) * B ^ 3 * (B * g) + z ^ 2 * B ^ 4 := by
    rw [a348410Quartic_def]; ring
  rw [hB_eq, hexpand, hBg4, hBg3, hBg2, hBg, hz]
  dsimp only [B]; ring

/-- Over any commutative ring $R$, `a348410Series R` satisfies
`a348410Quartic X (a348410Series R) = 0` in $R\llbracket X \rrbracket$. -/
theorem a348410Quartic_a348410Series (R : Type*) [CommRing R] :
    a348410Quartic X (a348410Series R) = 0 := by
  let B : R⟦X⟧ := 1 - X * smallRootSeries R - 4 * X ^ 2 * smallRootSeries R ^ 2
  have hB : IsUnit (B ^ 4) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [B, pow_two])).pow 4
  refine hB.mul_left_cancel ?_
  rw [mul_zero]
  refine pow_four_mul_a348410Quartic_eq_zero (smallRootSeries_quartic_eq R) ?_
  linear_combination denom_mul_a348410Series_eq R

/-- Quartic algebraic equation satisfied by the ordinary generating series `a348410Series R` in
$R\llbracket X \rrbracket$ over any commutative ring $R$. -/
theorem a348410Series_quartic_eq (R : Type*) [CommRing R] :
    (256 * X ^ 2 + 107 * X - 32) * a348410Series R ^ 4 +
      (-256 * X ^ 2 - 107 * X + 32) * a348410Series R ^ 3 +
      12 * X * (8 * X + 3) * a348410Series R ^ 2 -
      4 * X * (4 * X + 1) * a348410Series R + X ^ 2 = 0 := by
  rw [← a348410Quartic_def]
  exact a348410Quartic_a348410Series R

/-- Pointwise quartic algebraic equation over any field $K$: whenever $(z, s)$ satisfies
$-1 + s - z s^2 - z^2 s^3 + z^3 s^4 = 0$ with $1 - z s - 4 z^2 s^2 \ne 0$ and
$g = \frac{1 - s^2 z^2}{1 - z s - 4 z^2 s^2}$, one has `a348410Quartic z g = 0`. -/
theorem a348410Quartic_eq_zero_of_param {K : Type*} [Field K] {z s g : K}
    (hs : -1 + s - z * s ^ 2 - z ^ 2 * s ^ 3 + z ^ 3 * s ^ 4 = 0)
    (hB : 1 - z * s - 4 * z ^ 2 * s ^ 2 ≠ 0)
    (hg : g = (1 - s ^ 2 * z ^ 2) / (1 - z * s - 4 * z ^ 2 * s ^ 2)) :
    a348410Quartic z g = 0 := by
  have hgB : (1 - z * s - 4 * z ^ 2 * s ^ 2) * g = 1 - s ^ 2 * z ^ 2 := by
    rw [hg, mul_div_cancel₀ _ hB]
  have h0 := pow_four_mul_a348410Quartic_eq_zero hs hgB
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 4 hB)

private def a348410QuarticDiffFactor {R : Type*} [CommRing R] (z f g : R) : R :=
  (256 * z ^ 2 + 107 * z - 32) * (f ^ 3 + f ^ 2 * g + f * g ^ 2 + g ^ 3) +
    (-256 * z ^ 2 - 107 * z + 32) * (f ^ 2 + f * g + g ^ 2) +
    12 * z * (8 * z + 3) * (f + g) - 4 * z * (4 * z + 1)

private theorem a348410Quartic_sub_eq_mul {R : Type*} [CommRing R] (z f g : R) :
    a348410Quartic z f - a348410Quartic z g =
      (f - g) * a348410QuarticDiffFactor z f g := by
  rw [a348410Quartic_def, a348410Quartic_def, a348410QuarticDiffFactor]
  ring

private theorem eq_zero_of_mul_eq_zero_of_constantCoeff_ne_zero {R : Type*} [CommRing R]
    [NoZeroDivisors R] {d H : R⟦X⟧} (hdH : d * H = 0)
    (hH0 : PowerSeries.constantCoeff H ≠ 0) : d = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : PowerSeries.coeff n (d * H) = 0 := by rw [hdH, map_zero]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at hn
    have hsum0 :
        (∑ k ∈ Finset.range n, PowerSeries.coeff k d * PowerSeries.coeff (n - k) H) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [ih k (Finset.mem_range.mp hk), zero_mul]
    rw [hsum0, zero_add, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hn
    exact (mul_eq_zero.mp hn).resolve_right hH0

/-- Uniqueness characterization of `a348410Series R` via the quartic algebraic equation: over any
characteristic-zero commutative ring $R$ without zero divisors (including $\mathbb{Z}$ and every
characteristic-zero field), a formal power series $f \in R\llbracket X \rrbracket$ satisfies
$f(0) = 1$ and `a348410Quartic X f = 0` if and only if $f = \mathrm{a348410Series}_R$. -/
theorem eq_a348410Series_iff_quartic {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]
    {f : R⟦X⟧} :
    f = a348410Series R ↔
      PowerSeries.constantCoeff f = 1 ∧ a348410Quartic X f = 0 := by
  constructor
  · rintro rfl
    exact ⟨constantCoeff_a348410Series R, a348410Quartic_a348410Series R⟩
  · rintro ⟨hf0, hfq⟩
    have hsub : (f - a348410Series R) *
        a348410QuarticDiffFactor X f (a348410Series R) = 0 := by
      rw [← a348410Quartic_sub_eq_mul, hfq, a348410Quartic_a348410Series R, sub_self]
    have hH0 : PowerSeries.constantCoeff
        (a348410QuarticDiffFactor X f (a348410Series R)) ≠ 0 := by
      simp only [a348410QuarticDiffFactor, map_sub, map_add, map_mul, map_pow, map_neg,
        map_ofNat, PowerSeries.constantCoeff_X, hf0, constantCoeff_a348410Series]
      norm_num
    exact sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_constantCoeff_ne_zero hsub hH0)

/-- Over any characteristic-zero commutative ring $R$ without zero divisors, `a348410Series R` is
the unique formal power series $f \in R\llbracket X \rrbracket$ with constant coefficient $1$
satisfying `a348410Quartic X f = 0`. -/
theorem existsUnique_a348410Series_quartic (R : Type*) [CommRing R] [NoZeroDivisors R]
    [CharZero R] :
    ∃! f : R⟦X⟧, PowerSeries.constantCoeff f = 1 ∧ a348410Quartic X f = 0 :=
  ⟨a348410Series R, ⟨constantCoeff_a348410Series R, a348410Quartic_a348410Series R⟩,
    fun _ h ↦ eq_a348410Series_iff_quartic.mpr h⟩

/-! ### 3. Order-3 linear differential equation and order-4 holonomic recurrence -/

/-- The order-$3$ linear differential operator on $R\llbracket X \rrbracket$ associated with the
quartic algebraic equation of `a348410Series R`. -/
noncomputable def a348410DiffOp {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  120 * (67 * X ^ 2 + 1568 * X - 1280) * f +
    30 * (9112 * X ^ 3 + 90715 * X ^ 2 - 27808 * X - 3328) * d⁄dX f +
    6 * (64320 * X ^ 4 + 485975 * X ^ 3 - 15282 * X ^ 2 - 37344 * X + 3584) *
      d⁄dX (d⁄dX f) +
    X * (256 * X ^ 2 + 107 * X - 32) * (335 * X ^ 2 + 2020 * X - 448) *
      d⁄dX (d⁄dX (d⁄dX f))

/-- Explicit unfolding formula for `a348410DiffOp`. -/
theorem a348410DiffOp_def {R : Type*} [CommRing R] (f : R⟦X⟧) :
    a348410DiffOp f =
      120 * (67 * X ^ 2 + 1568 * X - 1280) * f +
        30 * (9112 * X ^ 3 + 90715 * X ^ 2 - 27808 * X - 3328) * d⁄dX f +
        6 * (64320 * X ^ 4 + 485975 * X ^ 3 - 15282 * X ^ 2 - 37344 * X + 3584) *
          d⁄dX (d⁄dX f) +
        X * (256 * X ^ 2 + 107 * X - 32) * (335 * X ^ 2 + 2020 * X - 448) *
          d⁄dX (d⁄dX (d⁄dX f)) := by
  rfl

private theorem derivative_mul_eq {R : Type*} [CommRing R] (p q : R⟦X⟧) :
    d⁄dX (p * q) = p * d⁄dX q + q * d⁄dX p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem derivative_C_mul_eq {R : Type*} [CommRing R] (c : R) (p : R⟦X⟧) :
    d⁄dX (PowerSeries.C c * p) = PowerSeries.C c * d⁄dX p := by
  rw [derivative_mul_eq, PowerSeries.derivative_C, mul_zero, add_zero]

private theorem deriv_step1 {S : Type*} [CommRing S] {u g₀ g₁ du : S}
    (hd : (1 - u - 4 * u ^ 2) * g₁ + g₀ * ((-1 - 8 * u) * du) = -(2 * u * du))
    (hN0 : (1 - u - 4 * u ^ 2) * g₀ = 1 - u ^ 2)
    (hdu : (1 - u) * (1 - u - 4 * u ^ 2) * du = 1) :
    (1 - u) * (1 - u - 4 * u ^ 2) ^ 3 * g₁ = 1 + 6 * u + u ^ 2 := by
  let A : S := 1 - u
  let B : S := 1 - u - 4 * u ^ 2
  linear_combination
    A * B ^ 2 * hd - (-1 - 8 * u) * A * B * du * hN0 -
      ((-1 - 8 * u) * (1 - u ^ 2) + 2 * u * B) * hdu

private theorem deriv_step2 {S : Type*} [CommRing S] {u g₁ g₂ du : S}
    (hd : (1 - u) * (1 - u - 4 * u ^ 2) ^ 3 * g₂ +
        g₁ * ((1 - u - 4 * u ^ 2) ^ 2 * (28 * u ^ 2 - 20 * u - 4) * du) =
      (6 + 2 * u) * du)
    (hN1 : (1 - u) * (1 - u - 4 * u ^ 2) ^ 3 * g₁ = 1 + 6 * u + u ^ 2)
    (hdu : (1 - u) * (1 - u - 4 * u ^ 2) * du = 1) :
    (1 - u) ^ 3 * (1 - u - 4 * u ^ 2) ^ 5 * g₂ =
      10 + 34 * u + 74 * u ^ 2 - 130 * u ^ 3 - 20 * u ^ 4 := by
  let A : S := 1 - u
  let B : S := 1 - u - 4 * u ^ 2
  linear_combination
    A ^ 2 * B ^ 2 * hd - (28 * u ^ 2 - 20 * u - 4) * A * B * du * hN1 -
      ((28 * u ^ 2 - 20 * u - 4) * (1 + 6 * u + u ^ 2) - A * B * (6 + 2 * u)) * hdu

private theorem deriv_step3 {S : Type*} [CommRing S] {u g₂ g₃ du : S}
    (hd : (1 - u) ^ 3 * (1 - u - 4 * u ^ 2) ^ 5 * g₃ +
        g₂ * ((1 - u) ^ 2 * (1 - u - 4 * u ^ 2) ^ 4 * (52 * u ^ 2 - 32 * u - 8) * du) =
      (34 + 148 * u - 390 * u ^ 2 - 80 * u ^ 3) * du)
    (hN2 : (1 - u) ^ 3 * (1 - u - 4 * u ^ 2) ^ 5 * g₂ =
      10 + 34 * u + 74 * u ^ 2 - 130 * u ^ 3 - 20 * u ^ 4)
    (hdu : (1 - u) * (1 - u - 4 * u ^ 2) * du = 1) :
    (1 - u) ^ 5 * (1 - u - 4 * u ^ 2) ^ 7 * g₃ =
      114 + 672 * u + 372 * u ^ 2 - 48 * u ^ 3 - 6246 * u ^ 4 +
        4800 * u ^ 5 + 720 * u ^ 6 := by
  let A : S := 1 - u
  let B : S := 1 - u - 4 * u ^ 2
  linear_combination
    A ^ 2 * B ^ 2 * hd - (52 * u ^ 2 - 32 * u - 8) * A * B * du * hN2 -
      ((52 * u ^ 2 - 32 * u - 8) *
          (10 + 34 * u + 74 * u ^ 2 - 130 * u ^ 3 - 20 * u ^ 4) -
        A * B * (34 + 148 * u - 390 * u ^ 2 - 80 * u ^ 3)) * hdu

private theorem ode_cleared_poly_identity {S : Type*} [CommRing S] {u x g₀ g₁ g₂ g₃ : S}
    (hx : x = u - u ^ 2 - u ^ 3 + u ^ 4)
    (h0 : (1 - u - 4 * u ^ 2) * g₀ = 1 - u ^ 2)
    (h1 : (1 - u) * (1 - u - 4 * u ^ 2) ^ 3 * g₁ = 1 + 6 * u + u ^ 2)
    (h2 : (1 - u) ^ 3 * (1 - u - 4 * u ^ 2) ^ 5 * g₂ =
      10 + 34 * u + 74 * u ^ 2 - 130 * u ^ 3 - 20 * u ^ 4)
    (h3 : (1 - u) ^ 5 * (1 - u - 4 * u ^ 2) ^ 7 * g₃ =
      114 + 672 * u + 372 * u ^ 2 - 48 * u ^ 3 - 6246 * u ^ 4 +
        4800 * u ^ 5 + 720 * u ^ 6) :
    (1 - u) ^ 5 * (1 - u - 4 * u ^ 2) ^ 7 *
      (120 * (67 * x ^ 2 + 1568 * x - 1280) * g₀ +
        30 * (9112 * x ^ 3 + 90715 * x ^ 2 - 27808 * x - 3328) * g₁ +
        6 * (64320 * x ^ 4 + 485975 * x ^ 3 - 15282 * x ^ 2 - 37344 * x + 3584) * g₂ +
        x * (256 * x ^ 2 + 107 * x - 32) * (335 * x ^ 2 + 2020 * x - 448) * g₃) =
      (1 - u) ^ 5 * (1 - u - 4 * u ^ 2) ^ 7 * (-38400 + 47040 * x + 2010 * x ^ 2) := by
  subst hx
  let A : S := 1 - u
  let B : S := 1 - u - 4 * u ^ 2
  let x' : S := u - u ^ 2 - u ^ 3 + u ^ 4
  linear_combination
    120 * (67 * x' ^ 2 + 1568 * x' - 1280) * A ^ 5 * B ^ 6 * h0 +
      30 * (9112 * x' ^ 3 + 90715 * x' ^ 2 - 27808 * x' - 3328) * A ^ 4 * B ^ 4 * h1 +
      6 * (64320 * x' ^ 4 + 485975 * x' ^ 3 - 15282 * x' ^ 2 - 37344 * x' + 3584) *
        A ^ 2 * B ^ 2 * h2 +
      x' * (256 * x' ^ 2 + 107 * x' - 32) * (335 * x' ^ 2 + 2020 * x' - 448) * h3

/-- Exact inhomogeneous order-$3$ linear differential equation satisfied by `a348410Series R`
in $R\llbracket X \rrbracket$ over any commutative ring $R$. -/
theorem a348410DiffOp_a348410Series (R : Type*) [CommRing R] :
    a348410DiffOp (a348410Series R) = -38400 + 47040 * X + 2010 * X ^ 2 := by
  let u : R⟦X⟧ := X * smallRootSeries R
  let A : R⟦X⟧ := 1 - u
  let B : R⟦X⟧ := 1 - u - 4 * u ^ 2
  let g₀ : R⟦X⟧ := a348410Series R
  let g₁ : R⟦X⟧ := d⁄dX g₀
  let g₂ : R⟦X⟧ := d⁄dX g₁
  let g₃ : R⟦X⟧ := d⁄dX g₂
  have hX : (X : R⟦X⟧) = u - u ^ 2 - u ^ 3 + u ^ 4 := X_eq_poly_mul_smallRootSeries R
  have hdu : A * B * d⁄dX u = 1 := by
    have hd := congrArg (d⁄dX ·) hX
    rw [PowerSeries.derivative_X] at hd
    simp only [map_add, map_sub, PowerSeries.derivative_pow, Nat.reduceSub, pow_one,
      Nat.cast_ofNat] at hd
    dsimp only [A, B]; linear_combination -hd
  have hA' : d⁄dX A = -d⁄dX u := by
    dsimp only [A]; simp only [map_sub, PowerSeries.derivative_one, zero_sub]
  have hB' : d⁄dX B = (-1 - 8 * u) * d⁄dX u := by
    have hBeq : B = 1 - u - PowerSeries.C 4 * u ^ 2 := by simp only [B, map_ofNat]
    rw [hBeq, map_sub, map_sub, PowerSeries.derivative_one, derivative_C_mul_eq,
      PowerSeries.derivative_pow]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, map_ofNat]; ring
  have hN0 : B * g₀ = 1 - u ^ 2 := by
    dsimp only [B, u, g₀]; linear_combination denom_mul_a348410Series_eq R
  have hN1 : A * B ^ 3 * g₁ = 1 + 6 * u + u ^ 2 := by
    have hd := congrArg (d⁄dX ·) hN0
    rw [derivative_mul_eq, hB'] at hd
    simp only [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_pow,
      Nat.reduceSub, pow_one, Nat.cast_ofNat, zero_sub] at hd
    exact deriv_step1 hd hN0 hdu
  have hM1' : d⁄dX (A * B ^ 3) = B ^ 2 * (28 * u ^ 2 - 20 * u - 4) * d⁄dX u := by
    rw [derivative_mul_eq, PowerSeries.derivative_pow, hA', hB']
    simp only [Nat.reduceSub, Nat.cast_ofNat]; dsimp only [A, B]; ring
  have hR1' : d⁄dX (1 + 6 * u + u ^ 2) = (6 + 2 * u) * d⁄dX u := by
    have heq : (1 + 6 * u + u ^ 2 : R⟦X⟧) = 1 + PowerSeries.C 6 * u + u ^ 2 := by
      simp only [map_ofNat]
    rw [heq, map_add, map_add, PowerSeries.derivative_one, derivative_C_mul_eq,
      PowerSeries.derivative_pow]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, map_ofNat]; ring
  have hN2 : A ^ 3 * B ^ 5 * g₂ = 10 + 34 * u + 74 * u ^ 2 - 130 * u ^ 3 - 20 * u ^ 4 := by
    have hd := congrArg (d⁄dX ·) hN1
    rw [derivative_mul_eq, hM1', hR1'] at hd
    exact deriv_step2 hd hN1 hdu
  have hM2' : d⁄dX (A ^ 3 * B ^ 5) = A ^ 2 * B ^ 4 * (52 * u ^ 2 - 32 * u - 8) * d⁄dX u := by
    rw [derivative_mul_eq, PowerSeries.derivative_pow, PowerSeries.derivative_pow, hA', hB']
    simp only [Nat.reduceSub, Nat.cast_ofNat]; dsimp only [A, B]; ring
  have hR2' : d⁄dX (10 + 34 * u + 74 * u ^ 2 - 130 * u ^ 3 - 20 * u ^ 4) =
      (34 + 148 * u - 390 * u ^ 2 - 80 * u ^ 3) * d⁄dX u := by
    have heq : (10 + 34 * u + 74 * u ^ 2 - 130 * u ^ 3 - 20 * u ^ 4 : R⟦X⟧) =
        PowerSeries.C 10 + PowerSeries.C 34 * u + PowerSeries.C 74 * u ^ 2 -
          PowerSeries.C 130 * u ^ 3 - PowerSeries.C 20 * u ^ 4 := by simp only [map_ofNat]
    rw [heq, map_sub, map_sub, map_add, map_add, PowerSeries.derivative_C,
      derivative_C_mul_eq, derivative_C_mul_eq, derivative_C_mul_eq, derivative_C_mul_eq,
      PowerSeries.derivative_pow, PowerSeries.derivative_pow, PowerSeries.derivative_pow]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, map_ofNat]; ring
  have hN3 : A ^ 5 * B ^ 7 * g₃ =
      114 + 672 * u + 372 * u ^ 2 - 48 * u ^ 3 - 6246 * u ^ 4 +
        4800 * u ^ 5 + 720 * u ^ 6 := by
    have hd := congrArg (d⁄dX ·) hN2
    rw [derivative_mul_eq, hM2', hR2'] at hd
    exact deriv_step3 hd hN2 hdu
  have hA_unit : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [A, u])
  have hB_unit : IsUnit B := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [B, u, pow_two])
  refine ((hA_unit.pow 5).mul (hB_unit.pow 7)).mul_left_cancel ?_
  rw [a348410DiffOp_def]
  exact ode_cleared_poly_identity hX hN0 hN1 hN2 hN3

/-- The left-hand side of the order-$4$ holonomic polynomial recurrence for `a348410`:
$2680 (4 m + 1)(2 m + 1)(4 m + 3) a_m
+ (2909610 + 5084335 m + 2915850 m^2 + 552965 m^3) a_{m+1}
+ (-2005464 - 927852 m + 180504 m^2 + 90732 m^3) a_{m+2}
- 64 (m + 3)(1759 m^2 + 8778 m + 12080) a_{m+3}
+ 7168 (m + 4)(m + 3)(2 m + 7) a_{m+4}$. -/
noncomputable def a348410RecurrenceLhs (m : ℕ) : ℤ :=
  2680 * (4 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) * (4 * (m : ℤ) + 3) * a348410 m +
    (2909610 + 5084335 * (m : ℤ) + 2915850 * (m : ℤ) ^ 2 + 552965 * (m : ℤ) ^ 3) *
      a348410 (m + 1) +
    (-2005464 - 927852 * (m : ℤ) + 180504 * (m : ℤ) ^ 2 + 90732 * (m : ℤ) ^ 3) *
      a348410 (m + 2) -
    64 * ((m : ℤ) + 3) * (1759 * (m : ℤ) ^ 2 + 8778 * (m : ℤ) + 12080) *
      a348410 (m + 3) +
    7168 * ((m : ℤ) + 4) * ((m : ℤ) + 3) * (2 * (m : ℤ) + 7) * a348410 (m + 4)

/-- Explicit unfolding formula for `a348410RecurrenceLhs`. -/
theorem a348410RecurrenceLhs_def (m : ℕ) :
    a348410RecurrenceLhs m =
      2680 * (4 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) * (4 * (m : ℤ) + 3) * a348410 m +
        (2909610 + 5084335 * (m : ℤ) + 2915850 * (m : ℤ) ^ 2 + 552965 * (m : ℤ) ^ 3) *
          a348410 (m + 1) +
        (-2005464 - 927852 * (m : ℤ) + 180504 * (m : ℤ) ^ 2 + 90732 * (m : ℤ) ^ 3) *
          a348410 (m + 2) -
        64 * ((m : ℤ) + 3) * (1759 * (m : ℤ) ^ 2 + 8778 * (m : ℤ) + 12080) *
          a348410 (m + 3) +
        7168 * ((m : ℤ) + 4) * ((m : ℤ) + 3) * (2 * (m : ℤ) + 7) * a348410 (m + 4) := by rfl

private theorem coeff_ofNat_mul_int (c : ℕ) [c.AtLeastTwo] (n : ℕ) (f : ℤ⟦X⟧) :
    PowerSeries.coeff n (OfNat.ofNat c * f) = (OfNat.ofNat c : ℤ) * PowerSeries.coeff n f := by
  have hc : (OfNat.ofNat c : ℤ⟦X⟧) = PowerSeries.C (OfNat.ofNat c : ℤ) := by
    simp only [map_ofNat]
  rw [hc, PowerSeries.coeff_C_mul]

private theorem coeff_X_pow_mul_g0 (m d k : ℕ) (h : d + k = 2) :
    PowerSeries.coeff (m + 2) (X ^ d * a348410Series ℤ) = a348410 (m + k) := by
  have hd : d ≤ m + 2 := by omega
  have hsub : m + 2 - d = m + k := by omega
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun hc ↦ (hc hd).elim,
    coeff_a348410Series, Int.cast_id, hsub]

private theorem coeff_X_pow_mul_g1 (m d k : ℕ) (h : d + k = 3) :
    PowerSeries.coeff (m + 2) (X ^ d * d⁄dX (a348410Series ℤ)) =
      ((m : ℤ) + (k : ℤ)) * a348410 (m + k) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ m + 2
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hdn).elim, PowerSeries.coeff_derivative,
      coeff_a348410Series, Int.cast_id]
    have hsub : m + 2 - d + 1 = m + k := by omega
    have hc : ((m + 2 - d : ℕ) : ℤ) = (m : ℤ) + (k : ℤ) - 1 := by omega
    rw [hsub, hc]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hdn hc).elim]
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := by omega
    simp

private theorem coeff_X_pow_mul_g2 (m d k : ℕ) (h : d + k = 4) :
    PowerSeries.coeff (m + 2) (X ^ d * d⁄dX (d⁄dX (a348410Series ℤ))) =
      ((m : ℤ) + (k : ℤ) - 1) * ((m : ℤ) + (k : ℤ)) * a348410 (m + k) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ m + 2
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hdn).elim, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, coeff_a348410Series, Int.cast_id]
    have hsub : m + 2 - d + 1 + 1 = m + k := by omega
    have hc : ((m + 2 - d : ℕ) : ℤ) = (m : ℤ) + (k : ℤ) - 2 := by omega
    rw [hsub]; push_cast; rw [hc]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hdn hc).elim]
    rcases (by omega : (m = 0 ∧ k = 0) ∨ (m = 0 ∧ k = 1) ∨ (m = 1 ∧ k = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem coeff_X_pow_mul_g3 (m d k : ℕ) (h : d + k = 5) :
    PowerSeries.coeff (m + 2) (X ^ d * d⁄dX (d⁄dX (d⁄dX (a348410Series ℤ)))) =
      ((m : ℤ) + (k : ℤ) - 2) * ((m : ℤ) + (k : ℤ) - 1) * ((m : ℤ) + (k : ℤ)) *
        a348410 (m + k) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ m + 2
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hdn).elim, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, coeff_a348410Series,
      Int.cast_id]
    have hsub : m + 2 - d + 1 + 1 + 1 = m + k := by omega
    have hc : ((m + 2 - d : ℕ) : ℤ) = (m : ℤ) + (k : ℤ) - 3 := by omega
    rw [hsub]; push_cast; rw [hc]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hdn hc).elim]
    rcases (by omega :
      (m = 0 ∧ k = 0) ∨ (m = 0 ∧ k = 1) ∨ (m = 1 ∧ k = 0) ∨
        (m = 0 ∧ k = 2) ∨ (m = 1 ∧ k = 1) ∨ (m = 2 ∧ k = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- Extracting `[X^{m + 2}]` of `a348410DiffOp (a348410Series ℤ)` produces
`a348410RecurrenceLhs m` for every $m \in \mathbb{N}$. -/
theorem coeff_add_two_a348410DiffOp_a348410Series (m : ℕ) :
    PowerSeries.coeff (m + 2) (a348410DiffOp (a348410Series ℤ)) =
      a348410RecurrenceLhs m := by
  let g₀ : ℤ⟦X⟧ := a348410Series ℤ
  let g₁ : ℤ⟦X⟧ := d⁄dX g₀
  let g₂ : ℤ⟦X⟧ := d⁄dX g₁
  let g₃ : ℤ⟦X⟧ := d⁄dX g₂
  have hQ0 :
      PowerSeries.coeff (m + 2) (120 * (67 * X ^ 2 + 1568 * X - 1280) * g₀) =
        8040 * a348410 m + 188160 * a348410 (m + 1) - 153600 * a348410 (m + 2) := by
    have heq : 120 * (67 * X ^ 2 + 1568 * X - 1280) * g₀ =
        8040 * (X ^ 2 * g₀) + 188160 * (X ^ 1 * g₀) - 153600 * (X ^ 0 * g₀) := by ring
    rw [heq, map_sub, map_add, coeff_ofNat_mul_int, coeff_ofNat_mul_int, coeff_ofNat_mul_int]
    dsimp only [g₀]
    rw [coeff_X_pow_mul_g0 m 2 0 rfl, coeff_X_pow_mul_g0 m 1 1 rfl,
      coeff_X_pow_mul_g0 m 0 2 rfl, Nat.add_zero]
  have hQ1 :
      PowerSeries.coeff (m + 2)
          (30 * (9112 * X ^ 3 + 90715 * X ^ 2 - 27808 * X - 3328) * g₁) =
        273360 * (m : ℤ) * a348410 m + 2721450 * ((m : ℤ) + 1) * a348410 (m + 1) -
          834240 * ((m : ℤ) + 2) * a348410 (m + 2) -
          99840 * ((m : ℤ) + 3) * a348410 (m + 3) := by
    have heq : 30 * (9112 * X ^ 3 + 90715 * X ^ 2 - 27808 * X - 3328) * g₁ =
        273360 * (X ^ 3 * g₁) + 2721450 * (X ^ 2 * g₁) -
          834240 * (X ^ 1 * g₁) - 99840 * (X ^ 0 * g₁) := by ring
    rw [heq, map_sub, map_sub, map_add, coeff_ofNat_mul_int, coeff_ofNat_mul_int,
      coeff_ofNat_mul_int, coeff_ofNat_mul_int]
    dsimp only [g₁, g₀]
    rw [coeff_X_pow_mul_g1 m 3 0 rfl, coeff_X_pow_mul_g1 m 2 1 rfl,
      coeff_X_pow_mul_g1 m 1 2 rfl, coeff_X_pow_mul_g1 m 0 3 rfl, Nat.add_zero]
    push_cast; ring
  have hQ2 :
      PowerSeries.coeff (m + 2)
          (6 * (64320 * X ^ 4 + 485975 * X ^ 3 - 15282 * X ^ 2 - 37344 * X + 3584) * g₂) =
        385920 * ((m : ℤ) - 1) * (m : ℤ) * a348410 m +
          2915850 * (m : ℤ) * ((m : ℤ) + 1) * a348410 (m + 1) -
          91692 * ((m : ℤ) + 1) * ((m : ℤ) + 2) * a348410 (m + 2) -
          224064 * ((m : ℤ) + 2) * ((m : ℤ) + 3) * a348410 (m + 3) +
          21504 * ((m : ℤ) + 3) * ((m : ℤ) + 4) * a348410 (m + 4) := by
    have heq :
        6 * (64320 * X ^ 4 + 485975 * X ^ 3 - 15282 * X ^ 2 - 37344 * X + 3584) * g₂ =
          385920 * (X ^ 4 * g₂) + 2915850 * (X ^ 3 * g₂) - 91692 * (X ^ 2 * g₂) -
            224064 * (X ^ 1 * g₂) + 21504 * (X ^ 0 * g₂) := by ring
    rw [heq, map_add, map_sub, map_sub, map_add, coeff_ofNat_mul_int, coeff_ofNat_mul_int,
      coeff_ofNat_mul_int, coeff_ofNat_mul_int, coeff_ofNat_mul_int]
    dsimp only [g₂, g₁, g₀]
    rw [coeff_X_pow_mul_g2 m 4 0 rfl, coeff_X_pow_mul_g2 m 3 1 rfl,
      coeff_X_pow_mul_g2 m 2 2 rfl, coeff_X_pow_mul_g2 m 1 3 rfl,
      coeff_X_pow_mul_g2 m 0 4 rfl, Nat.add_zero]
    push_cast; ring
  have hQ3 :
      PowerSeries.coeff (m + 2)
          (X * (256 * X ^ 2 + 107 * X - 32) * (335 * X ^ 2 + 2020 * X - 448) * g₃) =
        85760 * ((m : ℤ) - 2) * ((m : ℤ) - 1) * (m : ℤ) * a348410 m +
          552965 * ((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1) * a348410 (m + 1) +
          90732 * (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) * a348410 (m + 2) -
          112576 * ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3) * a348410 (m + 3) +
          14336 * ((m : ℤ) + 2) * ((m : ℤ) + 3) * ((m : ℤ) + 4) * a348410 (m + 4) := by
    have heq :
        X * (256 * X ^ 2 + 107 * X - 32) * (335 * X ^ 2 + 2020 * X - 448) * g₃ =
          85760 * (X ^ 5 * g₃) + 552965 * (X ^ 4 * g₃) + 90732 * (X ^ 3 * g₃) -
            112576 * (X ^ 2 * g₃) + 14336 * (X ^ 1 * g₃) := by ring
    rw [heq, map_add, map_sub, map_add, map_add, coeff_ofNat_mul_int, coeff_ofNat_mul_int,
      coeff_ofNat_mul_int, coeff_ofNat_mul_int, coeff_ofNat_mul_int]
    dsimp only [g₃, g₂, g₁, g₀]
    rw [coeff_X_pow_mul_g3 m 5 0 rfl, coeff_X_pow_mul_g3 m 4 1 rfl,
      coeff_X_pow_mul_g3 m 3 2 rfl, coeff_X_pow_mul_g3 m 2 3 rfl,
      coeff_X_pow_mul_g3 m 1 4 rfl, Nat.add_zero]
    push_cast; ring
  rw [a348410DiffOp_def, map_add, map_add, map_add, hQ0, hQ1, hQ2, hQ3, a348410RecurrenceLhs_def]
  ring

/-- Complete evaluation of `a348410RecurrenceLhs m` for all $m \in \mathbb{N}$: the recurrence
expression equals `2010` at $m = 0$ and `0` for every $m \ge 1$. -/
theorem a348410RecurrenceLhs_eq_ite (m : ℕ) :
    a348410RecurrenceLhs m = if m = 0 then 2010 else 0 := by
  rw [← coeff_add_two_a348410DiffOp_a348410Series, a348410DiffOp_a348410Series ℤ]
  have hrhs :
      (-38400 + 47040 * X + 2010 * X ^ 2 : ℤ⟦X⟧) =
        PowerSeries.C (-38400 : ℤ) + PowerSeries.C (47040 : ℤ) * X ^ 1 +
          PowerSeries.C (2010 : ℤ) * X ^ 2 := by
    simp only [map_neg, map_ofNat, pow_one]
  rw [hrhs, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_C_mul_X_pow]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have h1 : m + 2 ≠ 1 := by omega
    simp [hm, h1]

/-- At the boundary index $m = 0$, the recurrence left-hand side evaluates to `2010`. -/
@[simp]
theorem a348410RecurrenceLhs_zero : a348410RecurrenceLhs 0 = 2010 := by
  rw [a348410RecurrenceLhs_eq_ite]; simp

/-- At $m = 0$, the unguarded recurrence left-hand side is nonzero (`2010 ≠ 0`). -/
theorem a348410RecurrenceLhs_zero_ne_zero : a348410RecurrenceLhs 0 ≠ 0 := by
  rw [a348410RecurrenceLhs_zero]; decide

/-- For every shifted index $m + 1$, `a348410RecurrenceLhs (m + 1) = 0`. -/
@[simp]
theorem a348410RecurrenceLhs_succ (m : ℕ) : a348410RecurrenceLhs (m + 1) = 0 := by
  rw [a348410RecurrenceLhs_eq_ite]; simp

/-- Order-$4$ holonomic recurrence for OEIS sequence A348410, valid for all $m \ge 1$. -/
theorem a348410_holonomic_recurrence {m : ℕ} (hm : 1 ≤ m) :
    2680 * (4 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) * (4 * (m : ℤ) + 3) * a348410 m +
      (2909610 + 5084335 * (m : ℤ) + 2915850 * (m : ℤ) ^ 2 + 552965 * (m : ℤ) ^ 3) *
        a348410 (m + 1) +
      (-2005464 - 927852 * (m : ℤ) + 180504 * (m : ℤ) ^ 2 + 90732 * (m : ℤ) ^ 3) *
        a348410 (m + 2) -
      64 * ((m : ℤ) + 3) * (1759 * (m : ℤ) ^ 2 + 8778 * (m : ℤ) + 12080) *
        a348410 (m + 3) +
      7168 * ((m : ℤ) + 4) * ((m : ℤ) + 3) * (2 * (m : ℤ) + 7) * a348410 (m + 4) = 0 := by
  rw [← a348410RecurrenceLhs_def, a348410RecurrenceLhs_eq_ite,
    ite_eq_right_iff.mpr fun h ↦ by omega]

end Papers.arxiv_2605_21255
