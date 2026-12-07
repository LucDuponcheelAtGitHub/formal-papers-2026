module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Eric F. Bravo, Florian Luca,
   "Cullen and Woodall numbers in Padovan and Perrin sequences", arXiv:2605.23084v1,
   https://arxiv.org/abs/2605.23084v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.NumberTheory.Height.NumberField

import PaperLib.NumberTheory.Height.PolyEval
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.NumberField

/-!
# Characteristic Polynomial, Plastic Number Field, and Weil Heights (`arXiv:2605.23084v1`)

Algebraic and height foundations for Herbert Batte, Eric F. Bravo, and Florian Luca,
*Cullen and Woodall numbers in Padovan and Perrin sequences* (`arXiv:2605.23084v1`, 2026-05-21):

- Irreducible characteristic polynomial $\phi(X) = X^3 - X - 1$ over $\mathbb{Z}$ and $\mathbb{Q}$,
  the real plastic number $\alpha \approx 1.324718$, and its complex conjugate roots
  $\beta, \gamma$ with Vieta relations and modulus bounds.
- Binet coefficients $c_x = (x^2 + x)/(3 x^2 - 1)$, the minimal primitive polynomial
  $23 X^3 - 23 X^2 + 6 X - 1$, and norm bounds $|c_\beta| = |c_\gamma| < 0.25$.
- The cubic number field $\mathbb{Q}(\alpha) \subseteq \mathbb{R}$ of degree $3$ and exact
  absolute logarithmic Weil heights $h(\alpha) = (\log \alpha) / 3$ and
  $h(c_\alpha) = (\log 23) / 3$.

## Main declarations

- `Papers.arxiv_2605_23084.phiPolyInt`, `Papers.arxiv_2605_23084.phiPoly`,
  `Papers.arxiv_2605_23084.plasticAlpha`, `Papers.arxiv_2605_23084.padovanBeta`,
  `Papers.arxiv_2605_23084.padovanGamma`, `Papers.arxiv_2605_23084.phiPoly_splits`.
- `Papers.arxiv_2605_23084.padovanC`, `Papers.arxiv_2605_23084.plasticC`,
  `Papers.arxiv_2605_23084.cPolyInt`, `Papers.arxiv_2605_23084.cPoly`,
  `Papers.arxiv_2605_23084.plasticField`, `Papers.arxiv_2605_23084.finrank_plasticField`.
- `Papers.arxiv_2605_23084.absLogHeight₁_plasticAlpha`,
  `Papers.arxiv_2605_23084.absLogHeight₁_plasticC`,
  `Papers.arxiv_2605_23084.absLogHeight₁_natCast_div_plasticC_le`.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (§2.1, §2.3 Definition 2.17, §3.1, §4.1): characteristic polynomial $\phi(X)$, roots
  $\alpha, \beta, \gamma$, Binet coefficients $c_x$, degree $[\mathbb{Q}(\alpha) : \mathbb{Q}] = 3$,
  and Weil heights $h(\alpha)$, $h(c_\alpha)$, and $h(m / c_\alpha)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

open Polynomial

/-! ### Characteristic Polynomial and Roots $\alpha, \beta, \gamma$ -/

/-- Characteristic polynomial $\phi(X) = X^3 - X - 1 \in \mathbb{Z}[X]$. -/
noncomputable def phiPolyInt : ℤ[X] := X ^ 3 - X - 1

/-- Defining formula for `phiPolyInt`. -/
theorem phiPolyInt_def : phiPolyInt = X ^ 3 - X - 1 := by rfl

/-- Characteristic polynomial $\phi(X) = X^3 - X - 1 \in \mathbb{Q}[X]$. -/
noncomputable def phiPoly : ℚ[X] := X ^ 3 - X - 1

/-- Defining formula for `phiPoly`. -/
theorem phiPoly_def : phiPoly = X ^ 3 - X - 1 := by rfl

/-- Mapping `phiPolyInt` to $\mathbb{Q}[X]$ gives `phiPoly`. -/
theorem phiPolyInt_map_rat : phiPolyInt.map (Int.castRingHom ℚ) = phiPoly := by
  simp [phiPolyInt_def, phiPoly_def]

/-- `phiPoly` is monic. -/
theorem phiPoly_monic : phiPoly.Monic := by
  rw [phiPoly_def]
  have h : (X ^ 3 - X - 1 : ℚ[X]) = X ^ 3 - (X + 1) := by ring
  rw [h]
  monicity!

private lemma natDegree_phiPoly : phiPoly.natDegree = 3 := by
  have h : phiPoly = X ^ 3 - (X + 1) := by rw [phiPoly_def]; ring
  rw [h]
  compute_degree!

/-- `phiPoly` is irreducible over $\mathbb{Q}$. -/
theorem phiPoly_irreducible : Irreducible phiPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_phiPoly]; decide
  · intro q hq
    have hq_eval : q ^ 3 - q - 1 = 0 := by simpa [phiPoly_def] using hq
    set a : ℤ := q.num
    set b : ℕ := q.den
    have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hq_eq : q = (a : ℚ) / (b : ℚ) := q.num_div_den.symm
    have hint : a ^ 3 - a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 = 0 := by
      have hr : ((a ^ 3 - a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
        push_cast
        rw [hq_eq] at hq_eval
        field_simp [hb_ne] at hq_eval
        linarith
      exact_mod_cast hr
    have hdvd_den : (b : ℤ) ∣ a ^ 3 := ⟨a * b + (b : ℤ) ^ 2, by linarith⟩
    have hcop : IsCoprime a (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr q.reduced
    have hden_unit : IsUnit (b : ℤ) :=
      (hcop.symm.pow_right (n := 3)).isUnit_of_dvd' dvd_rfl hdvd_den
    have hb1 : b = 1 := by
      rcases Int.isUnit_iff.mp hden_unit with h | h <;> omega
    have hq_int : a ^ 3 - a - 1 = 0 := by simpa [hb1] using hint
    have hnum_dvd : a ∣ 1 := ⟨a ^ 2 - 1, by linarith⟩
    have ha_cases : a = 1 ∨ a = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hnum_dvd)
    rcases ha_cases with h | h <;> norm_num [h] at hq_int

/-- `phiPolyInt` is irreducible over $\mathbb{Z}$. -/
theorem phiPolyInt_irreducible : Irreducible phiPolyInt := by
  have hprim : phiPolyInt.IsPrimitive := by
    have hm : phiPolyInt.Monic := by
      rw [phiPolyInt_def]
      have h : (X ^ 3 - X - 1 : ℤ[X]) = X ^ 3 - (X + 1) := by ring
      rw [h]
      monicity!
    exact hm.isPrimitive
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
    (phiPolyInt_map_rat ▸ phiPoly_irreducible)

private theorem exists_plasticAlpha_root :
    ∃ x ∈ Set.Icc (1.324717 : ℝ) 1.324719, x ^ 3 - x - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 3 - x - 1) (Set.Icc 1.324717 1.324719) := by
    fun_prop
  have hle : (1.324717 : ℝ) ≤ 1.324719 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc ((1.324717 : ℝ) ^ 3 - 1.324717 - 1)
      ((1.324719 : ℝ) ^ 3 - 1.324719 - 1) := ⟨by norm_num, by norm_num⟩
  exact intermediate_value_Icc hle hcont h0

/-- The plastic number $\alpha \approx 1.324717957$, the unique real root of $X^3 - X - 1$. -/
noncomputable def plasticAlpha : ℝ := Classical.choose exists_plasticAlpha_root

/-- Sharp numerical bounds $1.324717 < \alpha < 1.324719$. -/
theorem plasticAlpha_bounds : 1.324717 < plasticAlpha ∧ plasticAlpha < 1.324719 := by
  have h := Classical.choose_spec exists_plasticAlpha_root
  have hmem : plasticAlpha ∈ Set.Icc (1.324717 : ℝ) 1.324719 := h.1
  have hroot : plasticAlpha ^ 3 - plasticAlpha - 1 = 0 := h.2
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro heq; rw [← heq] at hroot; norm_num at hroot
  · intro heq; rw [heq] at hroot; norm_num at hroot

/-- Characteristic identity $\alpha^3 = \alpha + 1$. -/
theorem plasticAlpha_cube : plasticAlpha ^ 3 = plasticAlpha + 1 := by
  have h : plasticAlpha ^ 3 - plasticAlpha - 1 = 0 :=
    (Classical.choose_spec exists_plasticAlpha_root).2
  linarith

/-- Strict lower bound $1 < \alpha$. -/
theorem one_lt_plasticAlpha : 1 < plasticAlpha := by
  linarith [plasticAlpha_bounds.1]

/-- Positivity $0 < \alpha$. -/
theorem plasticAlpha_pos : 0 < plasticAlpha := zero_lt_one.trans one_lt_plasticAlpha

/-- Uniqueness of the real root of $X^3 - X - 1$: every $r \in \mathbb{R}$ with
$r^3 = r + 1$ equals `plasticAlpha`. -/
theorem eq_plasticAlpha_of_cube_eq {r : ℝ} (hr : r ^ 3 = r + 1) : r = plasticAlpha := by
  have hdiff : (r - plasticAlpha) * (r ^ 2 + r * plasticAlpha + plasticAlpha ^ 2 - 1) = 0 := by
    linear_combination hr - plasticAlpha_cube
  have hpos : 0 < r ^ 2 + r * plasticAlpha + plasticAlpha ^ 2 - 1 := by
    have hα := plasticAlpha_bounds.1
    have hsq : 0 ≤ (r + plasticAlpha / 2) ^ 2 := sq_nonneg _
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')

/-- The complex root $\beta = -\frac{\alpha}{2} + i \frac{\sqrt{3\alpha^2 - 4}}{2}$ of
$X^3 - X - 1$. -/
noncomputable def padovanBeta : ℂ :=
  ((-plasticAlpha / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt (3 * plasticAlpha ^ 2 - 4) / 2 : ℝ) : ℂ)

/-- Defining formula for `padovanBeta`. -/
theorem padovanBeta_def :
    padovanBeta =
      ((-plasticAlpha / 2 : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (3 * plasticAlpha ^ 2 - 4) / 2 : ℝ) : ℂ) := by rfl

/-- The complex conjugate root $\gamma = \overline{\beta}$ of $X^3 - X - 1$. -/
noncomputable def padovanGamma : ℂ := star padovanBeta

/-- Defining formula for `padovanGamma`. -/
theorem padovanGamma_def : padovanGamma = star padovanBeta := by rfl

/-- Discriminant positivity $3\alpha^2 - 4 > 0$. -/
theorem three_mul_plasticAlpha_sq_sub_four_pos : 0 < 3 * plasticAlpha ^ 2 - 4 := by
  have h := plasticAlpha_bounds.1
  nlinarith

/-- Conjugate identity $\gamma = \overline{\beta}$. -/
theorem padovanGamma_eq_star : padovanGamma = star padovanBeta := by rfl

/-- Real part of $\beta$. -/
theorem padovanBeta_re : padovanBeta.re = -plasticAlpha / 2 := by
  simp [padovanBeta_def]

/-- Imaginary part of $\beta$. -/
theorem padovanBeta_im : padovanBeta.im = Real.sqrt (3 * plasticAlpha ^ 2 - 4) / 2 := by
  simp [padovanBeta_def]

/-- Real part of $\gamma$. -/
theorem padovanGamma_re : padovanGamma.re = -plasticAlpha / 2 := by
  simp [padovanGamma_eq_star, padovanBeta_re]

/-- Imaginary part of $\gamma$. -/
theorem padovanGamma_im : padovanGamma.im = -(Real.sqrt (3 * plasticAlpha ^ 2 - 4) / 2) := by
  simp [padovanGamma_eq_star, padovanBeta_im]

/-- Cubic identity $\beta^3 = \beta + 1$. -/
theorem padovanBeta_cube : padovanBeta ^ 3 = padovanBeta + 1 := by
  have hsq : Real.sqrt (3 * plasticAlpha ^ 2 - 4) ^ 2 = 3 * plasticAlpha ^ 2 - 4 :=
    Real.sq_sqrt three_mul_plasticAlpha_sq_sub_four_pos.le
  have hα := plasticAlpha_cube
  apply Complex.ext
  · simp only [pow_three, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.one_re,
      padovanBeta_re, padovanBeta_im]
    linear_combination (3 * plasticAlpha / 8) * hsq + hα
  · simp only [pow_three, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.one_im,
      padovanBeta_re, padovanBeta_im]
    linear_combination (-Real.sqrt (3 * plasticAlpha ^ 2 - 4) / 8) * hsq

/-- Cubic identity $\gamma^3 = \gamma + 1$. -/
theorem padovanGamma_cube : padovanGamma ^ 3 = padovanGamma + 1 := by
  rw [padovanGamma_eq_star, ← star_pow, padovanBeta_cube, star_add, star_one]

/-- Vieta sum relation $\alpha + \beta + \gamma = 0$. -/
theorem vieta_sum : (plasticAlpha : ℂ) + padovanBeta + padovanGamma = 0 := by
  apply Complex.ext
  · simp [padovanBeta_re, padovanGamma_re]; ring
  · simp [padovanBeta_im, padovanGamma_im]

/-- Vieta second elementary symmetric relation $\alpha\beta + \beta\gamma + \gamma\alpha = -1$. -/
theorem vieta_sum_prod :
    (plasticAlpha : ℂ) * padovanBeta + padovanBeta * padovanGamma +
      padovanGamma * plasticAlpha = -1 := by
  have hsq : Real.sqrt (3 * plasticAlpha ^ 2 - 4) ^ 2 = 3 * plasticAlpha ^ 2 - 4 :=
    Real.sq_sqrt three_mul_plasticAlpha_sq_sub_four_pos.le
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.one_re, padovanBeta_re, padovanBeta_im, padovanGamma_re,
      padovanGamma_im]
    linear_combination (1 / 4) * hsq
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.one_im, padovanBeta_re, padovanBeta_im, padovanGamma_re,
      padovanGamma_im]
    ring

/-- Vieta product relation $\alpha \beta \gamma = 1$. -/
theorem vieta_prod : (plasticAlpha : ℂ) * padovanBeta * padovanGamma = 1 := by
  have hsq : Real.sqrt (3 * plasticAlpha ^ 2 - 4) ^ 2 = 3 * plasticAlpha ^ 2 - 4 :=
    Real.sq_sqrt three_mul_plasticAlpha_sq_sub_four_pos.le
  have hα := plasticAlpha_cube
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, padovanBeta_re, padovanBeta_im, padovanGamma_re, padovanGamma_im]
    linear_combination (plasticAlpha / 4) * hsq + hα
  · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im, padovanBeta_re, padovanBeta_im, padovanGamma_re, padovanGamma_im]
    ring

/-- Squared norm $|\beta|^2 = \alpha^{-1}$. -/
theorem normSq_padovanBeta : Complex.normSq padovanBeta = plasticAlpha⁻¹ := by
  have hmul : (padovanBeta * padovanGamma).re = Complex.normSq padovanBeta := by
    rw [padovanGamma_eq_star, Complex.star_def, Complex.mul_conj]
    simp
  have hprod : (plasticAlpha : ℝ) * (padovanBeta * padovanGamma).re = 1 := by
    have := congrArg Complex.re vieta_prod
    simpa [mul_assoc] using this
  rw [hmul] at hprod
  exact eq_inv_of_mul_eq_one_right hprod

/-- Squared norm $|\gamma|^2 = \alpha^{-1}$. -/
theorem normSq_padovanGamma : Complex.normSq padovanGamma = plasticAlpha⁻¹ := by
  rw [padovanGamma_eq_star, Complex.star_def, Complex.normSq_conj, normSq_padovanBeta]

/-- Upper bound $\|\beta\| < 0.87$. -/
theorem norm_padovanBeta_lt : ‖padovanBeta‖ < 0.87 := by
  have hsq : ‖padovanBeta‖ ^ 2 < 0.87 ^ 2 := by
    rw [Complex.sq_norm, normSq_padovanBeta, inv_lt_comm₀ plasticAlpha_pos (by norm_num)]
    linarith [plasticAlpha_bounds.1]
  nlinarith [norm_nonneg padovanBeta]

/-- Upper bound $\|\gamma\| < 0.87$. -/
theorem norm_padovanGamma_lt : ‖padovanGamma‖ < 0.87 := by
  simpa [padovanGamma_eq_star] using norm_padovanBeta_lt

/-- Nonvanishing $\beta \ne 0$. -/
theorem padovanBeta_ne_zero : padovanBeta ≠ 0 := by
  intro h
  have := vieta_prod
  simp [h] at this

/-- Nonvanishing $\gamma \ne 0$. -/
theorem padovanGamma_ne_zero : padovanGamma ≠ 0 := by
  intro h
  have := vieta_prod
  simp [h] at this

/-- Distinctness $\alpha \ne \beta$. -/
theorem plasticAlpha_ne_padovanBeta : (plasticAlpha : ℂ) ≠ padovanBeta := by
  intro h
  have him := congrArg Complex.im h
  rw [Complex.ofReal_im, padovanBeta_im] at him
  have hpos := Real.sqrt_pos.mpr three_mul_plasticAlpha_sq_sub_four_pos
  linarith

/-- Distinctness $\beta \ne \gamma$. -/
theorem padovanBeta_ne_padovanGamma : padovanBeta ≠ padovanGamma := by
  intro h
  have him := congrArg Complex.im h
  rw [padovanBeta_im, padovanGamma_im] at him
  have hpos := Real.sqrt_pos.mpr three_mul_plasticAlpha_sq_sub_four_pos
  linarith

/-- Distinctness $\alpha \ne \gamma$. -/
theorem plasticAlpha_ne_padovanGamma : (plasticAlpha : ℂ) ≠ padovanGamma := by
  intro h
  have him := congrArg Complex.im h
  rw [Complex.ofReal_im, padovanGamma_im] at him
  have hpos := Real.sqrt_pos.mpr three_mul_plasticAlpha_sq_sub_four_pos
  linarith

/-- Complex splitting of $\phi(X)$ into $(X - \alpha)(X - \beta)(X - \gamma)$. -/
theorem phiPoly_splits :
    phiPoly.map (algebraMap ℚ ℂ) =
      (X - C (plasticAlpha : ℂ)) * (X - C padovanBeta) * (X - C padovanGamma) := by
  have hsum := vieta_sum
  have hsp := vieta_sum_prod
  have hp := vieta_prod
  have hexp :
      (X - C (plasticAlpha : ℂ)) * (X - C padovanBeta) * (X - C padovanGamma) =
        X ^ 3 - C ((plasticAlpha : ℂ) + padovanBeta + padovanGamma) * X ^ 2 +
          C ((plasticAlpha : ℂ) * padovanBeta + padovanBeta * padovanGamma +
            padovanGamma * plasticAlpha) * X -
          C ((plasticAlpha : ℂ) * padovanBeta * padovanGamma) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp, hsum, hsp, hp]
  simp [phiPoly_def]
  ring

/-! ### Binet Coefficients $c_x$, Minimal Polynomial, and Weil Heights -/

/-- Binet coefficient $c_x = (x^2 + x) / (3 x^2 - 1)$ for the Padovan sequence. -/
noncomputable def padovanC (x : ℂ) : ℂ := (x ^ 2 + x) / (3 * x ^ 2 - 1)

/-- Defining formula for `padovanC`. -/
theorem padovanC_def (x : ℂ) : padovanC x = (x ^ 2 + x) / (3 * x ^ 2 - 1) := by rfl

/-- Real Binet coefficient $c_\alpha = (\alpha^2 + \alpha) / (3 \alpha^2 - 1) \in \mathbb{R}$. -/
noncomputable def plasticC : ℝ :=
  (plasticAlpha ^ 2 + plasticAlpha) / (3 * plasticAlpha ^ 2 - 1)

/-- Defining formula for `plasticC`. -/
theorem plasticC_def :
    plasticC = (plasticAlpha ^ 2 + plasticAlpha) / (3 * plasticAlpha ^ 2 - 1) := by rfl

/-- Compatibility of `plasticC` with `padovanC plasticAlpha`. -/
@[simp]
theorem ofReal_plasticC : (plasticC : ℂ) = padovanC plasticAlpha := by
  simp [plasticC_def, padovanC_def]

/-- Numerical bounds $0.7 < c_\alpha < 0.75$. -/
theorem plasticC_bounds : 0.7 < plasticC ∧ plasticC < 0.75 := by
  have h1 := plasticAlpha_bounds.1
  have h2 := plasticAlpha_bounds.2
  have hden_pos : 0 < 3 * plasticAlpha ^ 2 - 1 := by nlinarith
  rw [plasticC_def]
  constructor
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Positivity $0 < c_\alpha$. -/
theorem plasticC_pos : 0 < plasticC := by linarith [plasticC_bounds.1]

/-- Upper bound $c_\alpha < 1$. -/
theorem plasticC_lt_one : plasticC < 1 := by linarith [plasticC_bounds.2]

/-- Minimal primitive polynomial $23 X^3 - 23 X^2 + 6 X - 1 \in \mathbb{Z}[X]$ of $c_\alpha$. -/
noncomputable def cPolyInt : ℤ[X] := 23 * X ^ 3 - 23 * X ^ 2 + 6 * X - 1

/-- Defining formula for `cPolyInt`. -/
theorem cPolyInt_def : cPolyInt = 23 * X ^ 3 - 23 * X ^ 2 + 6 * X - 1 := by rfl

/-- Rational polynomial $23 X^3 - 23 X^2 + 6 X - 1 \in \mathbb{Q}[X]$. -/
noncomputable def cPoly : ℚ[X] := 23 * X ^ 3 - 23 * X ^ 2 + 6 * X - 1

/-- Defining formula for `cPoly`. -/
theorem cPoly_def : cPoly = 23 * X ^ 3 - 23 * X ^ 2 + 6 * X - 1 := by rfl

/-- Mapping `cPolyInt` to $\mathbb{Q}[X]$ gives `cPoly`. -/
theorem cPolyInt_map_rat : cPolyInt.map (Int.castRingHom ℚ) = cPoly := by
  simp [cPolyInt_def, cPoly_def]

private lemma natDegree_cPoly : cPoly.natDegree = 3 := by
  have h : cPoly = C 23 * X ^ 3 - (C 23 * X ^ 2 - C 6 * X + 1) := by
    rw [cPoly_def]
    simp only [map_ofNat]
    ring
  rw [h]
  compute_degree!

private lemma leadingCoeff_cPoly : cPoly.leadingCoeff = 23 := by
  have h : cPoly = C 23 * X ^ 3 - (C 23 * X ^ 2 - C 6 * X + 1) := by
    rw [cPoly_def]
    simp only [map_ofNat]
    ring
  rw [Polynomial.leadingCoeff, natDegree_cPoly, h]
  simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]
  norm_num

private lemma natDegree_cPolyInt : cPolyInt.natDegree = 3 := by
  have h : cPolyInt = C 23 * X ^ 3 - (C 23 * X ^ 2 - C 6 * X + 1) := by
    rw [cPolyInt_def]
    simp only [map_ofNat]
    ring
  rw [h]
  compute_degree!

private lemma leadingCoeff_cPolyInt : cPolyInt.leadingCoeff = 23 := by
  have h : cPolyInt = C 23 * X ^ 3 - (C 23 * X ^ 2 - C 6 * X + 1) := by
    rw [cPolyInt_def]
    simp only [map_ofNat]
    ring
  rw [Polynomial.leadingCoeff, natDegree_cPolyInt, h]
  simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]
  norm_num

/-- `cPoly` is irreducible over $\mathbb{Q}$. -/
theorem cPoly_irreducible : Irreducible cPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_cPoly]; decide
  · intro q hq
    have hq_eval : 23 * q ^ 3 - 23 * q ^ 2 + 6 * q - 1 = 0 := by simpa [cPoly_def] using hq
    set a : ℤ := q.num
    set b : ℕ := q.den
    have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hq_eq : q = (a : ℚ) / (b : ℚ) := q.num_div_den.symm
    have hint :
        23 * a ^ 3 - 23 * a ^ 2 * b + 6 * a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 = 0 := by
      have hr :
          ((23 * a ^ 3 - 23 * a ^ 2 * b + 6 * a * (b : ℤ) ^ 2 -
            (b : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
        push_cast
        rw [hq_eq] at hq_eval
        field_simp [hb_ne] at hq_eval
        linarith
      exact_mod_cast hr
    have hcop : IsCoprime a (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr q.reduced
    have hnum_dvd : a ∣ (b : ℤ) ^ 3 :=
      ⟨23 * a ^ 2 - 23 * a * b + 6 * (b : ℤ) ^ 2, by linarith⟩
    have hnum_unit : IsUnit a :=
      (hcop.pow_right (n := 3)).isUnit_of_dvd' dvd_rfl hnum_dvd
    have hdvd_den : (b : ℤ) ∣ 23 * a ^ 3 :=
      ⟨23 * a ^ 2 - 6 * a * b + (b : ℤ) ^ 2, by linarith⟩
    have hdvd_23 : (b : ℤ) ∣ 23 :=
      (hcop.symm.pow_right (n := 3)).dvd_of_dvd_mul_right hdvd_den
    have hnum_cases : a = 1 ∨ a = -1 := Int.isUnit_iff.mp hnum_unit
    have hq_den_dvd : b ∣ 23 := Int.ofNat_dvd.mp hdvd_23
    have hden_cases : b = 1 ∨ b = 23 := (Nat.dvd_prime (by decide)).mp hq_den_dvd
    rcases hnum_cases with ha | ha <;> rcases hden_cases with hb | hb <;>
      norm_num [ha, hb] at hint

/-- `cPolyInt` is irreducible over $\mathbb{Z}$. -/
theorem cPolyInt_irreducible : Irreducible cPolyInt := by
  have hprim : cPolyInt.IsPrimitive := by
    intro r hr
    have hr0 : r ∣ cPolyInt.coeff 0 := by
      rcases hr with ⟨q, hq⟩
      exact ⟨q.coeff 0, by simpa [coeff_C_mul] using congrArg (fun p : ℤ[X] ↦ p.coeff 0) hq⟩
    have h0 : cPolyInt.coeff 0 = -1 := by simp [cPolyInt_def, coeff_X]
    rw [h0] at hr0
    exact isUnit_of_dvd_one (dvd_neg.mp hr0)
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
    (cPolyInt_map_rat ▸ cPoly_irreducible)

private lemma padovanC_root_of_cube_eq {x : ℂ} (hx : x ^ 3 = x + 1) :
    3 * x ^ 2 - 1 ≠ 0 ∧ 23 * (padovanC x) ^ 3 - 23 * (padovanC x) ^ 2 + 6 * padovanC x - 1 = 0 := by
  have hden : 3 * x ^ 2 - 1 ≠ 0 := by
    intro h0
    have hx2 : 3 * x ^ 2 = 1 := sub_eq_zero.mp h0
    have hpow : 27 * (x ^ 3) ^ 2 = 1 := by
      calc 27 * (x ^ 3) ^ 2 = (3 * x ^ 2) ^ 3 := by ring
        _ = 1 := by rw [hx2, one_pow]
    have hlin : 27 * (x + 1) ^ 2 = 1 := by rw [← hx]; exact hpow
    have h54 : 54 * x = -35 := by
      linear_combination hlin - 9 * hx2
    have hsq1 : (54 * x) ^ 2 = (-35) ^ 2 := by rw [h54]
    have hsq2 : (54 * x) ^ 2 = 972 := by
      calc (54 * x) ^ 2 = 972 * (3 * x ^ 2) := by ring
        _ = 972 := by rw [hx2, mul_one]
    rw [hsq1] at hsq2
    norm_num at hsq2
  refine ⟨hden, ?_⟩
  rw [padovanC_def, sub_eq_zero]
  have hdiv :
      23 * ((x ^ 2 + x) / (3 * x ^ 2 - 1)) ^ 3 - 23 * ((x ^ 2 + x) / (3 * x ^ 2 - 1)) ^ 2 +
        6 * ((x ^ 2 + x) / (3 * x ^ 2 - 1)) =
      (23 * (x ^ 2 + x) ^ 3 - 23 * (x ^ 2 + x) ^ 2 * (3 * x ^ 2 - 1) +
        6 * (x ^ 2 + x) * (3 * x ^ 2 - 1) ^ 2) / (3 * x ^ 2 - 1) ^ 3 := by
    field_simp [hden]
  rw [hdiv, div_eq_one_iff_eq (pow_ne_zero 3 hden)]
  have hx0 : x ^ 3 - x - 1 = 0 := by linear_combination hx
  linear_combination -(19 * x ^ 3 + 15 * x ^ 2 + 5 * x + 1) * hx0

/-- Injectivity of `padovanC` on distinct roots of $X^3 - X - 1$. -/
theorem padovanC_inj_of_cube_eq {x y : ℂ} (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1)
    (hxy : x ≠ y) : padovanC x ≠ padovanC y := by
  intro heq
  have hxden := (padovanC_root_of_cube_eq hx).1
  have hyden := (padovanC_root_of_cube_eq hy).1
  rw [padovanC_def, padovanC_def, div_eq_div_iff hxden hyden] at heq
  have hfac : (y - x) * (x + y + 1 + 3 * x * y) = 0 := by linear_combination heq
  have hlin1 : x + y + 1 + 3 * x * y = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hxy.symm)
  have hcube : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0 := by linear_combination hx - hy
  have hquad : x ^ 2 + x * y + y ^ 2 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcube).resolve_left (sub_ne_zero.mpr hxy))
  have hxy_prod : x * y = (x + y) ^ 2 - 1 := by linear_combination -hquad
  have hs_eq : (3 * (x + y) - 2) * (x + y + 1) = 0 := by
    linear_combination hlin1 - 3 * hxy_prod
  rcases mul_eq_zero.mp hs_eq with h1 | h2
  · have hs : x + y = 2 / 3 := by linear_combination h1 / 3
    have hp : x * y = -5 / 9 := by rw [hxy_prod, hs]; norm_num
    have hsum_cube : x ^ 3 + y ^ 3 = (x + y) ^ 3 - 3 * (x * y) * (x + y) := by ring
    have hsum2 : x + 1 + (y + 1) = x + y + 2 := by ring
    rw [hx, hy, hsum2, hs, hp] at hsum_cube
    norm_num at hsum_cube
  · have hs : x + y = -1 := by linear_combination h2
    have hp : x * y = 0 := by rw [hxy_prod, hs]; norm_num
    rcases mul_eq_zero.mp hp with rfl | rfl
    · norm_num at hx
    · norm_num at hy

/-- Nonvanishing of $3 x^2 - 1$ for any root of $X^3 = X + 1$. -/
theorem three_mul_sq_sub_one_ne_zero_of_cube_eq {x : ℂ} (hx : x ^ 3 = x + 1) :
    3 * x ^ 2 - 1 ≠ 0 :=
  (padovanC_root_of_cube_eq hx).1

/-- Root relation $23 c_\alpha^3 - 23 c_\alpha^2 + 6 c_\alpha - 1 = 0$. -/
theorem padovanC_cube_alpha :
    23 * (padovanC plasticAlpha) ^ 3 - 23 * (padovanC plasticAlpha) ^ 2 +
      6 * padovanC plasticAlpha - 1 = 0 :=
  (padovanC_root_of_cube_eq (by exact_mod_cast plasticAlpha_cube)).2

/-- Root relation $23 c_\beta^3 - 23 c_\beta^2 + 6 c_\beta - 1 = 0$. -/
theorem padovanC_cube_beta :
    23 * (padovanC padovanBeta) ^ 3 - 23 * (padovanC padovanBeta) ^ 2 +
      6 * padovanC padovanBeta - 1 = 0 :=
  (padovanC_root_of_cube_eq padovanBeta_cube).2

/-- Root relation $23 c_\gamma^3 - 23 c_\gamma^2 + 6 c_\gamma - 1 = 0$. -/
theorem padovanC_cube_gamma :
    23 * (padovanC padovanGamma) ^ 3 - 23 * (padovanC padovanGamma) ^ 2 +
      6 * padovanC padovanGamma - 1 = 0 :=
  (padovanC_root_of_cube_eq padovanGamma_cube).2

/-- Conjugation symmetry $c_\gamma = \overline{c_\beta}$. -/
theorem padovanC_gamma_eq_star : padovanC padovanGamma = star (padovanC padovanBeta) := by
  simp [padovanC_def, padovanGamma_eq_star]

/-- Distinctness $c_\alpha \ne c_\beta$. -/
theorem padovanC_alpha_ne_beta : padovanC plasticAlpha ≠ padovanC padovanBeta :=
  padovanC_inj_of_cube_eq (by exact_mod_cast plasticAlpha_cube) padovanBeta_cube
    plasticAlpha_ne_padovanBeta

/-- Distinctness $c_\alpha \ne c_\gamma$. -/
theorem padovanC_alpha_ne_gamma : padovanC plasticAlpha ≠ padovanC padovanGamma :=
  padovanC_inj_of_cube_eq (by exact_mod_cast plasticAlpha_cube) padovanGamma_cube
    plasticAlpha_ne_padovanGamma

/-- Distinctness $c_\beta \ne c_\gamma$. -/
theorem padovanC_beta_ne_gamma : padovanC padovanBeta ≠ padovanC padovanGamma :=
  padovanC_inj_of_cube_eq padovanBeta_cube padovanGamma_cube padovanBeta_ne_padovanGamma

/-- Complex splitting of $23 X^3 - 23 X^2 + 6 X - 1$. -/
theorem cPoly_map_complex_splits :
    cPoly.map (algebraMap ℚ ℂ) =
      C 23 * (X - C (padovanC plasticAlpha)) * (X - C (padovanC padovanBeta)) *
        (X - C (padovanC padovanGamma)) := by
  let P : ℂ[X] := cPoly.map (algebraMap ℚ ℂ)
  have hP_ne : P ≠ 0 := Polynomial.map_ne_zero cPoly_irreducible.ne_zero
  have hP_deg : P.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), natDegree_cPoly]
  have hP_lc : P.leadingCoeff = 23 := by
    rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective _), leadingCoeff_cPoly]
    norm_num
  have hP_eval : ∀ z : ℂ, P.eval z = 23 * z ^ 3 - 23 * z ^ 2 + 6 * z - 1 := by
    intro z
    simp [P, cPoly_def]
  have hroot_mem : ∀ z ∈ ({padovanC plasticAlpha, padovanC padovanBeta, padovanC padovanGamma} :
      Finset ℂ), z ∈ P.roots := by
    intro z hz
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact padovanC_cube_alpha
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact padovanC_cube_beta
      · rw [Finset.mem_singleton.mp hz]
        exact padovanC_cube_gamma
  let S : Multiset ℂ := {padovanC plasticAlpha, padovanC padovanBeta, padovanC padovanGamma}
  have hS_nodup : S.Nodup := by
    simp [S, padovanC_alpha_ne_beta, padovanC_alpha_ne_gamma, padovanC_beta_ne_gamma]
  have hS_le : S ≤ P.roots := by
    refine (Multiset.le_iff_subset hS_nodup).mpr fun z hz ↦ hroot_mem z ?_
    simpa [S] using hz
  have hP_card : P.roots.card ≤ 3 := (Polynomial.card_roots' P).trans_eq hP_deg
  have hS_card : S.card = 3 := by simp [S]
  have hroots_eq : P.roots = S :=
    (Multiset.eq_of_le_of_card_le hS_le (hP_card.trans_eq hS_card.symm)).symm
  have hsplits : P.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots_eq, hS_card, hP_deg]
  have hfac := hsplits.eq_prod_roots
  rw [hP_lc, hroots_eq] at hfac
  simpa [S, P, mul_assoc] using hfac

/-- Product relation $c_\alpha c_\beta c_\gamma = 1/23$. -/
theorem prod_padovanC_eq :
    padovanC plasticAlpha * padovanC padovanBeta * padovanC padovanGamma = 1 / 23 := by
  have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) cPoly_map_complex_splits
  have hlhs : (cPoly.map (algebraMap ℚ ℂ)).eval 0 = -1 := by
    simp [cPoly_def]
  rw [hlhs] at h0
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub] at h0
  linear_combination h0 / 23

/-- Upper bound $\|c_\beta\| < 0.25$. -/
theorem norm_padovanC_padovanBeta_lt : ‖padovanC padovanBeta‖ < 0.25 := by
  have hnormSq : Complex.normSq (padovanC padovanBeta) = (23 * plasticC)⁻¹ := by
    have hmul : (padovanC padovanBeta * padovanC padovanGamma).re =
        Complex.normSq (padovanC padovanBeta) := by
      rw [padovanC_gamma_eq_star, Complex.star_def, Complex.mul_conj]
      simp
    have hcα_re : (padovanC plasticAlpha).re = plasticC := by
      rw [← ofReal_plasticC]
      rfl
    have hcα_im : (padovanC plasticAlpha).im = 0 := by
      rw [← ofReal_plasticC]
      rfl
    have hprod : plasticC * (padovanC padovanBeta * padovanC padovanGamma).re = 1 / 23 := by
      have hre := congrArg Complex.re prod_padovanC_eq
      rw [mul_assoc] at hre
      rw [Complex.mul_re, hcα_re, hcα_im, zero_mul, sub_zero] at hre
      simpa using hre
    rw [hmul] at hprod
    apply eq_inv_of_mul_eq_one_right
    linarith
  have hsq : ‖padovanC padovanBeta‖ ^ 2 < 0.25 ^ 2 := by
    rw [Complex.sq_norm, hnormSq]
    have hpos : 0 < 23 * plasticC := by linarith [plasticC_bounds.1]
    rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith [plasticC_bounds.1]
  nlinarith [norm_nonneg (padovanC padovanBeta)]

/-- Upper bound $\|c_\gamma\| < 0.25$. -/
theorem norm_padovanC_padovanGamma_lt : ‖padovanC padovanGamma‖ < 0.25 := by
  simpa [padovanC_gamma_eq_star] using norm_padovanC_padovanBeta_lt

/-! ### Cubic Field $\mathbb{Q}(\alpha)$ and Exact Weil Heights -/

/-- The cubic number field $E = \mathbb{Q}(\alpha) \subseteq \mathbb{R}$ generated by the
plastic number $\alpha$. -/
noncomputable def plasticField : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {plasticAlpha}

/-- Defining formula for `plasticField`. -/
theorem plasticField_def : plasticField = IntermediateField.adjoin ℚ {plasticAlpha} := by rfl

/-- Membership $\alpha \in \mathbb{Q}(\alpha)$. -/
theorem plasticAlpha_mem_plasticField : plasticAlpha ∈ plasticField :=
  IntermediateField.subset_adjoin ℚ {plasticAlpha} rfl

/-- Membership $c_\alpha \in \mathbb{Q}(\alpha)$. -/
theorem plasticC_mem_plasticField : plasticC ∈ plasticField := by
  rw [plasticC_def]
  exact div_mem (add_mem (pow_mem plasticAlpha_mem_plasticField 2) plasticAlpha_mem_plasticField)
    (sub_mem (mul_mem (algebraMap_mem plasticField 3) (pow_mem plasticAlpha_mem_plasticField 2))
      (one_mem plasticField))

/-- Minimal polynomial of $\alpha$ over $\mathbb{Q}$ is $X^3 - X - 1$. -/
theorem minpoly_plasticAlpha : minpoly ℚ plasticAlpha = phiPoly := by
  refine (minpoly.eq_of_irreducible_of_monic phiPoly_irreducible ?_ phiPoly_monic).symm
  simp [phiPoly_def]
  linarith [plasticAlpha_cube]

/-- Algebraicity / integrality of $\alpha$ over $\mathbb{Q}$. -/
theorem isIntegral_plasticAlpha : IsIntegral ℚ plasticAlpha :=
  ⟨phiPoly, phiPoly_monic, by
    simp [phiPoly_def]
    linarith [plasticAlpha_cube]⟩

/-- Finite-dimensionality of $\mathbb{Q}(\alpha)$ over $\mathbb{Q}$. -/
scoped instance instFiniteDimensionalPlasticField : FiniteDimensional ℚ plasticField :=
  IntermediateField.adjoin.finiteDimensional isIntegral_plasticAlpha

/-- Degree $[\mathbb{Q}(\alpha) : \mathbb{Q}] = 3$. -/
theorem finrank_plasticField : Module.finrank ℚ plasticField = 3 := by
  rw [plasticField_def, IntermediateField.adjoin.finrank isIntegral_plasticAlpha,
    minpoly_plasticAlpha, natDegree_phiPoly]

private theorem primitiveMinpoly_plasticAlpha :
    TauCeti.primitiveMinpoly plasticAlpha = phiPolyInt := by
  refine TauCeti.primitiveMinpoly_eq_of_irreducible phiPolyInt_irreducible ?_ ?_
  · have hm : phiPolyInt.Monic := by
      rw [phiPolyInt_def]
      have h : (X ^ 3 - X - 1 : ℤ[X]) = X ^ 3 - (X + 1) := by ring
      rw [h]
      monicity!
    rw [hm.leadingCoeff]
    exact one_pos
  · simp [phiPolyInt_def]
    linarith [plasticAlpha_cube]

private theorem plasticC_root_real :
    23 * plasticC ^ 3 - 23 * plasticC ^ 2 + 6 * plasticC - 1 = 0 := by
  have h0 := padovanC_cube_alpha
  rw [← ofReal_plasticC] at h0
  have hre := congrArg Complex.re h0
  norm_cast at hre

private theorem plasticC_root_cPolyInt : aeval plasticC cPolyInt = 0 := by
  rw [cPolyInt_def]
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]
  exact plasticC_root_real

private theorem primitiveMinpoly_plasticC :
    TauCeti.primitiveMinpoly plasticC = cPolyInt := by
  refine TauCeti.primitiveMinpoly_eq_of_irreducible cPolyInt_irreducible ?_ plasticC_root_cPolyInt
  rw [leadingCoeff_cPolyInt]
  decide

/-- Exact absolute logarithmic Weil height $h(\alpha) = (\log \alpha) / 3$. -/
theorem absLogHeight₁_plasticAlpha :
    NumberField.absLogHeight₁ plasticAlpha = Real.log plasticAlpha / 3 := by
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ plasticAlpha
  rw [minpoly_plasticAlpha, natDegree_phiPoly] at hlog
  have hM : TauCeti.mahlerMeasure plasticAlpha = plasticAlpha := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, primitiveMinpoly_plasticAlpha]
    have hlc : phiPolyInt.leadingCoeff = 1 := by
      have h : phiPolyInt = X ^ 3 - (X + 1) := by rw [phiPolyInt_def]; ring
      rw [h]
      exact (by monicity! : (X ^ 3 - (X + 1) : ℤ[X]).Monic).leadingCoeff
    rw [hlc, Int.cast_one, one_mul, minpoly_plasticAlpha, Polynomial.aroots_def, phiPoly_splits]
    have hp1 : (X - C (plasticAlpha : ℂ)) * (X - C padovanBeta) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hroots :
        ((X - C (plasticAlpha : ℂ)) * (X - C padovanBeta) * (X - C padovanGamma)).roots =
          {(plasticAlpha : ℂ), padovanBeta, padovanGamma} := by
      rw [Polynomial.roots_mul (mul_ne_zero hp1 (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_mul hp1]
      simp [Polynomial.roots_X_sub_C]
    rw [hroots]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    have hα_max : max 1 ‖(plasticAlpha : ℂ)‖ = plasticAlpha := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos plasticAlpha_pos]
      exact max_eq_right one_lt_plasticAlpha.le
    have hβ_max : max 1 ‖padovanBeta‖ = 1 :=
      max_eq_left (norm_padovanBeta_lt.le.trans (by norm_num))
    have hγ_max : max 1 ‖padovanGamma‖ = 1 :=
      max_eq_left (norm_padovanGamma_lt.le.trans (by norm_num))
    rw [hα_max, hβ_max, hγ_max, mul_one, mul_one]
  rw [hM] at hlog
  norm_num at hlog
  linarith

/-- Exact absolute logarithmic Weil height $h(c_\alpha) = (\log 23) / 3$. -/
theorem absLogHeight₁_plasticC :
    NumberField.absLogHeight₁ plasticC = Real.log 23 / 3 := by
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ plasticC
  have hdeg : (minpoly ℚ plasticC).natDegree = 3 := by
    rw [← TauCeti.natDegree_primitiveMinpoly plasticC,
      primitiveMinpoly_plasticC, natDegree_cPolyInt]
  rw [hdeg] at hlog
  have hM : TauCeti.mahlerMeasure plasticC = 23 := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, primitiveMinpoly_plasticC,
      leadingCoeff_cPolyInt]
    have hmap_min :
        (minpoly ℚ plasticC).map (algebraMap ℚ ℂ) =
          (X - C (padovanC plasticAlpha)) * (X - C (padovanC padovanBeta)) *
            (X - C (padovanC padovanGamma)) := by
      have hrootQ : aeval plasticC cPoly = 0 := by
        rw [cPoly_def]
        simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]
        exact plasticC_root_real
      have hc := TauCeti.map_primitiveMinpoly (F := ℝ) (x := plasticC)
        ⟨cPoly, cPoly_irreducible.ne_zero, hrootQ⟩
      rw [primitiveMinpoly_plasticC, leadingCoeff_cPolyInt, cPolyInt_map_rat] at hc
      have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hc
      rw [Polynomial.map_mul, Polynomial.map_C, cPoly_map_complex_splits] at hmap
      have h23c : (algebraMap ℚ ℂ) ((23 : ℤ) : ℚ) = 23 := by norm_num
      rw [h23c] at hmap
      have h23 : (23 : ℂ) ≠ 0 := by norm_num
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h23) (by simpa [mul_assoc] using hmap.symm)
    rw [Polynomial.aroots_def, hmap_min]
    have hp1 : (X - C (padovanC plasticAlpha)) * (X - C (padovanC padovanBeta)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hroots :
        ((X - C (padovanC plasticAlpha)) * (X - C (padovanC padovanBeta)) *
          (X - C (padovanC padovanGamma))).roots =
          {padovanC plasticAlpha, padovanC padovanBeta, padovanC padovanGamma} := by
      rw [Polynomial.roots_mul (mul_ne_zero hp1 (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_mul hp1]
      simp [Polynomial.roots_X_sub_C]
    rw [hroots]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    have hcα_max : max 1 ‖padovanC plasticAlpha‖ = 1 := by
      rw [← ofReal_plasticC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos plasticC_pos]
      exact max_eq_left plasticC_lt_one.le
    have hcβ_max : max 1 ‖padovanC padovanBeta‖ = 1 :=
      max_eq_left (norm_padovanC_padovanBeta_lt.le.trans (by norm_num))
    have hcγ_max : max 1 ‖padovanC padovanGamma‖ = 1 :=
      max_eq_left (norm_padovanC_padovanGamma_lt.le.trans (by norm_num))
    rw [hcα_max, hcβ_max, hcγ_max]
    norm_num
  rw [hM] at hlog
  norm_num at hlog
  linarith

/-- Triangle height bound $h(m / c_\alpha) \le \log m + (\log 23) / 3$ for $m \in \mathbb{N}$. -/
theorem absLogHeight₁_natCast_div_plasticC_le (m : ℕ) :
    NumberField.absLogHeight₁ ((m : ℝ) / plasticC) ≤ Real.log m + Real.log 23 / 3 := by
  have hm_alg : IsAlgebraic ℚ (m : ℝ) := isAlgebraic_natCast m
  have hc_alg : IsAlgebraic ℚ plasticC :=
    ⟨cPoly, cPoly_irreducible.ne_zero, by
      rw [cPoly_def]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]
      exact plasticC_root_real⟩
  have hmul := NumberField.absLogHeight₁_mul_le hm_alg hc_alg.inv
  rw [NumberField.absLogHeight₁_natCast, NumberField.absLogHeight₁_inv, absLogHeight₁_plasticC]
    at hmul
  simpa [div_eq_mul_inv] using hmul

end Papers.arxiv_2605_23084
