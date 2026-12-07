module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Partial-Fraction Expansion and Arithmetic Bounds for the Centered Rational Integrand

This module formalizes the centered complex segment integral, the rational integrand $R_n(z)$,
its polynomial quotient $P_n(z) \in \mathbb{Z}[z^2]$ and Laurent/partial-fraction coefficients
$A_j(n) \in \mathbb{Q}$, the partial-fraction and shifted polynomial expansions, and the
Gaussian-integer divisibility bounds from lines 23--176 of Yufei Bai, *The irrationality measure
of $\arctan(1/2)$ is at most $8.585166$* (`arXiv:2608.19782v1`).

## Main declarations

- `segmentIntegral`: contour integration along `[a, b]` (`segmentIntegral_vertical`).
- `numPoly`, `denPoly`: $X^{2n}(X^4 + 30X^2 + 289)^{2n}$ and $(289 - X^2)^{3n+1}$
  (`map_numPoly_complex`, `map_numPoly_quad_complex`, `map_denPoly_complex`).
- `origIntegrand`, `integrandR`, `origTestIntegral`, `testIntegral`: unshifted and centered
  integrands and test integrals (`origTestIntegral_eq_testIntegral`, `integrandR_neg`).
- `quotPoly`, `remPoly`: Euclidean quotient $P_n \in \mathbb{Z}[X^2]$ of degree $4n - 2$ ($n \ge 1$)
  and remainder (`numPoly_eq_denPoly_mul_quotPoly_add_remPoly`, `natDegree_quotPoly`,
  `exists_even_quotPoly`).
- `coeffA`: Laurent coefficients $A_j(n) \in \mathbb{Q}$ at $x = -17$
  (`numPoly_map_rat_eq_partial_fractions`, `integrandR_eq_partial_fractions`,
  `quotPoly_map_rat_eq_shifted_sum`, `quotPoly_eval_eq_shifted_sum`).
- `exists_int_coeffA_scaled`, `exists_int_seventeen_mul_zpow_coeffA`: Gaussian-integer Leibniz
  divisibility bounds for $A_j(n)$.

## Source correspondence

- `main.tex`, lines 23--30, Eq. (1): `origIntegrand`, `integrandR`, `origTestIntegral`,
  `testIntegral`, `origIntegrand_add_seventeen`, `origTestIntegral_eq_testIntegral`,
  `segmentIntegral_vertical`.
- `main.tex`, lines 32--41, Eq. (2)--(3): `numPoly`, `denPoly`, `integrandR_neg`,
  `map_numPoly_complex`, `map_denPoly_complex`, `quotPoly`, `remPoly`, `natDegree_quotPoly`,
  `exists_even_quotPoly`, `coeffA`, `numPoly_map_rat_eq_partial_fractions`,
  `integrandR_eq_partial_fractions`.
- `main.tex`, lines 43--176, Lemma 1, Eq. (4) & Eq. (20): `exists_int_coeffA_scaled`,
  `exists_int_seventeen_mul_zpow_coeffA`, `quotPoly_map_rat_eq_shifted_sum`,
  `quotPoly_eval_eq_shifted_sum`; line 184: `map_numPoly_quad_complex`.

## Formalization Notes

- Degree domain guard (`main.tex`, line 41): at $n = 0$, $P_0(x) = 0$ (`quotPoly_zero`), whose
  degree is $-\infty$ rather than $4n - 2 = -2$. Accordingly, `natDegree_quotPoly` explicitly
  assumes `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2608_19782

open Complex MeasureTheory Polynomial

/-! ### Complex segment integration and centered test integrals -/

/-- Complex line integral of `f` along the directed affine segment from `a` to `b`. -/
@[expose]
noncomputable def segmentIntegral (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (b - a) * f ((1 - (t : ℂ)) * a + (t : ℂ) * b)

/-- Explicit unfolding of `segmentIntegral` as an interval integral over `[0, 1]`. -/
theorem segmentIntegral_def (f : ℂ → ℂ) (a b : ℂ) :
    segmentIntegral f a b = ∫ t in (0 : ℝ)..1, (b - a) * f ((1 - (t : ℂ)) * a + (t : ℂ) * b) := rfl

@[simp, grind =] theorem segmentIntegral_zero (a b : ℂ) : segmentIntegral (fun _ ↦ 0) a b = 0 := by
  simp [segmentIntegral]
@[simp, grind =] theorem segmentIntegral_same (f : ℂ → ℂ) (a : ℂ) : segmentIntegral f a a = 0 := by
  simp [segmentIntegral]

/-- Constant complex factors pull out of `segmentIntegral`. -/
theorem segmentIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    segmentIntegral (fun z ↦ c * f z) a b = c * segmentIntegral f a b := by
  unfold segmentIntegral; rw [show (fun t : ℝ ↦ (b - a) * (c * f ((1 - (t : ℂ)) * a + (t : ℂ) * b)))
    = fun t : ℝ ↦ c * ((b - a) * f ((1 - (t : ℂ)) * a + (t : ℂ) * b)) by ext t; ring,
    intervalIntegral.integral_const_mul]

/-- Negation commutes with `segmentIntegral`. -/
@[simp] theorem segmentIntegral_neg (f : ℂ → ℂ) (a b : ℂ) :
    segmentIntegral (fun z ↦ -f z) a b = -segmentIntegral f a b := by
  simpa using segmentIntegral_const_mul (-1) f a b

/-- Addition of functions integrable along the segment commutes with `segmentIntegral`. -/
theorem segmentIntegral_add {f g : ℂ → ℂ} {a b : ℂ}
    (hf : IntervalIntegrable (fun t : ℝ ↦ f ((1 - (t : ℂ)) * a + (t : ℂ) * b)) volume 0 1)
    (hg : IntervalIntegrable (fun t : ℝ ↦ g ((1 - (t : ℂ)) * a + (t : ℂ) * b)) volume 0 1) :
    segmentIntegral (fun z ↦ f z + g z) a b = segmentIntegral f a b + segmentIntegral g a b := by
  unfold segmentIntegral; rw [show (fun t : ℝ ↦ (b - a) * (f ((1 - (t : ℂ)) * a + (t : ℂ) * b) +
        g ((1 - (t : ℂ)) * a + (t : ℂ) * b))) =
      fun t : ℝ ↦ (b - a) * f ((1 - (t : ℂ)) * a + (t : ℂ) * b) +
        (b - a) * g ((1 - (t : ℂ)) * a + (t : ℂ) * b) by ext t; ring,
    intervalIntegral.integral_add (hf.const_mul (b - a)) (hg.const_mul (b - a))]

/-- Subtraction of functions integrable along the segment commutes with `segmentIntegral`. -/
theorem segmentIntegral_sub {f g : ℂ → ℂ} {a b : ℂ}
    (hf : IntervalIntegrable (fun t : ℝ ↦ f ((1 - (t : ℂ)) * a + (t : ℂ) * b)) volume 0 1)
    (hg : IntervalIntegrable (fun t : ℝ ↦ g ((1 - (t : ℂ)) * a + (t : ℂ) * b)) volume 0 1) :
    segmentIntegral (fun z ↦ f z - g z) a b = segmentIntegral f a b - segmentIntegral g a b := by
  simp_rw [sub_eq_add_neg]; rw [segmentIntegral_add hf hg.neg, segmentIntegral_neg]

/-- Finite sums of functions integrable along the segment commute with `segmentIntegral`. -/
theorem segmentIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {a b : ℂ}
    (hf : ∀ i ∈ s,
      IntervalIntegrable (fun t : ℝ ↦ f i ((1 - (t : ℂ)) * a + (t : ℂ) * b)) volume 0 1) :
    segmentIntegral (fun z ↦ ∑ i ∈ s, f i z) a b = ∑ i ∈ s, segmentIntegral (f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfn : (fun t : ℝ ↦ ∑ j ∈ s, f j ((1 - (t : ℂ)) * a + (t : ℂ) * b)) =
        ∑ j ∈ s, fun t : ℝ ↦ f j ((1 - (t : ℂ)) * a + (t : ℂ) * b) := by ext t; simp
    simp only [Finset.sum_insert hi]; rw [segmentIntegral_add (hf i (Finset.mem_insert_self i s))
      (hfn ▸ IntervalIntegrable.sum s hfs), ih hfs]

/-- Translation invariance of `segmentIntegral` under `z ↦ z + w`. -/
theorem segmentIntegral_translate (f : ℂ → ℂ) (a b w : ℂ) :
    segmentIntegral (fun z ↦ f (z + w)) a b = segmentIntegral f (a + w) (b + w) := by
  unfold segmentIntegral; congr 1; ext t; dsimp only
  rw [show (1 - (t : ℂ)) * a + (t : ℂ) * b + w =
    (1 - (t : ℂ)) * (a + w) + (t : ℂ) * (b + w) by ring]; ring

/-- Parameterization of `segmentIntegral` along the vertical segment from `c - 4i` to `c + 4i`. -/
theorem segmentIntegral_vertical (f : ℂ → ℂ) (c : ℝ) :
    segmentIntegral f ((c : ℂ) - 4 * Complex.I) ((c : ℂ) + 4 * Complex.I) =
      Complex.I * ∫ t in (-4 : ℝ)..4, f ((c : ℂ) + (t : ℂ) * Complex.I) := by
  unfold segmentIntegral
  have hlin : (fun t : ℝ ↦ (((c : ℂ) + 4 * I) - ((c : ℂ) - 4 * I)) *
        f ((1 - (t : ℂ)) * ((c : ℂ) - 4 * I) + (t : ℂ) * ((c : ℂ) + 4 * I))) =
      fun t : ℝ ↦ (8 * I) * f ((c : ℂ) + ((8 * t + (-4) : ℝ) : ℂ) * I) := by
    ext t; rw [show (1 - (t : ℂ)) * ((c : ℂ) - 4 * I) + (t : ℂ) * ((c : ℂ) + 4 * I) =
      (c : ℂ) + ((8 * t + (-4) : ℝ) : ℂ) * I by push_cast; ring]; ring
  rw [hlin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ f ((c : ℂ) + (u : ℂ) * I))
      (by norm_num : (8 : ℝ) ≠ 0) (-4 : ℝ),
    show (8 : ℝ) * 0 + -4 = -4 by norm_num, show (8 : ℝ) * 1 + -4 = 4 by norm_num,
    Complex.real_smul]; push_cast; ring

/-! ### Numerator and denominator polynomials and rational integrands -/

/-- The integer numerator polynomial $X^{2n}(X^4 + 30X^2 + 289)^{2n}$ of the centered integrand. -/
@[expose]
noncomputable def numPoly (n : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (2 * n) * (Polynomial.X ^ 4 + 30 * Polynomial.X ^ 2 + 289) ^ (2 * n)

/-- Explicit formula for `numPoly`. -/
theorem numPoly_def (n : ℕ) : numPoly n =
    Polynomial.X ^ (2 * n) * (Polynomial.X ^ 4 + 30 * Polynomial.X ^ 2 + 289) ^ (2 * n) := rfl
@[simp, grind =] theorem numPoly_zero : numPoly 0 = 1 := by simp [numPoly]

/-- The integer denominator polynomial $(289 - X^2)^{3n+1}$ of the centered integrand. -/
@[expose]
noncomputable def denPoly (n : ℕ) : Polynomial ℤ := (289 - Polynomial.X ^ 2) ^ (3 * n + 1)

/-- Explicit formula for `denPoly`. -/
theorem denPoly_def (n : ℕ) : denPoly n = (289 - Polynomial.X ^ 2) ^ (3 * n + 1) := rfl
@[simp, grind =] theorem denPoly_zero : denPoly 0 = 289 - Polynomial.X ^ 2 := by simp [denPoly]

/-- Linear factorization of `numPoly n` in `ℂ[X]` into five root factors of multiplicity `2 * n`. -/
theorem map_numPoly_complex (n : ℕ) : (numPoly n).map (Int.castRingHom ℂ) =
    Polynomial.X ^ (2 * n) * (Polynomial.X + 1 + 4 * Polynomial.C Complex.I) ^ (2 * n) *
      (Polynomial.X + 1 - 4 * Polynomial.C Complex.I) ^ (2 * n) *
      (Polynomial.X - 1 + 4 * Polynomial.C Complex.I) ^ (2 * n) *
      (Polynomial.X - 1 - 4 * Polynomial.C Complex.I) ^ (2 * n) := by
  have hI2 : (C I) ^ 2 = (-1 : ℂ[X]) := by rw [← C_pow, I_sq, map_neg, map_one]
  have hq : (X ^ 4 + 30 * X ^ 2 + 289 : ℂ[X]) =
      (X + 1 + 4 * C I) * (X + 1 - 4 * C I) * (X - 1 + 4 * C I) * (X - 1 - 4 * C I) := by
    calc (X ^ 4 + 30 * X ^ 2 + 289 : ℂ[X]) =
        (X ^ 2 + 2 * X + 1 - 16 * (C I) ^ 2) * (X ^ 2 - 2 * X + 1 - 16 * (C I) ^ 2) := by
          rw [hI2]; ring
      _ = _ := by ring
  simp only [numPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_ofNat, hq, mul_pow, mul_assoc]

/-- Quadratic factorization of `numPoly n` in `ℂ[X]` as
$X^{2n}(X^2 + (15 - 8i))^{2n}(X^2 + (15 + 8i))^{2n}$. -/
theorem map_numPoly_quad_complex (n : ℕ) : (numPoly n).map (Int.castRingHom ℂ) =
    Polynomial.X ^ (2 * n) * (Polynomial.X ^ 2 + (15 - 8 * Polynomial.C Complex.I)) ^ (2 * n) *
      (Polynomial.X ^ 2 + (15 + 8 * Polynomial.C Complex.I)) ^ (2 * n) := by
  have hI2 : (C I) ^ 2 = (-1 : ℂ[X]) := by rw [← C_pow, I_sq, map_neg, map_one]
  have hq : (X ^ 4 + 30 * X ^ 2 + 289 : ℂ[X]) =
      (X ^ 2 + (15 - 8 * C I)) * (X ^ 2 + (15 + 8 * C I)) := by linear_combination 64 * hI2
  simp only [numPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_ofNat, hq, mul_pow, mul_assoc]

/-- Factorization of `denPoly n` in `ℂ[X]` as $(17 + X)^{3n+1}(17 - X)^{3n+1}$. -/
theorem map_denPoly_complex (n : ℕ) : (denPoly n).map (Int.castRingHom ℂ) =
    (17 + Polynomial.X) ^ (3 * n + 1) * (17 - Polynomial.X) ^ (3 * n + 1) := by
  simp only [denPoly, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_ofNat,
    Polynomial.map_X, ← mul_pow]; congr 1; ring

/-- The centered rational integrand $R_n(z)$ with poles at $z = \pm 17$. -/
@[expose]
noncomputable def integrandR (n : ℕ) (z : ℂ) : ℂ :=
  (z ^ (2 * n) * (z + 1 + 4 * Complex.I) ^ (2 * n) * (z + 1 - 4 * Complex.I) ^ (2 * n) *
    (z - 1 + 4 * Complex.I) ^ (2 * n) * (z - 1 - 4 * Complex.I) ^ (2 * n)) /
    ((17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n + 1))

/-- Explicit formula for `integrandR`. -/
theorem integrandR_def (n : ℕ) (z : ℂ) : integrandR n z =
    (z ^ (2 * n) * (z + 1 + 4 * Complex.I) ^ (2 * n) * (z + 1 - 4 * Complex.I) ^ (2 * n) *
      (z - 1 + 4 * Complex.I) ^ (2 * n) * (z - 1 - 4 * Complex.I) ^ (2 * n)) /
      ((17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n + 1)) := rfl

/-- The unshifted rational integrand before centering via $z \mapsto z + 17$. -/
@[expose]
noncomputable def origIntegrand (n : ℕ) (z : ℂ) : ℂ :=
  ((z - 17) ^ (2 * n) * (z - 16 - 4 * Complex.I) ^ (2 * n) *
    (z - 16 + 4 * Complex.I) ^ (2 * n) * (z - 18 - 4 * Complex.I) ^ (2 * n) *
    (z - 18 + 4 * Complex.I) ^ (2 * n)) / (z ^ (3 * n + 1) * (34 - z) ^ (3 * n + 1))

/-- Explicit formula for `origIntegrand`. -/
theorem origIntegrand_def (n : ℕ) (z : ℂ) : origIntegrand n z =
    ((z - 17) ^ (2 * n) * (z - 16 - 4 * Complex.I) ^ (2 * n) *
      (z - 16 + 4 * Complex.I) ^ (2 * n) * (z - 18 - 4 * Complex.I) ^ (2 * n) *
      (z - 18 + 4 * Complex.I) ^ (2 * n)) / (z ^ (3 * n + 1) * (34 - z) ^ (3 * n + 1)) := rfl

/-- `integrandR n z` is the ratio of `numPoly n` and `denPoly n` evaluated at `z`. -/
theorem integrandR_eq_eval_div (n : ℕ) (z : ℂ) : integrandR n z =
    Polynomial.eval₂ (Int.castRingHom ℂ) z (numPoly n) /
      Polynomial.eval₂ (Int.castRingHom ℂ) z (denPoly n) := by
  rw [← eval_map, ← eval_map, map_numPoly_complex, map_denPoly_complex]; simp [integrandR]

/-- Shifting `origIntegrand n` by `+ 17` yields the centered integrand `integrandR n`. -/
theorem origIntegrand_add_seventeen (n : ℕ) (z : ℂ) :
    origIntegrand n (z + 17) = integrandR n z := by
  unfold origIntegrand integrandR; congr 1 <;> ring

/-- Even symmetry $R_n(-z) = R_n(z)$ of the centered integrand. -/
@[simp, grind =] theorem integrandR_neg (n : ℕ) (z : ℂ) : integrandR n (-z) = integrandR n z := by
  rw [integrandR_eq_eval_div, integrandR_eq_eval_div]
  have h1 : ((-z) ^ 2 : ℂ) = z ^ 2 := by ring
  have h3 : ((-z) ^ (2 * n) : ℂ) = z ^ (2 * n) := by rw [pow_mul, pow_mul, h1]
  simp only [numPoly, denPoly, eval₂_mul, eval₂_pow, eval₂_add, eval₂_sub, eval₂_X, eval₂_ofNat,
    h1, show ((-z) ^ 4 : ℂ) = z ^ 4 by ring, h3]

/-- The original unshifted test integral from $16 - 4i$ to $16 + 4i$. -/
@[expose]
noncomputable def origTestIntegral (n : ℕ) : ℂ :=
  segmentIntegral (origIntegrand n) (16 - 4 * Complex.I) (16 + 4 * Complex.I)

/-- Explicit formula for `origTestIntegral`. -/
theorem origTestIntegral_def (n : ℕ) : origTestIntegral n =
    segmentIntegral (origIntegrand n) (16 - 4 * Complex.I) (16 + 4 * Complex.I) := rfl

/-- The centered test integral $I_n$ from $-1 - 4i$ to $-1 + 4i$. -/
@[expose]
noncomputable def testIntegral (n : ℕ) : ℂ :=
  segmentIntegral (integrandR n) (-1 - 4 * Complex.I) (-1 + 4 * Complex.I)

/-- Explicit formula for `testIntegral`. -/
theorem testIntegral_def (n : ℕ) : testIntegral n =
    segmentIntegral (integrandR n) (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) := rfl

/-- Equality of the unshifted and centered test integrals via $z \mapsto z + 17$. -/
theorem origTestIntegral_eq_testIntegral (n : ℕ) : origTestIntegral n = testIntegral n := by
  unfold origTestIntegral testIntegral; rw [show integrandR n = fun z ↦ origIntegrand n (z + 17)
    from funext fun z ↦ (origIntegrand_add_seventeen n z).symm, segmentIntegral_translate]
  congr 1 <;> ring

/-! ### Polynomial quotient $P_n$, remainder, and evenness in $\mathbb{Z}[X^2]$ -/

private noncomputable def monicDenPoly (n : ℕ) : ℤ[X] := (X ^ 2 - 289) ^ (3 * n + 1)
private lemma monic_monicDenPoly (n : ℕ) : (monicDenPoly n).Monic :=
  (show (X ^ 2 - C (289 : ℤ)).Monic from monic_X_pow_sub_C 289 (by decide)).pow (3 * n + 1)
private lemma natDegree_monicDenPoly (n : ℕ) : (monicDenPoly n).natDegree = 6 * n + 2 := by
  have hbase : (X ^ 2 - 289 : ℤ[X]).Monic := monic_X_pow_sub_C (289 : ℤ) (by decide)
  rw [monicDenPoly, hbase.natDegree_pow, show (X ^ 2 - 289 : ℤ[X]).natDegree = 2 by compute_degree!]
  omega
private lemma degree_monicDenPoly (n : ℕ) : (monicDenPoly n).degree = (6 * n + 2 : ℕ) := by
  rw [degree_eq_natDegree (monic_monicDenPoly n).ne_zero, natDegree_monicDenPoly]
private lemma denPoly_eq_sign_mul_monicDenPoly (n : ℕ) :
    denPoly n = (-1 : ℤ[X]) ^ (3 * n + 1) * monicDenPoly n := by
  unfold denPoly monicDenPoly; rw [← mul_pow]; congr 1; ring
private lemma natDegree_numPoly (n : ℕ) : (numPoly n).natDegree = 10 * n := by
  unfold numPoly
  have hdeg1 : (30 * X ^ 2 + 289 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree :=
    (degree_add_le (C (30 : ℤ) * X ^ 2) (C 289)).trans_lt <|
      (max_le (degree_C_mul_X_pow_le 2 (30 : ℤ)) (degree_C_le.trans (by decide))).trans_lt
        (by rw [degree_X_pow]; decide)
  have hq_monic : (X ^ 4 + 30 * X ^ 2 + 289 : ℤ[X]).Monic := by
    rw [add_assoc]; exact (monic_X_pow 4).add_of_left hdeg1
  have hq_deg : (X ^ 4 + 30 * X ^ 2 + 289 : ℤ[X]).natDegree = 4 :=
    natDegree_eq_of_degree_eq_some (by rw [add_assoc, degree_add_eq_left_of_degree_lt hdeg1]; simp)
  rw [(monic_X_pow (2 * n)).natDegree_mul' (hq_monic.pow (2 * n)).ne_zero,
    natDegree_X_pow, hq_monic.natDegree_pow, hq_deg]; omega

/-- The polynomial quotient $P_n(X) \in \mathbb{Z}[X]$ of `numPoly n` divided by `denPoly n`. -/
@[expose]
noncomputable def quotPoly (n : ℕ) : Polynomial ℤ :=
  (-1) ^ (3 * n + 1) * (numPoly n /ₘ (Polynomial.X ^ 2 - 289) ^ (3 * n + 1))

/-- Explicit formula for `quotPoly` via monic division by $(X^2 - 289)^{3n+1}$. -/
theorem quotPoly_def (n : ℕ) :
    quotPoly n = (-1) ^ (3 * n + 1) * (numPoly n /ₘ (Polynomial.X ^ 2 - 289) ^ (3 * n + 1)) := rfl

/-- The polynomial remainder of `numPoly n` divided by `denPoly n`. -/
@[expose]
noncomputable def remPoly (n : ℕ) : Polynomial ℤ :=
  numPoly n %ₘ (Polynomial.X ^ 2 - 289) ^ (3 * n + 1)

/-- Explicit formula for `remPoly` via monic remainder modulo $(X^2 - 289)^{3n+1}$. -/
theorem remPoly_def (n : ℕ) : remPoly n = numPoly n %ₘ (Polynomial.X ^ 2 - 289) ^ (3 * n + 1) := rfl

/-- Euclidean division identity `numPoly n = denPoly n * quotPoly n + remPoly n` in `ℤ[X]`. -/
theorem numPoly_eq_denPoly_mul_quotPoly_add_remPoly (n : ℕ) :
    numPoly n = denPoly n * quotPoly n + remPoly n := by
  rw [denPoly_eq_sign_mul_monicDenPoly, quotPoly_def, remPoly_def]
  change numPoly n = ((-1 : ℤ[X]) ^ (3 * n + 1) * monicDenPoly n) *
    ((-1 : ℤ[X]) ^ (3 * n + 1) * (numPoly n /ₘ monicDenPoly n)) + numPoly n %ₘ monicDenPoly n
  have hsign : ((-1 : ℤ[X]) ^ (3 * n + 1)) * ((-1 : ℤ[X]) ^ (3 * n + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [show ((-1 : ℤ[X]) ^ (3 * n + 1) * monicDenPoly n) *
      ((-1 : ℤ[X]) ^ (3 * n + 1) * (numPoly n /ₘ monicDenPoly n)) =
      monicDenPoly n * (numPoly n /ₘ monicDenPoly n) by
        linear_combination (monicDenPoly n * (numPoly n /ₘ monicDenPoly n)) * hsign,
    add_comm, modByMonic_add_div]

/-- The remainder `remPoly n` has degree strictly less than $6n + 2$. -/
theorem degree_remPoly_lt (n : ℕ) : (remPoly n).degree < (6 * n + 2 : ℕ) := by
  rw [remPoly_def, ← degree_monicDenPoly n]; exact degree_modByMonic_lt _ (monic_monicDenPoly n)

@[simp, grind =] theorem quotPoly_zero : quotPoly 0 = 0 := by
  rw [quotPoly_def]; change (-1 : ℤ[X]) ^ 1 * (numPoly 0 /ₘ monicDenPoly 0) = 0
  rw [(divByMonic_eq_zero_iff (monic_monicDenPoly 0)).mpr
    (by rw [numPoly_zero, degree_monicDenPoly]; simp), mul_zero]

/-- For $n \ge 1$, the polynomial quotient $P_n$ has degree $4n - 2$. -/
theorem natDegree_quotPoly {n : ℕ} (hn : 1 ≤ n) : (quotPoly n).natDegree = 4 * n - 2 := by
  rw [quotPoly_def]
  change ((-1 : ℤ[X]) ^ (3 * n + 1) * (numPoly n /ₘ monicDenPoly n)).natDegree = 4 * n - 2
  rcases neg_one_pow_eq_or ℤ[X] (3 * n + 1) with hs | hs <;>
    simp only [hs, one_mul, neg_one_mul, natDegree_neg,
      natDegree_divByMonic (numPoly n) (monic_monicDenPoly n),
      natDegree_numPoly, natDegree_monicDenPoly] <;> omega

private lemma degree_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) :
    (p.comp (-X)).degree = p.degree := by
  nontriviality R
  have hinv : ∀ q : R[X], (q.comp (-X)).comp (-X) = q := fun q ↦ by rw [comp_assoc]; simp
  have hle : ∀ q : R[X], (q.comp (-X)).degree ≤ q.degree := fun q ↦ by
    by_cases hq : q = 0; · simp [hq]
    by_cases hqc : q.comp (-X) = 0; · simp [hqc]
    rw [degree_eq_natDegree hq, degree_eq_natDegree hqc, Nat.cast_le]
    exact natDegree_comp_le.trans (by simp)
  exact le_antisymm (hle p) (by simpa only [hinv p] using hle (p.comp (-X)))
private lemma div_mod_comp_neg_eq (n : ℕ) :
    numPoly n /ₘ monicDenPoly n = (numPoly n /ₘ monicDenPoly n).comp (-X) ∧
      numPoly n %ₘ monicDenPoly n = (numPoly n %ₘ monicDenPoly n).comp (-X) := by
  have hX2 : ((-X : ℤ[X]) ^ 2) = X ^ 2 := by ring
  have hnum : (numPoly n).comp (-X) = numPoly n := by
    simp only [numPoly, show (30 : ℤ[X]) = C 30 from rfl, show (289 : ℤ[X]) = C 289 from rfl,
      mul_comp, pow_comp, add_comp, C_comp, X_comp, hX2, show (-X : ℤ[X]) ^ 4 = X ^ 4 by ring,
      show (-X : ℤ[X]) ^ (2 * n) = X ^ (2 * n) by rw [pow_mul, pow_mul, hX2]]
  have hden : (monicDenPoly n).comp (-X) = monicDenPoly n := by
    simp only [monicDenPoly, show (289 : ℤ[X]) = C 289 from rfl, pow_comp, sub_comp, C_comp,
      X_comp, hX2]
  have hcomp := congrArg (fun p : ℤ[X] ↦ p.comp (-X))
    (modByMonic_add_div (numPoly n) (monicDenPoly n))
  simp only [add_comp, mul_comp, hnum, hden] at hcomp
  exact div_modByMonic_unique _ _ (monic_monicDenPoly n)
    ⟨hcomp, (degree_comp_neg_X _).trans_lt (degree_modByMonic_lt _ (monic_monicDenPoly n))⟩

@[simp, grind =] theorem remPoly_comp_neg (n : ℕ) : (remPoly n).comp (-Polynomial.X) = remPoly n :=
  (div_mod_comp_neg_eq n).2.symm

/-- Even symmetry $P_n(-X) = P_n(X)$ of the polynomial quotient. -/
@[simp, grind =] theorem quotPoly_comp_neg (n : ℕ) :
    (quotPoly n).comp (-Polynomial.X) = quotPoly n := by
  rw [quotPoly_def]
  change ((-1 : ℤ[X]) ^ (3 * n + 1) * (numPoly n /ₘ monicDenPoly n)).comp (-X) =
    (-1 : ℤ[X]) ^ (3 * n + 1) * (numPoly n /ₘ monicDenPoly n)
  rw [mul_comp, ← (div_mod_comp_neg_eq n).1]; simp

private lemma coeff_comp_neg_X (p : ℤ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℤ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial i a =>
    rw [monomial_comp, coeff_monomial, show (-X : ℤ[X]) ^ i = C ((-1 : ℤ) ^ i) * X ^ i by
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℤ[X]) = C (-1 : ℤ) by simp, ← C_pow],
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    by_cases hik : i = k; · subst hik; simp [mul_comm]
    simp [Ne.symm hik]

/-- The polynomial quotient $P_n$ lies in $\mathbb{Z}[X^2]$. -/
theorem exists_even_quotPoly (n : ℕ) :
    ∃ Q : Polynomial ℤ, quotPoly n = Q.comp (Polynomial.X ^ 2) := by
  set P : ℤ[X] := quotPoly n
  refine ⟨∑ m ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * m)) * X ^ m, ?_⟩
  have heven : P.comp (-X) = P := quotPoly_comp_neg n
  ext k; rw [sum_comp, finsetSum_coeff]
  simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul_X_pow]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp_rw [show ∀ x : ℕ, (2 * m = 2 * x) ↔ x = m from fun _ ↦ by omega]
    rw [Finset.sum_ite_eq' (Finset.range (P.natDegree / 2 + 1)) m]; split_ifs with hm; · rfl
    rw [Finset.mem_range, not_lt] at hm; exact P.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [Finset.sum_eq_zero]
    · have h1 : (-1 : ℤ) ^ (2 * m + 1) * P.coeff (2 * m + 1) = P.coeff (2 * m + 1) := by
        rw [← coeff_comp_neg_X, heven]
      rw [show (-1 : ℤ) ^ (2 * m + 1) = -1 by rw [pow_add, pow_mul]; norm_num] at h1; linarith
    · intro x _; simp [show 2 * m + 1 ≠ 2 * x by omega]

/-! ### Laurent coefficients $A_j(n)$, partial fractions, and shifted expansion of $P_n$ -/

/-- The Laurent series coefficients $A_j(n) \in \mathbb{Q}$ of $R_n(x)$ at $x = -17$. -/
@[expose]
noncomputable def coeffA (n : ℕ) (j : ℤ) : ℚ :=
  if 3 * (n : ℤ) < j then 0
  else ∑ m₀ ∈ Finset.range ((3 * (n : ℤ) - j).toNat + 1),
    (((numPoly n).map (Int.castRingHom ℚ)).comp (Polynomial.X - 17)).coeff
      ((3 * (n : ℤ) - j).toNat - m₀) * ((3 * n + m₀).choose m₀ : ℚ) / (34 : ℚ) ^ (3 * n + 1 + m₀)

/-- Explicit formula for `coeffA`. -/
theorem coeffA_def (n : ℕ) (j : ℤ) : coeffA n j =
    if 3 * (n : ℤ) < j then 0
    else ∑ m₀ ∈ Finset.range ((3 * (n : ℤ) - j).toNat + 1),
      (((numPoly n).map (Int.castRingHom ℚ)).comp (Polynomial.X - 17)).coeff
        ((3 * (n : ℤ) - j).toNat - m₀) * ((3 * n + m₀).choose m₀ : ℚ) /
          (34 : ℚ) ^ (3 * n + 1 + m₀) := rfl

@[simp, grind =] theorem coeffA_of_gt {n : ℕ} {j : ℤ} (hj : 3 * (n : ℤ) < j) : coeffA n j = 0 := by
  simp [coeffA, hj]

/-- Taylor-coefficient summation formula for `coeffA n j` whenever $j \le 3n$. -/
theorem coeffA_of_le {n : ℕ} {j : ℤ} (hj : j ≤ 3 * (n : ℤ)) : coeffA n j =
    ∑ m₀ ∈ Finset.range ((3 * (n : ℤ) - j).toNat + 1),
      (((numPoly n).map (Int.castRingHom ℚ)).comp (Polynomial.X - 17)).coeff
        ((3 * (n : ℤ) - j).toNat - m₀) * ((3 * n + m₀).choose m₀ : ℚ) /
          (34 : ℚ) ^ (3 * n + 1 + m₀) := by
  simp [coeffA, not_lt.mpr hj]

private noncomputable def truncInv34 (r M : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range (M + 1), C (((r + m).choose m : ℚ) / (34 : ℚ) ^ (r + 1 + m)) * X ^ m
private lemma coeff_truncInv34_of_le {r M m : ℕ} (hm : m ≤ M) :
    (truncInv34 r M).coeff m = ((r + m).choose m : ℚ) / (34 : ℚ) ^ (r + 1 + m) := by
  unfold truncInv34; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (M + 1)) m]
  simp [show m ∈ Finset.range (M + 1) from Finset.mem_range.mpr (by omega)]
private lemma coeff_34_sub_X_mul_zero (P : ℚ[X]) : ((34 - X) * P).coeff 0 = 34 * P.coeff 0 := by
  have h34 : ((34 : ℚ[X]) * P).coeff 0 = 34 * P.coeff 0 := coeff_C_mul (a := (34 : ℚ)) P
  have hX0 : (X * P).coeff 0 = 0 := by rw [mul_comm, coeff_mul_X_zero]
  rw [sub_mul, coeff_sub, h34, hX0, sub_zero]
private lemma coeff_34_sub_X_mul_succ (P : ℚ[X]) (k : ℕ) :
    ((34 - X) * P).coeff (k + 1) = 34 * P.coeff (k + 1) - P.coeff k := by
  have h34 : ((34 : ℚ[X]) * P).coeff (k + 1) = 34 * P.coeff (k + 1) :=
    coeff_C_mul (a := (34 : ℚ)) P
  have hXk : (X * P).coeff (k + 1) = P.coeff k := by rw [mul_comm, coeff_mul_X]
  rw [sub_mul, coeff_sub, h34, hXk]

private lemma X_pow_dvd_truncInv34_sub_succ (r M : ℕ) :
    X ^ (M + 1) ∣ truncInv34 r M - (34 - X) * truncInv34 (r + 1) M := by
  rw [X_pow_dvd_iff]; intro k hk; rw [coeff_sub]
  rcases k with _ | k
  · rw [coeff_34_sub_X_mul_zero, coeff_truncInv34_of_le (Nat.zero_le M),
      coeff_truncInv34_of_le (Nat.zero_le M)]
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [pow_succ' (34 : ℚ) (r + 1)]; field_simp; ring
  · rw [coeff_34_sub_X_mul_succ, coeff_truncInv34_of_le (by omega),
      coeff_truncInv34_of_le (by omega), coeff_truncInv34_of_le (by omega)]
    have hpas : (r + 1 + (k + 1)).choose (k + 1) =
        (r + 1 + k).choose k + (r + (k + 1)).choose (k + 1) := by
      rw [show r + 1 + (k + 1) = (r + k + 1) + 1 by omega, show r + 1 + k = r + k + 1 by omega,
        show r + (k + 1) = r + k + 1 by omega, Nat.choose_succ_succ]
    rw [hpas, show r + 1 + 1 + (k + 1) = (r + 1 + (k + 1)) + 1 by omega, pow_succ,
      show r + 1 + 1 + k = r + 1 + (k + 1) by omega]
    have hne : (34 : ℚ) ^ (r + 1 + (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; field_simp; ring
private lemma X_pow_dvd_one_sub_mul_truncInv34 (r M : ℕ) :
    X ^ (M + 1) ∣ 1 - (34 - X) ^ (r + 1) * truncInv34 r M := by
  induction r with
  | zero =>
    rw [pow_one, X_pow_dvd_iff]; intro k hk; rw [coeff_sub]; rcases k with _ | k
    · rw [coeff_34_sub_X_mul_zero, coeff_truncInv34_of_le (Nat.zero_le M)]; simp
    · rw [coeff_34_sub_X_mul_succ, coeff_truncInv34_of_le (by omega),
        coeff_truncInv34_of_le (by omega)]
      simp only [coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        Nat.choose_self, Nat.cast_one]
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ' (34 : ℚ) (1 + k)]; field_simp; ring
  | succ r ih =>
    rw [show 1 - (34 - X) ^ (r + 2) * truncInv34 (r + 1) M = (1 - (34 - X) ^ (r + 1) *
      truncInv34 r M) + (34 - X) ^ (r + 1) * (truncInv34 r M - (34 - X) * truncInv34 (r + 1) M) by
        ring]; exact dvd_add ih (dvd_mul_of_dvd_right (X_pow_dvd_truncInv34_sub_succ r M) _)
private lemma coeff_eq_of_X_pow_dvd_sub {M k : ℕ} {A B : ℚ[X]}
    (hdvd : X ^ (M + 1) ∣ A - B) (hk : k ≤ M) : A.coeff k = B.coeff k :=
  sub_eq_zero.mp (coeff_sub A B k ▸ X_pow_dvd_iff.mp hdvd k (by omega))
private lemma coeff_mul_of_X_pow_dvd_one_sub {M : ℕ} (P : ℚ[X]) {G : ℚ[X]}
    (hG : X ^ (M + 1) ∣ 1 - G) : (P * G).coeff M = P.coeff M := by
  have hd : X ^ (M + 1) ∣ P - P * G := by
    rw [show P - P * G = P * (1 - G) by ring]; exact dvd_mul_of_dvd_right hG P
  exact (coeff_eq_of_X_pow_dvd_sub hd le_rfl).symm
private lemma coeff_shifted_mul_truncInv34 {n M K : ℕ} (hKM : K ≤ M) :
    (((numPoly n).map (Int.castRingHom ℚ)).comp (X - 17) * truncInv34 (3 * n) M).coeff K =
      coeffA n (3 * (n : ℤ) - (K : ℤ)) := by
  rw [coeffA_of_le (by omega), show (3 * (n : ℤ) - (3 * (n : ℤ) - (K : ℤ))).toNat = K by omega,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m₀ hm₀ ↦ ?_
  rw [Finset.mem_range] at hm₀; simp only [Nat.succ_sub_one]
  rw [show K - (K - m₀) = m₀ by omega, coeff_truncInv34_of_le (by omega), mul_div_assoc]
private lemma X_pow_dvd_sub_sum_coeff (P : ℚ[X]) (M : ℕ) :
    X ^ (M + 1) ∣ P - ∑ k ∈ Finset.range (M + 1), C (P.coeff k) * X ^ k := by
  rw [X_pow_dvd_iff]; intro k hk; rw [coeff_sub, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (M + 1)) k]; simp [Finset.mem_range.mpr hk]
private lemma map_denPoly_rat (n : ℕ) :
    (denPoly n).map (Int.castRingHom ℚ) = (17 + X) ^ (3 * n + 1) * (17 - X) ^ (3 * n + 1) := by
  simp only [denPoly, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_ofNat,
    Polynomial.map_X, ← mul_pow]; congr 1; ring
private lemma eval₂_int_eq_rat (z : ℂ) (p : ℤ[X]) :
    eval₂ (Int.castRingHom ℂ) z p = eval₂ (algebraMap ℚ ℂ) z (p.map (Int.castRingHom ℚ)) := by
  rw [eval₂_map]; congr 1
private noncomputable def pfHalf (n : ℕ) (p q : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ)) * (p ^ (3 * n + 1) * q ^ (3 * n - j))
private lemma degree_pfHalf_lt (n : ℕ) {p q : ℚ[X]} (hp : p.degree ≤ 1) (hq : q.degree ≤ 1) :
    (pfHalf n p q).degree < (6 * n + 2 : ℕ) := by
  refine (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe (6 * n + 2))).mpr fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  have hpow : ∀ (r : ℚ[X]), r.degree ≤ 1 → ∀ m : ℕ, (r ^ m).degree ≤ m := fun r hr m ↦
    (degree_pow_le r m).trans (by simpa using nsmul_le_nsmul_right hr m)
  calc (C (coeffA n (j : ℤ)) * (p ^ (3 * n + 1) * q ^ (3 * n - j))).degree
      ≤ 0 + (((3 * n + 1 : ℕ) : WithBot ℕ) + ((3 * n - j : ℕ) : WithBot ℕ)) :=
        (degree_mul_le _ _).trans (add_le_add degree_C_le
          ((degree_mul_le _ _).trans (add_le_add (hpow p hp _) (hpow q hq _))))
    _ < (6 * n + 2 : ℕ) := by rw [zero_add, ← Nat.cast_add, Nat.cast_lt]; omega
private lemma comp_17_X_neg :
    (17 + X : ℚ[X]).comp (-X) = 17 - X ∧ (17 - X : ℚ[X]).comp (-X) = 17 + X :=
  ⟨by change (C (17 : ℚ) + X).comp (-X) = _; rw [add_comp, C_comp, X_comp]
      change (17 : ℚ[X]) + -X = 17 - X; ring,
   by change (C (17 : ℚ) - X).comp (-X) = _; rw [sub_comp, C_comp, X_comp]
      change (17 : ℚ[X]) - -X = 17 + X; ring⟩
private lemma comp_17_X_shift :
    (17 + X : ℚ[X]).comp (X - 17) = X ∧ (17 - X : ℚ[X]).comp (X - 17) = 34 - X :=
  ⟨by change (C (17 : ℚ) + X).comp (X - 17) = _; rw [add_comp, C_comp, X_comp]
      change (17 : ℚ[X]) + (X - 17) = X; ring,
   by change (C (17 : ℚ) - X).comp (X - 17) = _; rw [sub_comp, C_comp, X_comp]
      change (17 : ℚ[X]) - (X - 17) = 34 - X; ring⟩
private lemma comp_X_sub_17_cancel (P : ℚ[X]) (q : ℚ[X]) (hq : q = X + 17 ∨ q = 17 + X) :
    (P.comp (X - 17)).comp q = P := by
  rw [comp_assoc]; have hX : (X - 17 : ℚ[X]).comp q = X := by
    change (X - C (17 : ℚ)).comp q = X; rw [sub_comp, X_comp, C_comp]
    rcases hq with rfl | rfl <;> (change _ - (17 : ℚ[X]) = X; ring)
  rw [hX, comp_X]

/-- Cleared-denominator partial-fraction expansion of `numPoly n` in `ℚ[X]`. -/
theorem numPoly_map_rat_eq_partial_fractions (n : ℕ) :
    (numPoly n).map (Int.castRingHom ℚ) =
      (denPoly n).map (Int.castRingHom ℚ) * (quotPoly n).map (Int.castRingHom ℚ) +
        ∑ j ∈ Finset.range (3 * n + 1), Polynomial.C (coeffA n (j : ℤ)) *
          ((17 - Polynomial.X) ^ (3 * n + 1) * (17 + Polynomial.X) ^ (3 * n - j) +
            (17 + Polynomial.X) ^ (3 * n + 1) * (17 - Polynomial.X) ^ (3 * n - j)) := by
  set Nℚ : ℚ[X] := (numPoly n).map (Int.castRingHom ℚ)
  set Dℚ : ℚ[X] := (denPoly n).map (Int.castRingHom ℚ)
  set Pℚ : ℚ[X] := (quotPoly n).map (Int.castRingHom ℚ)
  set Rℚ : ℚ[X] := (remPoly n).map (Int.castRingHom ℚ)
  set PF1 : ℚ[X] := pfHalf n (17 - X) (17 + X); set PF2 : ℚ[X] := pfHalf n (17 + X) (17 - X)
  set F : ℚ[X] := Rℚ - (PF1 + PF2)
  have hdiv_rat : Nℚ = Dℚ * Pℚ + Rℚ := by
    simpa [Nℚ, Dℚ, Pℚ, Rℚ, Polynomial.map_add, Polynomial.map_mul] using
      congrArg (Polynomial.map (Int.castRingHom ℚ)) (numPoly_eq_denPoly_mul_quotPoly_add_remPoly n)
  have hD_fact : Dℚ = (17 + X) ^ (3 * n + 1) * (17 - X) ^ (3 * n + 1) := map_denPoly_rat n
  have hdvd_S : X ^ (3 * n + 1) ∣ Nℚ.comp (X - 17) - (34 - X) ^ (3 * n + 1) *
      ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ)) * X ^ (3 * n - j) := by
    let S := Nℚ.comp (X - 17)
    have h2 := X_pow_dvd_sub_sum_coeff (S * truncInv34 (3 * n) (3 * n)) (3 * n)
    have hsum_eq : (∑ k ∈ Finset.range (3 * n + 1),
          C ((S * truncInv34 (3 * n) (3 * n)).coeff k) * X ^ k) =
        ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ)) * X ^ (3 * n - j) := by
      rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; simp only [Nat.succ_sub_one]
      rw [coeff_shifted_mul_truncInv34 (by omega),
        show 3 * (n : ℤ) - ((3 * n - j : ℕ) : ℤ) = (j : ℤ) by omega]
    rw [hsum_eq] at h2
    rw [show S - (34 - X) ^ (3 * n + 1) *
          ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ)) * X ^ (3 * n - j) =
        S * (1 - (34 - X) ^ (3 * n + 1) * truncInv34 (3 * n) (3 * n)) +
          (34 - X) ^ (3 * n + 1) * (S * truncInv34 (3 * n) (3 * n) -
            ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ)) * X ^ (3 * n - j)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right (X_pow_dvd_one_sub_mul_truncInv34 (3 * n) (3 * n)) S)
      (dvd_mul_of_dvd_right h2 _)
  have hdvd_N_PF1 : (17 + X) ^ (3 * n + 1) ∣ Nℚ - PF1 := by
    rcases hdvd_S with ⟨Q, hQ⟩; refine ⟨Q.comp (17 + X), ?_⟩
    have hPF1_comp : ((34 - X) ^ (3 * n + 1) *
        ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ)) * X ^ (3 * n - j)).comp
          (17 + X) = PF1 := by
      simp only [PF1, pfHalf, show (34 : ℚ[X]) = C 34 from rfl, mul_comp, pow_comp, sub_comp,
        C_comp, X_comp, sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show C (34 : ℚ) - (17 + X) = 17 - X by change (34 : ℚ[X]) - (17 + X) = 17 - X; ring]; ring
    have hcomp := congrArg (fun p : ℚ[X] ↦ p.comp (17 + X)) hQ
    rw [sub_comp, comp_X_sub_17_cancel Nℚ _ (Or.inr rfl), hPF1_comp, mul_comp, pow_comp,
      X_comp] at hcomp; exact hcomp
  have hdvd_F_plus : (17 + X) ^ (3 * n + 1) ∣ F := by
    have hR : Rℚ = Nℚ - Dℚ * Pℚ := by linear_combination -hdiv_rat
    rw [show F = (Nℚ - PF1) - Dℚ * Pℚ - PF2 by simp only [F, hR]; ring]
    exact dvd_sub (dvd_sub hdvd_N_PF1 (by rw [hD_fact, mul_assoc]; exact dvd_mul_right _ _))
      (Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hF_even : F.comp (-X) = F := by
    have hR_even : Rℚ.comp (-X) = Rℚ := by
      have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (remPoly_comp_neg n)
      rw [Polynomial.map_comp] at h; simpa [Rℚ] using h
    have hswap : ∀ p q : ℚ[X], (pfHalf n p q).comp (-X) = pfHalf n (p.comp (-X)) (q.comp (-X)) :=
      fun p q ↦ by simp [pfHalf, sum_comp, mul_comp, pow_comp]
    simp only [F, PF1, PF2, sub_comp, add_comp, hR_even, hswap, comp_17_X_neg.1, comp_17_X_neg.2,
      add_comm]
  have hdvd_F_minus : (17 - X) ^ (3 * n + 1) ∣ F := by
    rcases hdvd_F_plus with ⟨Q, hQ⟩; refine ⟨Q.comp (-X), ?_⟩
    have hcomp := congrArg (fun p : ℚ[X] ↦ p.comp (-X)) hQ
    rw [hF_even, mul_comp, pow_comp, comp_17_X_neg.1] at hcomp; exact hcomp
  have hcop : IsCoprime ((17 + X : ℚ[X]) ^ (3 * n + 1)) ((17 - X : ℚ[X]) ^ (3 * n + 1)) := by
    refine IsCoprime.pow ⟨C (1 / 34 : ℚ), C (1 / 34 : ℚ), ?_⟩
    change C (1 / 34 : ℚ) * (C 17 + X) + C (1 / 34 : ℚ) * (C 17 - X) = 1
    rw [mul_add, mul_sub, ← C_mul, show (1 / 34 : ℚ) * 17 = 1 / 2 by norm_num]
    have hhalf : C (1 / 2 : ℚ) + C (1 / 2 : ℚ) = 1 := by rw [← C_add]; norm_num
    linear_combination hhalf
  have hdvd_D : Dℚ ∣ F := hD_fact ▸ hcop.mul_dvd hdvd_F_plus hdvd_F_minus
  have hdeg_p : (17 + X : ℚ[X]).degree ≤ 1 := by compute_degree!
  have hdeg_m : (17 - X : ℚ[X]).degree ≤ 1 := by compute_degree!
  have hdeg_F : F.degree < (6 * n + 2 : ℕ) := (degree_sub_le _ _).trans_lt <|
    max_lt (degree_map_le.trans_lt (degree_remPoly_lt n)) <| (degree_add_le _ _).trans_lt <|
      max_lt (degree_pfHalf_lt n hdeg_m hdeg_p) (degree_pfHalf_lt n hdeg_p hdeg_m)
  have hD_deg : Dℚ.degree = (6 * n + 2 : ℕ) := by
    have hD_sign : Dℚ = (-1 : ℚ[X]) ^ (3 * n + 1) * (monicDenPoly n).map (Int.castRingHom ℚ) := by
      simpa [Dℚ] using
        congrArg (Polynomial.map (Int.castRingHom ℚ)) (denPoly_eq_sign_mul_monicDenPoly n)
    have hm_rat := (monic_monicDenPoly n).map (Int.castRingHom ℚ)
    have hm_deg : ((monicDenPoly n).map (Int.castRingHom ℚ)).degree = (6 * n + 2 : ℕ) := by
      rw [degree_eq_natDegree hm_rat.ne_zero, (monic_monicDenPoly n).natDegree_map,
        natDegree_monicDenPoly]
    rw [hD_sign]; rcases neg_one_pow_eq_or ℚ[X] (3 * n + 1) with hs | hs <;> simp [hs, hm_deg]
  have hF_zero : F = 0 := by
    rcases hdvd_D with ⟨H, hFH⟩; by_contra hF0
    have hH0 : H ≠ 0 := fun h0 ↦ hF0 (by rw [hFH, h0, mul_zero])
    have hdeg_ge : (6 * n + 2 : ℕ) ≤ F.degree := by
      rw [hFH, degree_mul, hD_deg, degree_eq_natDegree hH0, ← Nat.cast_add, Nat.cast_le]; omega
    exact not_lt_of_ge hdeg_ge hdeg_F
  rw [hdiv_rat, sub_eq_zero.mp hF_zero]
  simp only [PF1, PF2, pfHalf, ← Finset.sum_add_distrib, ← mul_add]

/-- Pointwise partial-fraction decomposition of `integrandR n z` away from $\pm 17$. -/
theorem integrandR_eq_partial_fractions (n : ℕ) {z : ℂ} (hz1 : 17 + z ≠ 0) (hz2 : 17 - z ≠ 0) :
    integrandR n z = Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n) +
      ∑ j ∈ Finset.range (3 * n + 1),
        ((coeffA n (j : ℤ) : ℂ) / (17 + z) ^ (j + 1) +
          (coeffA n (j : ℤ) : ℂ) / (17 - z) ^ (j + 1)) := by
  rw [integrandR_eq_eval_div, eval₂_int_eq_rat z (numPoly n), eval₂_int_eq_rat z (denPoly n),
    eval₂_int_eq_rat z (quotPoly n), numPoly_map_rat_eq_partial_fractions n]
  have hden_eval : eval₂ (algebraMap ℚ ℂ) z ((denPoly n).map (Int.castRingHom ℚ)) =
      (17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n + 1) := by
    rw [← eval₂_int_eq_rat z (denPoly n), ← eval_map, map_denPoly_complex]; simp
  have hden_ne := mul_ne_zero (pow_ne_zero (3 * n + 1) hz1) (pow_ne_zero (3 * n + 1) hz2)
  rw [eval₂_add, eval₂_mul, hden_eval, add_div, mul_div_cancel_left₀ _ hden_ne]; congr 1
  rw [← coe_eval₂RingHom, map_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [coe_eval₂RingHom]
  simp only [eval₂_mul, eval₂_C, eval₂_add, eval₂_pow, eval₂_sub, eval₂_ofNat, eval₂_X]
  change ((coeffA n (j : ℤ) : ℂ) * ((17 - z) ^ (3 * n + 1) * (17 + z) ^ (3 * n - j) +
    (17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n - j))) /
    ((17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n + 1)) = _
  rw [mul_add, add_div]; have hexp : 3 * n + 1 = (3 * n - j) + (j + 1) := by omega
  congr 1
  · rw [show (17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n + 1) =
        ((17 - z) ^ (3 * n + 1) * (17 + z) ^ (3 * n - j)) * (17 + z) ^ (j + 1) by
          rw [show (17 + z) ^ (3 * n + 1) = (17 + z) ^ (3 * n - j) * (17 + z) ^ (j + 1) by
            rw [← pow_add, hexp]]; ring,
      mul_comm (coeffA n (j : ℤ) : ℂ),
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hz2) (pow_ne_zero _ hz1))]
  · rw [show (17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n + 1) =
        ((17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n - j)) * (17 - z) ^ (j + 1) by
          rw [show (17 - z) ^ (3 * n + 1) = (17 - z) ^ (3 * n - j) * (17 - z) ^ (j + 1) by
            rw [← pow_add, hexp]]; ring,
      mul_comm (coeffA n (j : ℤ) : ℂ),
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hz1) (pow_ne_zero _ hz2))]

private lemma coeff_quotPoly_shifted (n m : ℕ) :
    (((quotPoly n).map (Int.castRingHom ℚ)).comp (X - 17)).coeff m = coeffA n (-((m + 1 : ℕ) : ℤ)) -
      ∑ j ∈ Finset.range (3 * n + 1),
        ((j + m).choose j : ℚ) * coeffA n (j : ℤ) / (34 : ℚ) ^ (j + m + 1) := by
  set Qs : ℚ[X] := ((quotPoly n).map (Int.castRingHom ℚ)).comp (X - 17)
  let M : ℕ := 3 * n + 1 + m; let S : ℚ[X] := ((numPoly n).map (Int.castRingHom ℚ)).comp (X - 17)
  have hpf := congrArg (fun p : ℚ[X] ↦ p.comp (X - 17)) (numPoly_map_rat_eq_partial_fractions n)
  have hD_comp : ((denPoly n).map (Int.castRingHom ℚ)).comp (X - 17) =
      X ^ (3 * n + 1) * (34 - X) ^ (3 * n + 1) := by
    rw [map_denPoly_rat, mul_comp, pow_comp, pow_comp, comp_17_X_shift.1, comp_17_X_shift.2]
  have hS_eq : S = X ^ (3 * n + 1) * (34 - X) ^ (3 * n + 1) * Qs +
      ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ)) *
        ((34 - X) ^ (3 * n + 1) * X ^ (3 * n - j) + X ^ (3 * n + 1) * (34 - X) ^ (3 * n - j)) := by
    simpa [S, Qs, add_comp, mul_comp, sum_comp, pow_comp, C_comp, hD_comp,
      comp_17_X_shift.1, comp_17_X_shift.2] using hpf
  have hSG_coeff : (S * truncInv34 (3 * n) M).coeff M = coeffA n (-((m + 1 : ℕ) : ℤ)) := by
    rw [coeff_shifted_mul_truncInv34 le_rfl]; congr 1; omega
  have hdvd_inv3n := X_pow_dvd_one_sub_mul_truncInv34 (3 * n) M
  have hterm1 : (X ^ (3 * n + 1) * (34 - X) ^ (3 * n + 1) * Qs *
      truncInv34 (3 * n) M).coeff M = Qs.coeff m := by
    rw [show X ^ (3 * n + 1) * (34 - X) ^ (3 * n + 1) * Qs * truncInv34 (3 * n) M =
        (Qs * X ^ (3 * n + 1)) * ((34 - X) ^ (3 * n + 1) * truncInv34 (3 * n) M) by ring,
      coeff_mul_of_X_pow_dvd_one_sub _ hdvd_inv3n, coeff_mul_X_pow']
    simp [show 3 * n + 1 ≤ M by omega, show M - (3 * n + 1) = m by omega]
  have hterm2 : ∀ j ∈ Finset.range (3 * n + 1), (C (coeffA n (j : ℤ)) *
        ((34 - X) ^ (3 * n + 1) * X ^ (3 * n - j) + X ^ (3 * n + 1) * (34 - X) ^ (3 * n - j)) *
        truncInv34 (3 * n) M).coeff M =
      ((j + m).choose j : ℚ) * coeffA n (j : ℤ) / (34 : ℚ) ^ (j + m + 1) := by
    intro j hj; rw [Finset.mem_range] at hj
    have hpartA :
        ((34 - X) ^ (3 * n + 1) * X ^ (3 * n - j) * truncInv34 (3 * n) M).coeff M = 0 := by
      rw [show (34 - X) ^ (3 * n + 1) * X ^ (3 * n - j) * truncInv34 (3 * n) M =
          X ^ (3 * n - j) * ((34 - X) ^ (3 * n + 1) * truncInv34 (3 * n) M) by ring,
        coeff_mul_of_X_pow_dvd_one_sub _ hdvd_inv3n, coeff_X_pow]
      simp [show M ≠ 3 * n - j by omega]
    have hpartB : (X ^ (3 * n + 1) * (34 - X) ^ (3 * n - j) * truncInv34 (3 * n) M).coeff M =
        ((j + m).choose j : ℚ) / (34 : ℚ) ^ (j + m + 1) := by
      have hdvd_j := X_pow_dvd_one_sub_mul_truncInv34 j M
      have hexp : 3 * n + 1 = (3 * n - j) + (j + 1) := by omega
      have hmul34 : X ^ (M + 1) ∣ (34 - X) ^ (j + 1) *
          ((34 - X) ^ (3 * n - j) * truncInv34 (3 * n) M - truncInv34 j M) := by
        rw [show (34 - X) ^ (j + 1) * ((34 - X) ^ (3 * n - j) * truncInv34 (3 * n) M -
            truncInv34 j M) = (1 - (34 - X) ^ (j + 1) * truncInv34 j M) -
              (1 - (34 - X) ^ (3 * n + 1) * truncInv34 (3 * n) M) by
          (conv_rhs => rw [hexp, pow_add]); ring]; exact dvd_sub hdvd_j hdvd_inv3n
      have hdvd_diff : X ^ (M + 1) ∣
          (34 - X) ^ (3 * n - j) * truncInv34 (3 * n) M - truncInv34 j M := by
        rw [show (34 - X) ^ (3 * n - j) * truncInv34 (3 * n) M - truncInv34 j M =
            ((34 - X) ^ (3 * n - j) * truncInv34 (3 * n) M - truncInv34 j M) *
              (1 - (34 - X) ^ (j + 1) * truncInv34 j M) + ((34 - X) ^ (j + 1) *
              ((34 - X) ^ (3 * n - j) * truncInv34 (3 * n) M - truncInv34 j M)) *
              truncInv34 j M by ring]
        exact dvd_add (dvd_mul_of_dvd_right hdvd_j _) (dvd_mul_of_dvd_left hmul34 _)
      rw [mul_assoc, mul_comm (X ^ (3 * n + 1)), coeff_mul_X_pow']
      simp only [show 3 * n + 1 ≤ M by omega, ↓reduceIte, show M - (3 * n + 1) = m by omega]
      rw [coeff_eq_of_X_pow_dvd_sub hdvd_diff (by omega), coeff_truncInv34_of_le (by omega),
        Nat.choose_symm_add.symm, show j + 1 + m = j + m + 1 by omega]
    rw [show C (coeffA n (j : ℤ)) *
        ((34 - X) ^ (3 * n + 1) * X ^ (3 * n - j) + X ^ (3 * n + 1) * (34 - X) ^ (3 * n - j)) *
        truncInv34 (3 * n) M = C (coeffA n (j : ℤ)) *
          ((34 - X) ^ (3 * n + 1) * X ^ (3 * n - j) * truncInv34 (3 * n) M +
            X ^ (3 * n + 1) * (34 - X) ^ (3 * n - j) * truncInv34 (3 * n) M) by ring,
      coeff_C_mul, coeff_add, hpartA, hpartB, zero_add]; ring
  have hcoeff_all := congrArg (fun p : ℚ[X] ↦ (p * truncInv34 (3 * n) M).coeff M) hS_eq
  rw [hSG_coeff, add_mul, coeff_add, hterm1, Finset.sum_mul, finsetSum_coeff,
    Finset.sum_congr rfl hterm2] at hcoeff_all; linarith

/-- Shifted polynomial expansion of `quotPoly n` around $X = -17$ in `ℚ[X]`. -/
theorem quotPoly_map_rat_eq_shifted_sum (n : ℕ) :
    (quotPoly n).map (Int.castRingHom ℚ) =
      ∑ k ∈ Finset.Icc 1 (4 * n - 1), Polynomial.C (coeffA n (-(k : ℤ)) -
        ∑ j ∈ Finset.range (3 * n + 1),
          ((j + k - 1).choose j : ℚ) * coeffA n (j : ℤ) / (34 : ℚ) ^ (j + k)) *
        (Polynomial.X + 17) ^ (k - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  set Qs : ℚ[X] := ((quotPoly n).map (Int.castRingHom ℚ)).comp (X - 17)
  have hQs_deg : Qs.natDegree ≤ 4 * n - 2 := by
    calc Qs.natDegree ≤ ((quotPoly n).map (Int.castRingHom ℚ)).natDegree *
          (X - 17 : ℚ[X]).natDegree := natDegree_comp_le
      _ ≤ (quotPoly n).natDegree * 1 := Nat.mul_le_mul natDegree_map_le (by compute_degree!)
      _ = 4 * n - 2 := by rw [mul_one, natDegree_quotPoly hn]
  have hQs_sum : Qs = ∑ k ∈ Finset.Icc 1 (4 * n - 1), C (Qs.coeff (k - 1)) * X ^ (k - 1) := by
    have hrange : Qs = ∑ m ∈ Finset.range (4 * n - 1), C (Qs.coeff m) * X ^ m := by
      rw [show 4 * n - 1 = (4 * n - 2) + 1 by omega]
      exact (as_sum_range' Qs (4 * n - 2 + 1) (by omega)).trans
        (Finset.sum_congr rfl fun _ _ ↦ C_mul_X_pow_eq_monomial.symm)
    conv_lhs => rw [hrange]
    refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [← comp_X_sub_17_cancel ((quotPoly n).map (Int.castRingHom ℚ)) (X + 17) (Or.inl rfl),
    show ((quotPoly n).map (Int.castRingHom ℚ)).comp (X - 17) = Qs from rfl, hQs_sum, sum_comp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; simp only [mul_comp, C_comp, pow_comp, X_comp]; congr 2
  have hcoeff : Qs.coeff (k - 1) = _ := coeff_quotPoly_shifted n (k - 1)
  rw [show (k - 1) + 1 = k by omega] at hcoeff; rw [hcoeff]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show j + (k - 1) + 1 = j + k by omega, show j + (k - 1) = j + k - 1 by omega]

/-- Pointwise shifted polynomial expansion of $P_n(x)$ around $x = -17$ on $\mathbb{C}$. -/
theorem quotPoly_eval_eq_shifted_sum (n : ℕ) (x : ℂ) :
    Polynomial.eval₂ (Int.castRingHom ℂ) x (quotPoly n) =
      ∑ k ∈ Finset.Icc 1 (4 * n - 1), ((coeffA n (-(k : ℤ)) : ℂ) -
        ∑ j ∈ Finset.range (3 * n + 1),
          (((j + k - 1).choose j : ℕ) : ℂ) * (coeffA n (j : ℤ) : ℂ) / (34 : ℂ) ^ (j + k)) *
        (x + 17) ^ (k - 1) := by
  rw [eval₂_int_eq_rat x (quotPoly n), quotPoly_map_rat_eq_shifted_sum n,
    ← coe_eval₂RingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_eval₂RingHom]
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_ofNat]; congr 1
  change ((coeffA n (-(k : ℤ)) - ∑ j ∈ Finset.range (3 * n + 1),
    ((j + k - 1).choose j : ℚ) * coeffA n (j : ℤ) / (34 : ℚ) ^ (j + k) : ℚ) : ℂ) = _
  push_cast; rfl

/-! ### Gaussian-integer Leibniz factorization and divisibility bounds for $A_j(n)$ -/

private def g4p : GaussianInt := ⟨4, 1⟩
private def g4m : GaussianInt := ⟨4, -1⟩
private def g2p : GaussianInt := ⟨-2, 1⟩
private def g2m : GaussianInt := ⟨-2, -1⟩
private lemma toComplex_g4p_mul_g4m : (g4p : ℂ) * (g4m : ℂ) = 17 := by
  rw [← GaussianInt.toComplex_mul, show g4p * g4m = (17 : GaussianInt) by decide]
  simp [GaussianInt.toComplex_def]
private lemma toComplex_g2p_mul_g2m : (g2p : ℂ) * (g2m : ℂ) = 5 := by
  rw [← GaussianInt.toComplex_mul, show g2p * g2m = (5 : GaussianInt) by decide]
  simp [GaussianInt.toComplex_def]
private lemma g4p_ne_zero : (g4p : ℂ) ≠ 0 := mt GaussianInt.toComplex_eq_zero.mp (by decide)
private lemma g4m_ne_zero : (g4m : ℂ) ≠ 0 := mt GaussianInt.toComplex_eq_zero.mp (by decide)
private lemma g2p_ne_zero : (g2p : ℂ) ≠ 0 := mt GaussianInt.toComplex_eq_zero.mp (by decide)
private lemma g2m_ne_zero : (g2m : ℂ) ≠ 0 := mt GaussianInt.toComplex_eq_zero.mp (by decide)
private def shiftRoot : Fin 5 → ℂ
  | 0 => -17 | 1 => -16 + 4 * I | 2 => -16 - 4 * I | 3 => -18 + 4 * I | 4 => -18 - 4 * I
private lemma coeff_shifted_numPoly_complex (n i : ℕ) :
    (((numPoly n).map (Int.castRingHom ℂ)).comp (X - 17)).coeff i =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 5 ↦ Finset.range (2 * n + 1)),
        if ∑ l : Fin 5, m l = i then
          ∏ l : Fin 5, (((2 * n).choose (m l) : ℂ) * (shiftRoot l) ^ (2 * n - m l)) else 0 := by
  have hmap := congrArg (fun p : ℂ[X] ↦ p.comp (X - 17)) (map_numPoly_complex n)
  have hf0 : (X : ℂ[X]).comp (X - 17) = X + C (shiftRoot 0) := by
    rw [X_comp, shiftRoot]; change X - C (17 : ℂ) = X + C (-17 : ℂ); rw [map_neg, sub_eq_add_neg]
  have hf1 : (X + 1 + 4 * C I).comp (X - 17) = X + C (shiftRoot 1) := by
    change (X + C 1 + C 4 * C I).comp (X - C 17) = X + C (-16 + 4 * I)
    simp only [add_comp, C_comp, X_comp, ← C_mul]
    ext k; rcases k with _ | _ | k <;> simp [coeff_X, coeff_one]; ring
  have hf2 : (X + 1 - 4 * C I).comp (X - 17) = X + C (shiftRoot 2) := by
    change (X + C 1 - C 4 * C I).comp (X - C 17) = X + C (-16 - 4 * I)
    simp only [sub_comp, add_comp, C_comp, X_comp, ← C_mul]
    ext k; rcases k with _ | _ | k <;> simp [coeff_X, coeff_one]; ring
  have hf3 : (X - 1 + 4 * C I).comp (X - 17) = X + C (shiftRoot 3) := by
    change (X - C 1 + C 4 * C I).comp (X - C 17) = X + C (-18 + 4 * I)
    simp only [sub_comp, add_comp, C_comp, X_comp, ← C_mul]
    ext k; rcases k with _ | _ | k <;> simp [coeff_X, coeff_one]; ring
  have hf4 : (X - 1 - 4 * C I).comp (X - 17) = X + C (shiftRoot 4) := by
    change (X - C 1 - C 4 * C I).comp (X - C 17) = X + C (-18 - 4 * I)
    simp only [sub_comp, C_comp, X_comp, ← C_mul]
    ext k; rcases k with _ | _ | k <;> simp [coeff_X, coeff_one]; ring
  have hprod : ((numPoly n).map (Int.castRingHom ℂ)).comp (X - 17) =
      ∏ l : Fin 5, (X + C (shiftRoot l)) ^ (2 * n) := by
    rw [hmap]; simp only [mul_comp, pow_comp, hf0, hf1, hf2, hf3, hf4, Fin.prod_univ_five]
  have hbinom : ∀ l : Fin 5, (X + C (shiftRoot l)) ^ (2 * n) = ∑ k ∈ Finset.range (2 * n + 1),
      C (((2 * n).choose k : ℂ) * (shiftRoot l) ^ (2 * n - k)) * X ^ k := fun l ↦
    (as_sum_range' _ (2 * n + 1)
      (natDegree_pow_le.trans_lt (by rw [natDegree_X_add_C]; omega))).trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [C_mul_X_pow_eq_monomial, coeff_X_add_C_pow, mul_comm])
  have hexpand : (∏ l : Fin 5, (X + C (shiftRoot l)) ^ (2 * n)) =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 5 ↦ Finset.range (2 * n + 1)),
        ∏ l : Fin 5, (C (((2 * n).choose (m l) : ℂ) * (shiftRoot l) ^ (2 * n - m l)) *
          X ^ (m l)) := by simp_rw [hbinom]; exact Finset.prod_univ_sum _ _
  rw [hprod, hexpand, finsetSum_coeff]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod, coeff_C_mul_X_pow]
  by_cases hsum : ∑ l : Fin 5, m l = i; · simp [hsum]
  simp [hsum, Ne.symm hsum]
private lemma prod_shiftRoot_pow_eq (n : ℕ) (m : Fin 5 → ℕ) (hm : ∀ l, m l ≤ 2 * n) :
    (∏ l : Fin 5, (shiftRoot l) ^ (2 * n - m l)) =
      (-1 : ℂ) ^ ((2 * n - m 0) + (2 * n - m 1) + (2 * n - m 2)) *
        (2 : ℂ) ^ (12 * n - 2 * m 1 - 2 * m 2 - m 3 - m 4) *
        (g4p : ℂ) ^ (6 * n - m 0 - m 2 - m 3) * (g4m : ℂ) ^ (6 * n - m 0 - m 1 - m 4) *
        (g2p : ℂ) ^ (2 * n - m 3) * (g2m : ℂ) ^ (2 * n - m 4) := by
  have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2; have hm3 := hm 3; have hm4 := hm 4
  have hs0 : shiftRoot 0 = (-1 : ℂ) * (g4p : ℂ) * (g4m : ℂ) := by
    rw [shiftRoot, mul_assoc, toComplex_g4p_mul_g4m]; norm_num
  have hs1 : shiftRoot 1 = (-1 : ℂ) * (2 : ℂ) ^ 2 * (g4m : ℂ) := by
    simp only [shiftRoot, g4m, GaussianInt.toComplex_def']; push_cast; ring
  have hs2 : shiftRoot 2 = (-1 : ℂ) * (2 : ℂ) ^ 2 * (g4p : ℂ) := by
    simp only [shiftRoot, g4p, GaussianInt.toComplex_def']; push_cast; ring
  have hs3 : shiftRoot 3 = (2 : ℂ) * (g4p : ℂ) * (g2p : ℂ) := by
    simp only [shiftRoot, g4p, g2p, GaussianInt.toComplex_def']
    push_cast; linear_combination -2 * Complex.I_sq
  have hs4 : shiftRoot 4 = (2 : ℂ) * (g4m : ℂ) * (g2m : ℂ) := by
    simp only [shiftRoot, g4m, g2m, GaussianInt.toComplex_def']
    push_cast; linear_combination -2 * Complex.I_sq
  rw [Fin.prod_univ_five, hs0, hs1, hs2, hs3, hs4]; simp only [mul_pow, ← pow_mul]
  rw [← show 2 * (2 * n - m 1) + 2 * (2 * n - m 2) + (2 * n - m 3) + (2 * n - m 4) =
        12 * n - 2 * m 1 - 2 * m 2 - m 3 - m 4 by omega,
    ← show (2 * n - m 0) + (2 * n - m 2) + (2 * n - m 3) = 6 * n - m 0 - m 2 - m 3 by omega,
    ← show (2 * n - m 0) + (2 * n - m 1) + (2 * n - m 4) = 6 * n - m 0 - m 1 - m 4 by omega]
  simp only [pow_add]; ring
private lemma cast_complex_coeffA_leibniz (n : ℕ) {j : ℤ} (hj : j ≤ 3 * (n : ℤ)) :
    (coeffA n j : ℂ) = ∑ m₀ ∈ Finset.range ((3 * (n : ℤ) - j).toNat + 1),
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 5 ↦ Finset.range (2 * n + 1)),
        if m₀ + ∑ l : Fin 5, m l = (3 * (n : ℤ) - j).toNat then
          (((3 * n + m₀).choose m₀ : ℂ) * ∏ l : Fin 5, ((2 * n).choose (m l) : ℂ)) *
            (∏ l : Fin 5, (shiftRoot l) ^ (2 * n - m l)) / (34 : ℂ) ^ (3 * n + 1 + m₀) else 0 := by
  rw [coeffA_of_le hj]; push_cast; refine Finset.sum_congr rfl fun m₀ hm₀ ↦ ?_
  rw [Finset.mem_range] at hm₀
  have hmap : (((numPoly n).map (Int.castRingHom ℚ)).comp (X - 17)).map (algebraMap ℚ ℂ) =
      ((numPoly n).map (Int.castRingHom ℂ)).comp (X - 17) := by
    rw [Polynomial.map_comp, Polynomial.map_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext x; simp]; simp
  have hcast_coeff : ((((numPoly n).map (Int.castRingHom ℚ)).comp (X - 17)).coeff
        ((3 * (n : ℤ) - j).toNat - m₀) : ℂ) =
      (((numPoly n).map (Int.castRingHom ℂ)).comp (X - 17)).coeff
        ((3 * (n : ℤ) - j).toNat - m₀) := by rw [← hmap, coeff_map]; rfl
  rw [hcast_coeff, coeff_shifted_numPoly_complex, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with h1 h2; · rw [Finset.prod_mul_distrib]; ring
  · exfalso; omega
  · exfalso; omega
  · simp
private lemma exists_int_mul_coeffA_of_gaussianInt (n : ℕ) {j : ℤ} (hj : j ≤ 3 * (n : ℤ))
    (c : ℚ) (gTerm : ℕ → (Fin 5 → ℕ) → GaussianInt)
    (hterm : ∀ m₀ : ℕ, ∀ m : Fin 5 → ℕ, (∀ l, m l ≤ 2 * n) →
      m₀ + (m 0 + m 1 + m 2 + m 3 + m 4) = (3 * (n : ℤ) - j).toNat → (gTerm m₀ m : ℂ) = (c : ℂ) *
        ((((3 * n + m₀).choose m₀ : ℂ) * ∏ l : Fin 5, ((2 * n).choose (m l) : ℂ)) *
          (∏ l : Fin 5, (shiftRoot l) ^ (2 * n - m l)) / (34 : ℂ) ^ (3 * n + 1 + m₀))) :
    ∃ k : ℤ, (k : ℚ) = c * coeffA n j := by
  let K : ℕ := (3 * (n : ℤ) - j).toNat
  let Z : GaussianInt := ∑ m₀ ∈ Finset.range (K + 1),
    ∑ m ∈ Fintype.piFinset (fun _ : Fin 5 ↦ Finset.range (2 * n + 1)),
      if m₀ + ∑ l : Fin 5, m l = K then gTerm m₀ m else 0
  have hZ : (Z : ℂ) = ((c * coeffA n j : ℚ) : ℂ) := by
    push_cast; rw [cast_complex_coeffA_leibniz n hj, Finset.mul_sum]; simp only [Z, K, map_sum]
    refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Fintype.mem_piFinset] at hm; split_ifs with hsum
    · exact hterm m₀ m (fun l ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm l)))
        (by simpa [Fin.sum_univ_five, add_assoc] using hsum)
    · simp
  refine ⟨Z.re, ?_⟩; have hre := congrArg Complex.re hZ
  rw [← GaussianInt.intCast_re, Complex.ratCast_re] at hre
  exact Rat.cast_injective (α := ℝ) (by simpa using hre)

/-- Scaled Gaussian-integer divisibility of the partial-fraction coefficients $A_j(n)$: for every
$0 \le j \le 3n$, $(2^{3n+2j-1} 5^{-n+j} 17^{-1+j})^{-1} A_j(n) \in \mathbb{Z}$. -/
theorem exists_int_coeffA_scaled (n : ℕ) {j : ℕ} (hj : j ≤ 3 * n) :
    ∃ m : ℤ, (m : ℚ) = ((2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1) *
      (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ)) * (17 : ℚ) ^ (-1 + (j : ℤ)))⁻¹ * coeffA n (j : ℤ) := by
  refine exists_int_mul_coeffA_of_gaussianInt n (by omega) _
    (fun m₀ m ↦ ((-1 : GaussianInt) ^ ((2 * n - m 0) + (2 * n - m 1) + (2 * n - m 2))) *
      (((3 * n + m₀).choose m₀ : GaussianInt) * ∏ l : Fin 5, ((2 * n).choose (m l) : GaussianInt)) *
      (2 : GaussianInt) ^ (m₀ + 2 * m 0 + m 3 + m 4) * g4p ^ (m 1 + m 4) * g4m ^ (m 2 + m 3) *
      g2p ^ (m₀ + m 0 + m 1 + m 2 + m 4) * g2m ^ (m₀ + m 0 + m 1 + m 2 + m 3)) ?_
  intro m₀ m hm_le hm_sum
  have hm0 := hm_le 0; have hm1 := hm_le 1; have hm2 := hm_le 2; have hm3 := hm_le 3
  have hm4 := hm_le 4; rw [prod_shiftRoot_pow_eq n m hm_le]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast, map_prod]; push_cast
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  rw [show (34 : ℂ) = 2 * (g4p : ℂ) * (g4m : ℂ) by rw [mul_assoc, toComplex_g4p_mul_g4m]; norm_num,
    ← toComplex_g2p_mul_g2m, ← toComplex_g4p_mul_g4m, div_eq_mul_inv, mul_pow, mul_pow]
  simp only [mul_zpow, mul_inv_rev, ← zpow_natCast, ← zpow_neg]
  rw [show ((m₀ + 2 * m 0 + m 3 + m 4 : ℕ) : ℤ) = -(3 * (n : ℤ) + 2 * (j : ℤ) - 1) +
        ((12 * n - 2 * m 1 - 2 * m 2 - m 3 - m 4 : ℕ) : ℤ) + -((3 * n + 1 + m₀ : ℕ) : ℤ) by omega,
    show ((m 1 + m 4 : ℕ) : ℤ) = -(-1 + (j : ℤ)) + ((6 * n - m 0 - m 2 - m 3 : ℕ) : ℤ) +
        -((3 * n + 1 + m₀ : ℕ) : ℤ) by omega,
    show ((m 2 + m 3 : ℕ) : ℤ) = -(-1 + (j : ℤ)) + ((6 * n - m 0 - m 1 - m 4 : ℕ) : ℤ) +
        -((3 * n + 1 + m₀ : ℕ) : ℤ) by omega,
    show ((m₀ + m 0 + m 1 + m 2 + m 4 : ℕ) : ℤ) =
        -(-(n : ℤ) + (j : ℤ)) + ((2 * n - m 3 : ℕ) : ℤ) by omega,
    show ((m₀ + m 0 + m 1 + m 2 + m 3 : ℕ) : ℤ) =
        -(-(n : ℤ) + (j : ℤ)) + ((2 * n - m 4 : ℕ) : ℤ) by omega]
  simp only [zpow_add₀ h2ne, zpow_add₀ g4p_ne_zero, zpow_add₀ g4m_ne_zero,
    zpow_add₀ g2p_ne_zero, zpow_add₀ g2m_ne_zero]; ring

/-- General $34$-adic integrality of the Laurent coefficients $A_j(n)$: for every $n \ge 1$ and
every integer $j \le 3n$, $17 \cdot 34^{-j} A_j(n) \in \mathbb{Z}$. -/
theorem exists_int_seventeen_mul_zpow_coeffA {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : j ≤ 3 * (n : ℤ)) :
    ∃ m : ℤ, (m : ℚ) = 17 * (34 : ℚ) ^ (-j) * coeffA n j := by
  refine exists_int_mul_coeffA_of_gaussianInt n hj _
    (fun m₀ m ↦ ((-1 : GaussianInt) ^ ((2 * n - m 0) + (2 * n - m 1) + (2 * n - m 2))) *
      (((3 * n + m₀).choose m₀ : GaussianInt) * ∏ l : Fin 5, ((2 * n).choose (m l) : GaussianInt)) *
      (2 : GaussianInt) ^ ((2 * n - m 1) + (2 * n - m 2) + (2 * n - 1) + m 0) *
      g4p ^ (m 1 + m 4) * g4m ^ (m 2 + m 3) * g2p ^ (2 * n - m 3) * g2m ^ (2 * n - m 4)) ?_
  intro m₀ m hm_le hm_sum
  have hm0 := hm_le 0; have hm1 := hm_le 1; have hm2 := hm_le 2; have hm3 := hm_le 3
  have hm4 := hm_le 4; rw [prod_shiftRoot_pow_eq n m hm_le]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast, map_prod]; push_cast
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  rw [show (34 : ℂ) = 2 * (g4p : ℂ) * (g4m : ℂ) by rw [mul_assoc, toComplex_g4p_mul_g4m]; norm_num,
    ← toComplex_g4p_mul_g4m, div_eq_mul_inv, mul_pow, mul_pow, mul_zpow, mul_zpow]
  simp only [mul_inv_rev, ← zpow_natCast, ← zpow_neg]
  rw [show (((2 * n - m 1) + (2 * n - m 2) + (2 * n - 1) + m 0 : ℕ) : ℤ) =
        -j + ((12 * n - 2 * m 1 - 2 * m 2 - m 3 - m 4 : ℕ) : ℤ) +
          -((3 * n + 1 + m₀ : ℕ) : ℤ) by omega,
    show ((m 1 + m 4 : ℕ) : ℤ) = 1 + -j + ((6 * n - m 0 - m 2 - m 3 : ℕ) : ℤ) +
        -((3 * n + 1 + m₀ : ℕ) : ℤ) by omega,
    show ((m 2 + m 3 : ℕ) : ℤ) = 1 + -j + ((6 * n - m 0 - m 1 - m 4 : ℕ) : ℤ) +
        -((3 * n + 1 + m₀ : ℕ) : ℤ) by omega]
  simp only [zpow_add₀ h2ne, zpow_add₀ g4p_ne_zero, zpow_add₀ g4m_ne_zero, zpow_one]; ring

/-! ### Concrete coefficient evaluations -/

@[simp, grind =] theorem coeffA_zero_zero : coeffA 0 0 = 1 / 34 := by
  rw [coeffA_of_le (by omega)]; simp

/-- Explicit value of the leading simple-pole residue coefficient $A_0(1) = -293248 / 17$. -/
theorem coeffA_one_zero : coeffA 1 0 = -293248 / 17 := by
  rw [coeffA_of_le (by omega), show (3 * ((1 : ℕ) : ℤ) - 0).toNat = 3 by decide]
  have hp : ((numPoly 1).map (Int.castRingHom ℚ)).comp (X - 17) =
      2471687065600 - 1395776225280 * X + 356342012416 * X ^ 2 - 54157767680 * X ^ 3 +
        X ^ 4 * (5426102160 - 374462400 * X + 18026408 * X ^ 2 -
          597720 * X ^ 3 + 13065 * X ^ 4 - 170 * X ^ 5 + X ^ 6) := by
    simp only [numPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_ofNat, mul_comp, pow_comp, add_comp, X_comp, ofNat_comp]
    ring
  rw [hp]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc : ∀ (P R : ℚ[X]) (k : ℕ), k ≤ 3 → (P + X ^ 4 * R).coeff k = P.coeff k := fun P R k hk ↦ by
    rw [coeff_add, mul_comm (X ^ 4), coeff_mul_X_pow']; simp [show ¬ 4 ≤ k by omega]
  rw [hc _ _ 3 (by decide), hc _ _ 2 (by decide), hc _ _ 1 (by decide), hc _ _ 0 (by decide)]
  simp only [coeff_sub, coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X, coeff_ofNat_zero,
    coeff_ofNat_succ, Nat.choose_zero_right, show (4 : ℕ).choose 1 = 4 by decide,
    show (5 : ℕ).choose 2 = 10 by decide, show (6 : ℕ).choose 3 = 20 by decide]
  norm_num

end Papers.arxiv_2608_19782
