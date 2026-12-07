module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2608_23489.BlowUpCharts

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chart Linearizations at Blow-Up Equilibria

Jacobian linearizations, eigenvalues, and eigenvectors at the blow-up equilibria
$Q_1^-, P_1 \in K_1$ (Lemma 7), $Q_2^0 \in K_2$ (Lemma 8), and $Q_3^+, P_3 \in K_3$ (Lemma 9)
from Zak Sattar, *Geometric desingularisation of the sharp-to-smooth travelling wave transition*
(`arXiv:2608.23489v2`, Sections 2.2–2.4).

## Main declarations

- **Chart $K_1$ linearization at $Q_1^-$ and $P_1$ (Lemma 7)**:
  `Papers.arxiv_2608_23489.jacobianK1Q1Minus`, `Papers.arxiv_2608_23489.jacobianK1P1`,
  `Papers.arxiv_2608_23489.hasFDerivAt_chartK1Field_equilQ1Minus`,
  `Papers.arxiv_2608_23489.hasFDerivAt_chartK1Field_equilP1`,
  `Papers.arxiv_2608_23489.lemma7_equilQ1Minus_spectrum`,
  `Papers.arxiv_2608_23489.lemma7_equilP1_spectrum`.
- **Chart $K_2$ linearization at $Q_2^0$ (Lemma 8)**:
  `Papers.arxiv_2608_23489.jacobianK2Q2Zero`,
  `Papers.arxiv_2608_23489.hasFDerivAt_chartK2Field_equilQ2Zero`,
  `Papers.arxiv_2608_23489.lemma8_equilQ2Zero_spectrum`.
- **Chart $K_3$ linearization at $Q_3^+$ and $P_3$ (Lemma 9)**:
  `Papers.arxiv_2608_23489.jacobianK3Q3Plus`, `Papers.arxiv_2608_23489.jacobianK3P3`,
  `Papers.arxiv_2608_23489.hasFDerivAt_chartK3Field_equilQ3Plus`,
  `Papers.arxiv_2608_23489.hasFDerivAt_chartK3Field_equilP3`,
  `Papers.arxiv_2608_23489.lemma9_equilQ3Plus_spectrum`,
  `Papers.arxiv_2608_23489.lemma9_equilP3_spectrum`.

## Source correspondence

- Section 2.2 (Lemma 7, lines 295–298): `jacobianK1Q1Minus`, `jacobianK1P1`,
  `hasFDerivAt_chartK1Field_equilQ1Minus`, `hasFDerivAt_chartK1Field_equilP1`,
  `lemma7_equilQ1Minus_spectrum`, `lemma7_equilP1_spectrum`.
- Section 2.3 (Lemma 8, lines 351–355): `jacobianK2Q2Zero`,
  `hasFDerivAt_chartK2Field_equilQ2Zero`, `lemma8_equilQ2Zero_spectrum`.
- Section 2.4 (Lemma 9, lines 405–409): `jacobianK3Q3Plus`,
  `jacobianK3P3`, `hasFDerivAt_chartK3Field_equilQ3Plus`, `hasFDerivAt_chartK3Field_equilP3`,
  `lemma9_equilQ3Plus_spectrum`, `lemma9_equilP3_spectrum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_23489

open Filter

/-! ### Private Algebraic and Calculus Helpers -/

private lemma one_add_natCast_pos_lin (n : ℕ) : (0 : ℝ) < 1 + (n : ℝ) := by positivity

private lemma sqrt_one_add_pos (n : ℕ) : (0 : ℝ) < √(1 + (n : ℝ)) :=
  Real.sqrt_pos.mpr (one_add_natCast_pos_lin n)

private lemma sqrt_one_add_ne_zero (n : ℕ) : √(1 + (n : ℝ)) ≠ 0 :=
  (sqrt_one_add_pos n).ne'

/-- Continuous linear map on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ defined by a
$3 \times 3$ scalar matrix with entries `a11` through `a33`. -/
@[expose] noncomputable def linTripleCLM
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (a11 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      a12 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      a13 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((a21 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        a22 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        a23 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (a31 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        a32 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        a33 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

@[simp] theorem linTripleCLM_apply
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) (v : ℝ × ℝ × ℝ) :
    linTripleCLM a11 a12 a13 a21 a22 a23 a31 a32 a33 v =
      (a11 * v.1 + a12 * v.2.1 + a13 * v.2.2,
       a21 * v.1 + a22 * v.2.1 + a23 * v.2.2,
       a31 * v.1 + a32 * v.2.1 + a33 * v.2.2) := by
  simp [linTripleCLM]

private lemma hasFDerivAt_coord1 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt

private lemma hasFDerivAt_coord2 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt

private lemma hasFDerivAt_coord3 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt

private lemma hasFDerivAt_coord1_pow (n : ℕ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ n)
      (((n : ℝ) * p.1 ^ (n - 1)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
  (hasDerivAt_pow n p.1).comp_hasFDerivAt p (hasFDerivAt_coord1 p)

private lemma hasFDerivAt_coord2_pow (n : ℕ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ n)
      (((n : ℝ) * p.2.1 ^ (n - 1)) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
  (hasDerivAt_pow n p.2.1).comp_hasFDerivAt p (hasFDerivAt_coord2 p)

private lemma hasFDerivAt_coord3_pow (n : ℕ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ n)
      (((n : ℝ) * p.2.2 ^ (n - 1)) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
  (hasDerivAt_pow n p.2.2).comp_hasFDerivAt p (hasFDerivAt_coord3 p)

/-! ### 1. Chart $K_1$ Linearization at $Q_1^-$ and $P_1$ (Lemma 7) -/

/-- Jacobian linear map of `chartK1Field n` at $Q_1^- = (1, c_{\min}, 0)$. -/
@[expose] noncomputable def jacobianK1Q1Minus (n : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  linTripleCLM ((n : ℝ) / √(1 + (n : ℝ))) 1 0 0 (-√(1 + (n : ℝ))) 0 0 0 0

/-- Definitional unfolding of `jacobianK1Q1Minus`. -/
theorem jacobianK1Q1Minus_def (n : ℕ) :
    jacobianK1Q1Minus n =
      linTripleCLM ((n : ℝ) / √(1 + (n : ℝ))) 1 0 0 (-√(1 + (n : ℝ))) 0 0 0 0 := rfl

@[simp, grind =] theorem jacobianK1Q1Minus_apply (n : ℕ) (v : ℝ × ℝ × ℝ) :
    jacobianK1Q1Minus n v =
      ((n : ℝ) / √(1 + (n : ℝ)) * v.1 + v.2.1, -√(1 + (n : ℝ)) * v.2.1, 0) := by
  simp [jacobianK1Q1Minus_def]

/-- Jacobian linear map of `chartK1Field n` at $P_1 = (0, c_{\min}, 0)$. -/
@[expose] noncomputable def jacobianK1P1 (n : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  linTripleCLM (-1 / √(1 + (n : ℝ))) 0 0 0 (√(1 + (n : ℝ))) 0 0 0 (√(1 + (n : ℝ)))

/-- Definitional unfolding of `jacobianK1P1`. -/
theorem jacobianK1P1_def (n : ℕ) :
    jacobianK1P1 n =
      linTripleCLM (-1 / √(1 + (n : ℝ))) 0 0 0 (√(1 + (n : ℝ))) 0 0 0 (√(1 + (n : ℝ))) := rfl

@[simp, grind =] theorem jacobianK1P1_apply (n : ℕ) (v : ℝ × ℝ × ℝ) :
    jacobianK1P1 n v =
      (-1 / √(1 + (n : ℝ)) * v.1, √(1 + (n : ℝ)) * v.2.1, √(1 + (n : ℝ)) * v.2.2) := by
  simp [jacobianK1P1_def]

private lemma hasFDerivAt_chartK1Field {n : ℕ} (hn : 1 ≤ n) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (chartK1Field n)
      (linTripleCLM
        ((1 + (n : ℝ)) * p.1 ^ n * p.2.1 - minWaveSpeed n) (p.1 ^ (1 + n)) 0
        (minWaveSpeed n * p.2.2 - (1 + (n : ℝ)) * p.1 ^ n * p.2.1 * p.2.2 +
          (n : ℝ) * p.1 ^ (n - 1) * (1 - (1 + (n : ℝ)) * p.2.1 ^ 2))
        ((1 + (n : ℝ)) * minWaveSpeed n - p.1 ^ (1 + n) * p.2.2 -
          2 * (1 + (n : ℝ)) * p.1 ^ n * p.2.1)
        (minWaveSpeed n * p.1 - p.1 ^ (1 + n) * p.2.1)
        (-(1 + (n : ℝ)) * (n : ℝ) * p.1 ^ (n - 1) * p.2.1 * p.2.2)
        (-(1 + (n : ℝ)) * p.1 ^ n * p.2.2)
        (-(1 + (n : ℝ)) * (p.1 ^ n * p.2.1 - minWaveSpeed n))) p := by
  have hp1_succ : p.1 ^ (n - 1) * p.1 = p.1 ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hp1_1n : p.1 ^ (1 + n) = p.1 * p.1 ^ n := by rw [add_comm, pow_succ']
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 * (q.1 ^ n * q.2.1 - minWaveSpeed n))
      (((1 + (n : ℝ)) * p.1 ^ n * p.2.1 - minWaveSpeed n) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (p.1 ^ (1 + n)) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (0 : ℝ) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
    refine ((hasFDerivAt_coord1 p).mul (((hasFDerivAt_coord1_pow n p).mul
      (hasFDerivAt_coord2 p)).sub (hasFDerivAt_const _ _))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      zero_mul, add_zero, sub_zero, Pi.mul_apply, Pi.sub_apply]
    calc
      p.1 * (p.1 ^ n * v.2.1 + p.2.1 * ((n : ℝ) * p.1 ^ (n - 1) * v.1)) +
          (p.1 ^ n * p.2.1 - minWaveSpeed n) * v.1
          = ((n : ℝ) * (p.1 ^ (n - 1) * p.1) * p.2.1 + p.1 ^ n * p.2.1 - minWaveSpeed n) * v.1 +
              (p.1 * p.1 ^ n) * v.2.1 := by ring
      _ = ((1 + (n : ℝ)) * p.1 ^ n * p.2.1 - minWaveSpeed n) * v.1 +
            p.1 ^ (1 + n) * v.2.1 := by rw [hp1_succ, ← hp1_1n]; ring
  have h2_eq : (fun q : ℝ × ℝ × ℝ ↦
      minWaveSpeed n * q.1 * q.2.2 + (minWaveSpeed n - q.1 ^ (1 + n) * q.2.2) * q.2.1 -
        q.1 ^ n * q.2.1 ^ 2 - (1 - q.1 ^ n) -
        (n : ℝ) * (q.1 ^ n * q.2.1 - minWaveSpeed n) * q.2.1) =
      fun q : ℝ × ℝ × ℝ ↦
        (1 + (n : ℝ)) * minWaveSpeed n * q.2.1 - 1 + minWaveSpeed n * q.1 * q.2.2 -
          q.1 ^ (1 + n) * q.2.1 * q.2.2 + q.1 ^ n * (1 - (1 + (n : ℝ)) * q.2.1 ^ 2) := by
    ext q; ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦
      minWaveSpeed n * q.1 * q.2.2 + (minWaveSpeed n - q.1 ^ (1 + n) * q.2.2) * q.2.1 -
        q.1 ^ n * q.2.1 ^ 2 - (1 - q.1 ^ n) -
        (n : ℝ) * (q.1 ^ n * q.2.1 - minWaveSpeed n) * q.2.1)
      ((minWaveSpeed n * p.2.2 - (1 + (n : ℝ)) * p.1 ^ n * p.2.1 * p.2.2 +
          (n : ℝ) * p.1 ^ (n - 1) * (1 - (1 + (n : ℝ)) * p.2.1 ^ 2)) •
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        ((1 + (n : ℝ)) * minWaveSpeed n - p.1 ^ (1 + n) * p.2.2 -
          2 * (1 + (n : ℝ)) * p.1 ^ n * p.2.1) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (minWaveSpeed n * p.1 - p.1 ^ (1 + n) * p.2.1) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
    rw [h2_eq]
    have ht1 := (((hasFDerivAt_coord2 p).const_mul ((1 + (n : ℝ)) * minWaveSpeed n)).sub
      (hasFDerivAt_const (1 : ℝ) p))
    have ht2 := (((hasFDerivAt_coord1 p).const_mul (minWaveSpeed n)).mul (hasFDerivAt_coord3 p))
    have ht3 := (((hasFDerivAt_coord1_pow (1 + n) p).mul (hasFDerivAt_coord2 p)).mul
      (hasFDerivAt_coord3 p))
    have ht4 := ((hasFDerivAt_coord1_pow n p).mul
      ((hasFDerivAt_const (1 : ℝ) p).sub
        ((hasFDerivAt_coord2_pow 2 p).const_mul (1 + (n : ℝ)))))
    refine (((ht1.add ht2).sub ht3).add ht4).congr_fderiv ?_
    have hpow_1n_sub : ((1 + n : ℕ) : ℝ) * p.1 ^ (1 + n - 1) = (1 + (n : ℝ)) * p.1 ^ n := by
      rw [show 1 + n - 1 = n by omega]; push_cast; ring
    have hpow_2_sub : ((2 : ℕ) : ℝ) * p.2.1 ^ (2 - 1) = 2 * p.2.1 := by norm_num
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', zero_apply, smul_eq_mul,
      sub_zero, Pi.mul_apply, Pi.sub_apply, hpow_1n_sub, hpow_2_sub]
    ring
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦
      -(1 + (n : ℝ)) * q.2.2 * (q.1 ^ n * q.2.1 - minWaveSpeed n))
      ((-(1 + (n : ℝ)) * (n : ℝ) * p.1 ^ (n - 1) * p.2.1 * p.2.2) •
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-(1 + (n : ℝ)) * p.1 ^ n * p.2.2) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (-(1 + (n : ℝ)) * (p.1 ^ n * p.2.1 - minWaveSpeed n)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
    refine ((((hasFDerivAt_coord3 p).const_mul (-(1 + (n : ℝ)))).mul
      (((hasFDerivAt_coord1_pow n p).mul (hasFDerivAt_coord2 p)).sub
        (hasFDerivAt_const _ _)))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      sub_zero, Pi.mul_apply, Pi.sub_apply]; ring
  exact h1.prodMk (h2.prodMk h3)

/-- Fréchet derivative of `chartK1Field n` at $Q_1^- = (1, c_{\min}, 0)$ for $n \ge 1$. -/
theorem hasFDerivAt_chartK1Field_equilQ1Minus {n : ℕ} (hn : 1 ≤ n) :
    HasFDerivAt (chartK1Field n) (jacobianK1Q1Minus n) (equilQ1Minus n) := by
  have h1n : (1 + (n : ℝ)) * minWaveSpeed n = √(1 + (n : ℝ)) := one_add_mul_minWaveSpeed n
  have hsq : 1 - (1 + (n : ℝ)) * minWaveSpeed n ^ 2 = 0 := by
    linarith [one_add_mul_minWaveSpeed_sq n]
  refine (hasFDerivAt_chartK1Field hn (equilQ1Minus n)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [jacobianK1Q1Minus_def, linTripleCLM_apply, equilQ1Minus_def,
    one_pow, mul_zero, sub_zero, zero_mul, sub_self, one_mul]
  ext
  · simp only [minWaveSpeed_def]; ring
  · linear_combination (n : ℝ) * v.1 * hsq - v.2.1 * h1n
  · simp

/-- Fréchet derivative of `chartK1Field n` at $P_1 = (0, c_{\min}, 0)$ for $n \ge 1$. -/
theorem hasFDerivAt_chartK1Field_equilP1 {n : ℕ} (hn : 1 ≤ n) :
    HasFDerivAt (chartK1Field n) (jacobianK1P1 n) (equilP1 n) := by
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  have h01n : (0 : ℝ) ^ (1 + n) = 0 := zero_pow (by omega)
  have hsq : 1 - (1 + (n : ℝ)) * minWaveSpeed n ^ 2 = 0 := by
    linarith [one_add_mul_minWaveSpeed_sq n]
  have h1n : (1 + (n : ℝ)) * minWaveSpeed n = √(1 + (n : ℝ)) := one_add_mul_minWaveSpeed n
  refine (hasFDerivAt_chartK1Field hn (equilP1 n)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [jacobianK1P1_def, linTripleCLM_apply, equilP1_def,
    h0n, h01n, mul_zero, zero_mul, sub_zero]
  ext
  · simp only [minWaveSpeed_def]; ring
  · rw [hsq, h1n]; ring
  · linear_combination v.2.2 * h1n

/-- First eigenvector action at $Q_1^-$:
$D F_{K_1}(Q_1^-)(1, 0, 0) = \frac{n}{\sqrt{1+n}}(1, 0, 0)$. -/
theorem fderiv_chartK1Field_equilQ1Minus_v1 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK1Field n) (equilQ1Minus n) (1, 0, 0) =
      ((n : ℝ) / √(1 + (n : ℝ))) • (1, 0, 0) := by
  rw [(hasFDerivAt_chartK1Field_equilQ1Minus hn).fderiv]; ext <;> simp

/-- Second eigenvector action at $Q_1^-$:
$D F_{K_1}(Q_1^-)\left(1, -\frac{1+2n}{\sqrt{1+n}}, 0\right) =
-\sqrt{1+n}\left(1, -\frac{1+2n}{\sqrt{1+n}}, 0\right)$. -/
theorem fderiv_chartK1Field_equilQ1Minus_v2 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK1Field n) (equilQ1Minus n) (1, -(1 + 2 * (n : ℝ)) / √(1 + (n : ℝ)), 0) =
      (-√(1 + (n : ℝ))) • (1, -(1 + 2 * (n : ℝ)) / √(1 + (n : ℝ)), 0) := by
  have hs_ne : √(1 + (n : ℝ)) ≠ 0 := sqrt_one_add_ne_zero n
  have hs_sq : √(1 + (n : ℝ)) * √(1 + (n : ℝ)) = 1 + (n : ℝ) :=
    Real.mul_self_sqrt (one_add_natCast_pos_lin n).le
  rw [(hasFDerivAt_chartK1Field_equilQ1Minus hn).fderiv]; ext
  · simp only [jacobianK1Q1Minus_apply, Prod.smul_fst, smul_eq_mul, mul_one]
    field_simp [hs_ne]; linarith [hs_sq]
  · simp
  · simp

/-- Third eigenvector action at $Q_1^-$: $D F_{K_1}(Q_1^-)(0, 0, 1) = 0 \cdot (0, 0, 1)$. -/
theorem fderiv_chartK1Field_equilQ1Minus_v3 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK1Field n) (equilQ1Minus n) (0, 0, 1) = (0 : ℝ) • (0, 0, 1) := by
  rw [(hasFDerivAt_chartK1Field_equilQ1Minus hn).fderiv]; ext <;> simp

/-- `Module.End.HasEigenvector` and `HasEigenvalue` decomposition of `chartK1Field n` at $Q_1^-$. -/
theorem lemma7_equilQ1Minus_spectrum {n : ℕ} (hn : 1 ≤ n) :
    let A : Module.End ℝ (ℝ × ℝ × ℝ) := (fderiv ℝ (chartK1Field n) (equilQ1Minus n)).toLinearMap
    A.HasEigenvector ((n : ℝ) / √(1 + (n : ℝ))) (1, 0, 0) ∧
    A.HasEigenvector (-√(1 + (n : ℝ))) (1, -(1 + 2 * (n : ℝ)) / √(1 + (n : ℝ)), 0) ∧
    A.HasEigenvector 0 (0, 0, 1) ∧
    A.HasEigenvalue ((n : ℝ) / √(1 + (n : ℝ))) ∧
    A.HasEigenvalue (-√(1 + (n : ℝ))) ∧
    A.HasEigenvalue 0 := by
  intro A
  have hv1 : A.HasEigenvector ((n : ℝ) / √(1 + (n : ℝ))) (1, 0, 0) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK1Field_equilQ1Minus_v1 hn), by simp⟩
  have hv2 : A.HasEigenvector (-√(1 + (n : ℝ))) (1, -(1 + 2 * (n : ℝ)) / √(1 + (n : ℝ)), 0) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK1Field_equilQ1Minus_v2 hn), by simp⟩
  have hv3 : A.HasEigenvector 0 (0, 0, 1) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK1Field_equilQ1Minus_v3 hn), by simp⟩
  exact ⟨hv1, hv2, hv3, Module.End.HasUnifEigenvector.hasUnifEigenvalue hv1,
    Module.End.HasUnifEigenvector.hasUnifEigenvalue hv2,
    Module.End.HasUnifEigenvector.hasUnifEigenvalue hv3⟩

/-- First eigenvector action at $P_1$:
$D F_{K_1}(P_1)(1, 0, 0) = -\frac{1}{\sqrt{1+n}}(1, 0, 0)$. -/
theorem fderiv_chartK1Field_equilP1_v1 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK1Field n) (equilP1 n) (1, 0, 0) = (-1 / √(1 + (n : ℝ))) • (1, 0, 0) := by
  rw [(hasFDerivAt_chartK1Field_equilP1 hn).fderiv]; ext <;> simp

/-- Second eigenvector action at $P_1$: $D F_{K_1}(P_1)(0, 1, 0) = \sqrt{1+n}(0, 1, 0)$. -/
theorem fderiv_chartK1Field_equilP1_v2 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK1Field n) (equilP1 n) (0, 1, 0) = √(1 + (n : ℝ)) • (0, 1, 0) := by
  rw [(hasFDerivAt_chartK1Field_equilP1 hn).fderiv]; ext <;> simp

/-- Third eigenvector action at $P_1$: $D F_{K_1}(P_1)(0, 0, 1) = \sqrt{1+n}(0, 0, 1)$. -/
theorem fderiv_chartK1Field_equilP1_v3 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK1Field n) (equilP1 n) (0, 0, 1) = √(1 + (n : ℝ)) • (0, 0, 1) := by
  rw [(hasFDerivAt_chartK1Field_equilP1 hn).fderiv]; ext <;> simp

/-- `Module.End.HasEigenvector` and `HasEigenvalue` decomposition of `chartK1Field n` at $P_1$. -/
theorem lemma7_equilP1_spectrum {n : ℕ} (hn : 1 ≤ n) :
    let A : Module.End ℝ (ℝ × ℝ × ℝ) := (fderiv ℝ (chartK1Field n) (equilP1 n)).toLinearMap
    A.HasEigenvector (-1 / √(1 + (n : ℝ))) (1, 0, 0) ∧
    A.HasEigenvector (√(1 + (n : ℝ))) (0, 1, 0) ∧
    A.HasEigenvector (√(1 + (n : ℝ))) (0, 0, 1) ∧
    A.HasEigenvalue (-1 / √(1 + (n : ℝ))) ∧
    A.HasEigenvalue (√(1 + (n : ℝ))) := by
  intro A
  have hv1 : A.HasEigenvector (-1 / √(1 + (n : ℝ))) (1, 0, 0) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK1Field_equilP1_v1 hn), by simp⟩
  have hv2 : A.HasEigenvector (√(1 + (n : ℝ))) (0, 1, 0) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK1Field_equilP1_v2 hn), by simp⟩
  have hv3 : A.HasEigenvector (√(1 + (n : ℝ))) (0, 0, 1) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK1Field_equilP1_v3 hn), by simp⟩
  exact ⟨hv1, hv2, hv3, Module.End.HasUnifEigenvector.hasUnifEigenvalue hv1,
    Module.End.HasUnifEigenvector.hasUnifEigenvalue hv2⟩

/-! ### 2. Chart $K_2$ Linearization at $Q_2^0$ (Lemma 8) -/

/-- Jacobian linear map of `chartK2Field n` at $Q_2^0 = (0, 0, 0)$. -/
@[expose] noncomputable def jacobianK2Q2Zero (n : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  linTripleCLM (-1 / √(1 + (n : ℝ))) 0 0
    (-(if n = 1 then (1 : ℝ) else 0)) (1 / √(1 + (n : ℝ))) (1 / √(1 + (n : ℝ)))
    0 0 0

/-- Definitional unfolding of `jacobianK2Q2Zero`. -/
theorem jacobianK2Q2Zero_def (n : ℕ) :
    jacobianK2Q2Zero n =
      linTripleCLM (-1 / √(1 + (n : ℝ))) 0 0
        (-(if n = 1 then (1 : ℝ) else 0)) (1 / √(1 + (n : ℝ))) (1 / √(1 + (n : ℝ)))
        0 0 0 := rfl

@[simp, grind =] theorem jacobianK2Q2Zero_apply (n : ℕ) (v : ℝ × ℝ × ℝ) :
    jacobianK2Q2Zero n v =
      (-1 / √(1 + (n : ℝ)) * v.1,
       -(if n = 1 then (1 : ℝ) else 0) * v.1 +
         1 / √(1 + (n : ℝ)) * v.2.1 + 1 / √(1 + (n : ℝ)) * v.2.2,
       0) := by
  simp [jacobianK2Q2Zero_def]

/-- Fréchet derivative of `chartK2Field n` at $Q_2^0 = (0, 0, 0)$ for $n \ge 1$. -/
theorem hasFDerivAt_chartK2Field_equilQ2Zero {n : ℕ} (hn : 1 ≤ n) :
    HasFDerivAt (chartK2Field n) (jacobianK2Q2Zero n) equilQ2Zero := by
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  have h01n : (0 : ℝ) ^ (1 + n) = 0 := zero_pow (by omega)
  have h02n : (0 : ℝ) ^ (2 * n) = 0 := zero_pow (by omega)
  have h0n1 : (n : ℝ) * (0 : ℝ) ^ (n - 1) = if n = 1 then 1 else 0 := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp
    · have hne : n - 1 ≠ 0 := by omega
      simp [hne, Nat.ne_of_gt hgt]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 * (q.2.2 ^ n * q.2.1 - minWaveSpeed n))
      ((-1 / √(1 + (n : ℝ))) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (0 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (0 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      equilQ2Zero := by
    refine ((hasFDerivAt_coord1 equilQ2Zero).mul (((hasFDerivAt_coord3_pow n equilQ2Zero).mul
      (hasFDerivAt_coord2 equilQ2Zero)).sub (hasFDerivAt_const _ _))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [equilQ2Zero_def, h0n, minWaveSpeed_def, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, zero_mul, mul_zero, zero_sub, zero_add, add_zero, sub_zero, Pi.mul_apply,
      Pi.sub_apply]
    ring
  have h2_eq : (fun q : ℝ × ℝ × ℝ ↦
      minWaveSpeed n * q.2.2 + (minWaveSpeed n - q.2.2 ^ (1 + n)) * q.2.1 -
        q.2.2 ^ n * q.2.1 ^ 2 - q.1 ^ n * (1 - q.2.2 ^ n * q.1 ^ n)) =
      fun q : ℝ × ℝ × ℝ ↦
        minWaveSpeed n * q.2.2 + minWaveSpeed n * q.2.1 - q.2.2 ^ (1 + n) * q.2.1 -
          q.2.2 ^ n * q.2.1 ^ 2 - q.1 ^ n + q.2.2 ^ n * q.1 ^ (2 * n) := by
    ext q; have h2n : q.1 ^ (2 * n) = q.1 ^ n * q.1 ^ n := by rw [two_mul, pow_add]
    rw [h2n]; ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦
      minWaveSpeed n * q.2.2 + (minWaveSpeed n - q.2.2 ^ (1 + n)) * q.2.1 -
        q.2.2 ^ n * q.2.1 ^ 2 - q.1 ^ n * (1 - q.2.2 ^ n * q.1 ^ n))
      ((-(if n = 1 then (1 : ℝ) else 0)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / √(1 + (n : ℝ))) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (1 / √(1 + (n : ℝ))) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      equilQ2Zero := by
    rw [h2_eq]
    have ht1 := ((hasFDerivAt_coord3 equilQ2Zero).const_mul (minWaveSpeed n)).add
      ((hasFDerivAt_coord2 equilQ2Zero).const_mul (minWaveSpeed n))
    have ht2 := (hasFDerivAt_coord3_pow (1 + n) equilQ2Zero).mul (hasFDerivAt_coord2 equilQ2Zero)
    have ht3 := (hasFDerivAt_coord3_pow n equilQ2Zero).mul (hasFDerivAt_coord2_pow 2 equilQ2Zero)
    have ht4 := hasFDerivAt_coord1_pow n equilQ2Zero
    have ht5 := (hasFDerivAt_coord3_pow n equilQ2Zero).mul
      (hasFDerivAt_coord1_pow (2 * n) equilQ2Zero)
    refine (((((ht1.sub ht2).sub ht3).sub ht4).add ht5)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [equilQ2Zero_def, h0n, h01n, h02n, h0n1, minWaveSpeed_def, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, zero_mul, add_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  have h3 : HasFDerivAt (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ))
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (0 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (0 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      equilQ2Zero := by
    refine (hasFDerivAt_const (0 : ℝ) equilQ2Zero).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp
  exact h1.prodMk (h2.prodMk h3)

/-- First eigenvector action at $Q_2^0$ for $n = 1$:
$D F_{K_2}(Q_2^0)(1, 1/\sqrt{2}, 0) = -\frac{1}{\sqrt{2}}(1, 1/\sqrt{2}, 0)$. -/
theorem fderiv_chartK2Field_equilQ2Zero_v1_one :
    fderiv ℝ (chartK2Field 1) equilQ2Zero (1, 1 / √2, 0) =
      (-1 / √2) • (1, 1 / √2, 0) := by
  have hs_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [(hasFDerivAt_chartK2Field_equilQ2Zero le_rfl).fderiv]
  ext
  · simp; norm_num
  · simp only [jacobianK2Q2Zero_apply, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      Nat.cast_one, ↓reduceIte, mul_one, mul_zero, add_zero]
    norm_num
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith [hs_sq]
  · simp

/-- First eigenvector action at $Q_2^0$ for $n > 1$:
$D F_{K_2}(Q_2^0)(1, 0, 0) = -\frac{1}{\sqrt{1+n}}(1, 0, 0)$. -/
theorem fderiv_chartK2Field_equilQ2Zero_v1_gt_one {n : ℕ} (hn : 1 < n) :
    fderiv ℝ (chartK2Field n) equilQ2Zero (1, 0, 0) =
      (-1 / √(1 + (n : ℝ))) • (1, 0, 0) := by
  rw [(hasFDerivAt_chartK2Field_equilQ2Zero (by omega)).fderiv]
  ext <;> simp [Nat.ne_of_gt hn]

/-- Second eigenvector action at $Q_2^0$ for $n \ge 1$:
$D F_{K_2}(Q_2^0)(0, 1, 0) = \frac{1}{\sqrt{1+n}}(0, 1, 0)$. -/
theorem fderiv_chartK2Field_equilQ2Zero_v2 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK2Field n) equilQ2Zero (0, 1, 0) =
      (1 / √(1 + (n : ℝ))) • (0, 1, 0) := by
  rw [(hasFDerivAt_chartK2Field_equilQ2Zero hn).fderiv]; ext <;> simp

/-- Third eigenvector action at $Q_2^0$ for $n \ge 1$:
$D F_{K_2}(Q_2^0)(0, -1, 1) = 0 \cdot (0, -1, 1)$. -/
theorem fderiv_chartK2Field_equilQ2Zero_v3 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK2Field n) equilQ2Zero (0, -1, 1) = (0 : ℝ) • (0, -1, 1) := by
  rw [(hasFDerivAt_chartK2Field_equilQ2Zero hn).fderiv]; ext <;> simp

/-- `Module.End.HasEigenvector` and `HasEigenvalue` decomposition of `chartK2Field n` at $Q_2^0$. -/
theorem lemma8_equilQ2Zero_spectrum {n : ℕ} (hn : 1 ≤ n) :
    let A : Module.End ℝ (ℝ × ℝ × ℝ) := (fderiv ℝ (chartK2Field n) equilQ2Zero).toLinearMap
    A.HasEigenvector (-1 / √(1 + (n : ℝ)))
        (if n = 1 then (1, 1 / √2, 0) else (1, 0, 0)) ∧
    A.HasEigenvector (1 / √(1 + (n : ℝ))) (0, 1, 0) ∧
    A.HasEigenvector 0 (0, -1, 1) ∧
    A.HasEigenvalue (-1 / √(1 + (n : ℝ))) ∧
    A.HasEigenvalue (1 / √(1 + (n : ℝ))) ∧
    A.HasEigenvalue 0 := by
  intro A
  have hv1 : A.HasEigenvector (-1 / √(1 + (n : ℝ)))
      (if n = 1 then (1, 1 / √2, 0) else (1, 0, 0)) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp⟩
      have hv := fderiv_chartK2Field_equilQ2Zero_v1_one
      norm_num at hv ⊢
      exact hv
    · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp [Nat.ne_of_gt hgt]⟩
      simpa [A, Nat.ne_of_gt hgt] using fderiv_chartK2Field_equilQ2Zero_v1_gt_one hgt
  have hv2 : A.HasEigenvector (1 / √(1 + (n : ℝ))) (0, 1, 0) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK2Field_equilQ2Zero_v2 hn), by simp⟩
  have hv3 : A.HasEigenvector 0 (0, -1, 1) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK2Field_equilQ2Zero_v3 hn), by simp⟩
  exact ⟨hv1, hv2, hv3, Module.End.HasUnifEigenvector.hasUnifEigenvalue hv1,
    Module.End.HasUnifEigenvector.hasUnifEigenvalue hv2,
    Module.End.HasUnifEigenvector.hasUnifEigenvalue hv3⟩

/-! ### 3. Chart $K_3$ Linearizations at $Q_3^+$ and $P_3$ (Lemma 9) -/

/-- Jacobian linear map of `chartK3Field n` at $Q_3^+ = (0, (1+n)^{-1/(2n)}, 0)$. -/
@[expose] noncomputable def jacobianK3Q3Plus (n : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  linTripleCLM 0 0 0
    (-(if n = 1 then 1 / √2 else 0)) (-1 / √(1 + (n : ℝ))) 0
    0 0 0

/-- Definitional unfolding of `jacobianK3Q3Plus`. -/
theorem jacobianK3Q3Plus_def (n : ℕ) :
    jacobianK3Q3Plus n =
      linTripleCLM 0 0 0
        (-(if n = 1 then 1 / √2 else 0)) (-1 / √(1 + (n : ℝ))) 0
        0 0 0 := rfl

@[simp, grind =] theorem jacobianK3Q3Plus_apply (n : ℕ) (v : ℝ × ℝ × ℝ) :
    jacobianK3Q3Plus n v =
      (0, -(if n = 1 then 1 / √2 else 0) * v.1 - 1 / √(1 + (n : ℝ)) * v.2.1, 0) := by
  simp only [jacobianK3Q3Plus_def, linTripleCLM_apply]; ring_nf

/-- Jacobian linear map of `chartK3Field n` at $P_3 = (0, 0, 0)$. -/
@[expose] noncomputable def jacobianK3P3 (n : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  linTripleCLM (-√(1 + (n : ℝ)) / (n : ℝ)) 0 0
    0 (1 / ((n : ℝ) * √(1 + (n : ℝ)))) 0
    0 0 (-√(1 + (n : ℝ)) / (n : ℝ))

/-- Definitional unfolding of `jacobianK3P3`. -/
theorem jacobianK3P3_def (n : ℕ) :
    jacobianK3P3 n =
      linTripleCLM (-√(1 + (n : ℝ)) / (n : ℝ)) 0 0
        0 (1 / ((n : ℝ) * √(1 + (n : ℝ)))) 0
        0 0 (-√(1 + (n : ℝ)) / (n : ℝ)) := rfl

@[simp, grind =] theorem jacobianK3P3_apply (n : ℕ) (v : ℝ × ℝ × ℝ) :
    jacobianK3P3 n v =
      (-√(1 + (n : ℝ)) / (n : ℝ) * v.1,
       1 / ((n : ℝ) * √(1 + (n : ℝ))) * v.2.1,
       -√(1 + (n : ℝ)) / (n : ℝ) * v.2.2) := by
  simp [jacobianK3P3_def]

private lemma hasFDerivAt_chartK3AuxF {n : ℕ} (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (chartK3AuxF n)
      ((-(n : ℝ) * p.1 ^ (n - 1) * (1 - p.2.1 ^ n * p.1 ^ n) +
          p.1 ^ n * p.2.1 ^ n * ((n : ℝ) * p.1 ^ (n - 1))) •
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-(n : ℝ) * p.2.1 ^ (n - 1) + minWaveSpeed n * p.2.2 -
          ((1 + n : ℕ) : ℝ) * p.2.1 ^ (1 + n - 1) * p.2.2 +
          p.1 ^ n * ((n : ℝ) * p.2.1 ^ (n - 1) * p.1 ^ n)) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (minWaveSpeed n * p.2.1 - p.2.1 ^ (1 + n)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
  have ht1 := (((hasFDerivAt_const (minWaveSpeed n) p).sub (hasFDerivAt_coord2_pow n p)).add
    (((hasFDerivAt_coord2 p).const_mul (minWaveSpeed n)).mul (hasFDerivAt_coord3 p))).sub
    ((hasFDerivAt_coord2_pow (1 + n) p).mul (hasFDerivAt_coord3 p))
  have ht2 := (hasFDerivAt_coord1_pow n p).mul
    ((hasFDerivAt_const (1 : ℝ) p).sub
      ((hasFDerivAt_coord2_pow n p).mul (hasFDerivAt_coord1_pow n p)))
  refine (ht1.sub ht2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
    zero_sub, Pi.mul_apply, Pi.sub_apply]
  ring

/-- Fréchet derivative of `chartK3Field n` at $Q_3^+ = (0, (1+n)^{-1/(2n)}, 0)$ for $n \ge 1$. -/
theorem hasFDerivAt_chartK3Field_equilQ3Plus {n : ℕ} (hn : 1 ≤ n) :
    HasFDerivAt (chartK3Field n) (jacobianK3Q3Plus n) (equilQ3Plus n) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  let r₃ : ℝ := 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ)))
  have hrn : r₃ ^ n = minWaveSpeed n := equilK3Plus_r3_pow hn
  have hr_succ : r₃ ^ (n - 1) * r₃ = r₃ ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hF0 : chartK3AuxF n (equilQ3Plus n) = 0 := by
    rw [chartK3AuxF_def, equilQ3Plus_def]; change minWaveSpeed n - r₃ ^ n +
      minWaveSpeed n * r₃ * 0 - r₃ ^ (1 + n) * 0 - (0 : ℝ) ^ n * (1 - r₃ ^ n * (0 : ℝ) ^ n) = 0
    rw [hrn, h0n]; ring
  have hF_deriv := hasFDerivAt_chartK3AuxF (n := n) (equilQ3Plus n)
  have hM0 : (equilQ3Plus n).2.1 ^ n - minWaveSpeed n -
      (1 / (n : ℝ)) * chartK3AuxF n (equilQ3Plus n) = 0 := by
    rw [hF0]; change r₃ ^ n - minWaveSpeed n - 1 / (n : ℝ) * 0 = 0; rw [hrn]; ring
  have hM_deriv := ((hasFDerivAt_coord2_pow n (equilQ3Plus n)).sub
    (hasFDerivAt_const (minWaveSpeed n) (equilQ3Plus n))).sub
    (hF_deriv.const_mul (1 / (n : ℝ)))
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦
      q.1 * (q.2.1 ^ n - minWaveSpeed n - (1 / (n : ℝ)) * chartK3AuxF n q))
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (0 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (0 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (equilQ3Plus n) := by
    refine ((hasFDerivAt_coord1 (equilQ3Plus n)).mul hM_deriv).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero,
      Pi.sub_apply, sub_apply]
    rw [show (equilQ3Plus n).2.1 ^ n - minWaveSpeed n -
        1 / (n : ℝ) * chartK3AuxF n (equilQ3Plus n) = 0 from hM0]
    simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 / (n : ℝ)) * chartK3AuxF n q)
      ((-(if n = 1 then 1 / √2 else 0)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-1 / √(1 + (n : ℝ))) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (0 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (equilQ3Plus n) := by
    have hF0' : chartK3AuxF n (0, r₃, 0) = 0 := hF0
    refine (((((hasFDerivAt_coord2 (equilQ3Plus n)).mul_const (1 / (n : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [div_eq_mul_inv])).mul hF_deriv)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, zero_mul, add_zero, mul_zero,
      equilQ3Plus_def]
    rw [show chartK3AuxF n (0, 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))), 0) = 0 from hF0',
      zero_mul, add_zero]
    have hcoeff_u : (r₃ / (n : ℝ)) * (-(n : ℝ) * (0 : ℝ) ^ (n - 1)) =
        -(if n = 1 then 1 / √2 else 0) := by
      rcases eq_or_lt_of_le hn with rfl | hgt
      · dsimp only [r₃]; norm_num [Real.sqrt_eq_rpow]
      · have hne : n - 1 ≠ 0 := by omega
        simp [hne, Nat.ne_of_gt hgt]
    have hcoeff_r : (r₃ / (n : ℝ)) * (-(n : ℝ) * r₃ ^ (n - 1)) = -1 / √(1 + (n : ℝ)) := by
      have hmul : (r₃ / (n : ℝ)) * (-(n : ℝ) * r₃ ^ (n - 1)) = -(r₃ ^ (n - 1) * r₃) := by
        field_simp [hnr]
      rw [hmul, hr_succ, hrn, minWaveSpeed_def]; ring
    have hcoeff_e : minWaveSpeed n * r₃ - r₃ ^ (1 + n) = 0 := by
      rw [pow_add, pow_one, hrn]; ring
    rw [h0n, show 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) = r₃ from rfl]
    linear_combination v.1 * hcoeff_u + v.2.1 * hcoeff_r + (r₃ / (n : ℝ) * v.2.2) * hcoeff_e
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦
      -((1 + (n : ℝ)) / (n : ℝ)) * q.2.2 * chartK3AuxF n q)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (0 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (0 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (equilQ3Plus n) := by
    have hF0' : chartK3AuxF n (0, r₃, 0) = 0 := hF0
    refine ((((hasFDerivAt_coord3 (equilQ3Plus n)).const_mul
      (-((1 + (n : ℝ)) / (n : ℝ)))).mul hF_deriv)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      smul_eq_mul, zero_mul, add_zero, equilQ3Plus_def, mul_zero]
    rw [show chartK3AuxF n (0, 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))), 0) = 0 from hF0',
      zero_mul]
    ring
  refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [jacobianK3Q3Plus_def, linTripleCLM_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- Fréchet derivative of `chartK3Field n` at $P_3 = (0, 0, 0)$ for $n \ge 1$. -/
theorem hasFDerivAt_chartK3Field_equilP3 {n : ℕ} (hn : 1 ≤ n) :
    HasFDerivAt (chartK3Field n) (jacobianK3P3 n) equilP3 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  have h01n : (0 : ℝ) ^ (1 + n) = 0 := zero_pow (by omega)
  have hF0 : chartK3AuxF n equilP3 = minWaveSpeed n := by
    simp only [chartK3AuxF_def, equilP3_def, h0n, h01n]; ring
  have hF0' : chartK3AuxF n (0, 0, 0) = minWaveSpeed n := hF0
  have hF_deriv := hasFDerivAt_chartK3AuxF (n := n) equilP3
  have hM_deriv := ((hasFDerivAt_coord2_pow n equilP3).sub
    (hasFDerivAt_const (minWaveSpeed n) equilP3)).sub (hF_deriv.const_mul (1 / (n : ℝ)))
  have hM0 : equilP3.2.1 ^ n - minWaveSpeed n - (1 / (n : ℝ)) * chartK3AuxF n equilP3 =
      -√(1 + (n : ℝ)) / (n : ℝ) := by
    rw [hF0]; simp only [equilP3_def, h0n, zero_sub]
    have h1n := one_add_mul_minWaveSpeed n
    field_simp [hnr]; linarith [h1n]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦
      q.1 * (q.2.1 ^ n - minWaveSpeed n - (1 / (n : ℝ)) * chartK3AuxF n q))
      ((-√(1 + (n : ℝ)) / (n : ℝ)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (0 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (0 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      equilP3 := by
    refine ((hasFDerivAt_coord1 equilP3).mul hM_deriv).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, zero_mul,
      add_zero, Pi.sub_apply, sub_apply]
    rw [show equilP3.2.1 ^ n - minWaveSpeed n - 1 / (n : ℝ) * chartK3AuxF n equilP3 =
      -√(1 + (n : ℝ)) / (n : ℝ) from hM0]
    simp [mul_comm]
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 / (n : ℝ)) * chartK3AuxF n q)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / ((n : ℝ) * √(1 + (n : ℝ)))) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (0 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      equilP3 := by
    refine (((((hasFDerivAt_coord2 equilP3).mul_const (1 / (n : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [div_eq_mul_inv])).mul hF_deriv)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, zero_mul, zero_add, add_zero,
      equilP3_def, minWaveSpeed_def]
    rw [hF0', minWaveSpeed_def]
    field_simp [hnr, sqrt_one_add_ne_zero n]; ring
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦
      -((1 + (n : ℝ)) / (n : ℝ)) * q.2.2 * chartK3AuxF n q)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (0 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (-√(1 + (n : ℝ)) / (n : ℝ)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      equilP3 := by
    refine ((((hasFDerivAt_coord3 equilP3).const_mul
      (-((1 + (n : ℝ)) / (n : ℝ)))).mul hF_deriv)).congr_fderiv ?_
    have h1n := one_add_mul_minWaveSpeed n
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      add_apply, smul_eq_mul, zero_mul, zero_add, equilP3_def, mul_zero]
    rw [hF0']
    field_simp [hnr]; linear_combination -(v.2.2 * h1n)
  refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [jacobianK3P3_def, linTripleCLM_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- First eigenvector action at $Q_3^+$ for $n = 1$:
$D F_{K_3}(Q_3^+)(1, -1, 0) = 0 \cdot (1, -1, 0)$. -/
theorem fderiv_chartK3Field_equilQ3Plus_v1_one :
    fderiv ℝ (chartK3Field 1) (equilQ3Plus 1) (1, -1, 0) = (0 : ℝ) • (1, -1, 0) := by
  rw [(hasFDerivAt_chartK3Field_equilQ3Plus le_rfl).fderiv]; norm_num

/-- First eigenvector action at $Q_3^+$ for $n > 1$:
$D F_{K_3}(Q_3^+)(1, 0, 0) = 0 \cdot (1, 0, 0)$. -/
theorem fderiv_chartK3Field_equilQ3Plus_v1_gt_one {n : ℕ} (hn : 1 < n) :
    fderiv ℝ (chartK3Field n) (equilQ3Plus n) (1, 0, 0) = (0 : ℝ) • (1, 0, 0) := by
  rw [(hasFDerivAt_chartK3Field_equilQ3Plus (by omega)).fderiv]
  ext <;> simp [Nat.ne_of_gt hn]

/-- Second eigenvector action at $Q_3^+$ for $n \ge 1$:
$D F_{K_3}(Q_3^+)(0, 1, 0) = -\frac{1}{\sqrt{1+n}}(0, 1, 0)$. -/
theorem fderiv_chartK3Field_equilQ3Plus_v2 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK3Field n) (equilQ3Plus n) (0, 1, 0) =
      (-1 / √(1 + (n : ℝ))) • (0, 1, 0) := by
  rw [(hasFDerivAt_chartK3Field_equilQ3Plus hn).fderiv]; ext <;> simp [neg_div]

/-- Third eigenvector action at $Q_3^+$ for $n \ge 1$:
$D F_{K_3}(Q_3^+)(0, 0, 1) = 0 \cdot (0, 0, 1)$. -/
theorem fderiv_chartK3Field_equilQ3Plus_v3 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK3Field n) (equilQ3Plus n) (0, 0, 1) = (0 : ℝ) • (0, 0, 1) := by
  rw [(hasFDerivAt_chartK3Field_equilQ3Plus hn).fderiv]; ext <;> simp

/-- `Module.End.HasEigenvector` and `HasEigenvalue` decomposition of `chartK3Field n` at $Q_3^+$. -/
theorem lemma9_equilQ3Plus_spectrum {n : ℕ} (hn : 1 ≤ n) :
    let A : Module.End ℝ (ℝ × ℝ × ℝ) := (fderiv ℝ (chartK3Field n) (equilQ3Plus n)).toLinearMap
    A.HasEigenvector 0 (if n = 1 then (1, -1, 0) else (1, 0, 0)) ∧
    A.HasEigenvector (-1 / √(1 + (n : ℝ))) (0, 1, 0) ∧
    A.HasEigenvector 0 (0, 0, 1) ∧
    A.HasEigenvalue 0 ∧
    A.HasEigenvalue (-1 / √(1 + (n : ℝ))) := by
  intro A
  have hv1 : A.HasEigenvector 0 (if n = 1 then (1, -1, 0) else (1, 0, 0)) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp⟩
      simpa [A] using fderiv_chartK3Field_equilQ3Plus_v1_one
    · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp [Nat.ne_of_gt hgt]⟩
      simpa [A, Nat.ne_of_gt hgt] using fderiv_chartK3Field_equilQ3Plus_v1_gt_one hgt
  have hv2 : A.HasEigenvector (-1 / √(1 + (n : ℝ))) (0, 1, 0) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK3Field_equilQ3Plus_v2 hn), by simp⟩
  have hv3 : A.HasEigenvector 0 (0, 0, 1) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK3Field_equilQ3Plus_v3 hn), by simp⟩
  exact ⟨hv1, hv2, hv3, Module.End.HasUnifEigenvector.hasUnifEigenvalue hv1,
    Module.End.HasUnifEigenvector.hasUnifEigenvalue hv2⟩

/-- First eigenvector action at $P_3$:
$D F_{K_3}(P_3)(1, 0, 0) = -\frac{\sqrt{1+n}}{n}(1, 0, 0)$. -/
theorem fderiv_chartK3Field_equilP3_v1 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK3Field n) equilP3 (1, 0, 0) =
      (-√(1 + (n : ℝ)) / (n : ℝ)) • (1, 0, 0) := by
  rw [(hasFDerivAt_chartK3Field_equilP3 hn).fderiv]; ext <;> simp

/-- Second eigenvector action at $P_3$:
$D F_{K_3}(P_3)(0, 1, 0) = \frac{1}{n\sqrt{1+n}}(0, 1, 0)$. -/
theorem fderiv_chartK3Field_equilP3_v2 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK3Field n) equilP3 (0, 1, 0) =
      (1 / ((n : ℝ) * √(1 + (n : ℝ)))) • (0, 1, 0) := by
  rw [(hasFDerivAt_chartK3Field_equilP3 hn).fderiv]; ext <;> simp

/-- Third eigenvector action at $P_3$:
$D F_{K_3}(P_3)(0, 0, 1) = -\frac{\sqrt{1+n}}{n}(0, 0, 1)$. -/
theorem fderiv_chartK3Field_equilP3_v3 {n : ℕ} (hn : 1 ≤ n) :
    fderiv ℝ (chartK3Field n) equilP3 (0, 0, 1) =
      (-√(1 + (n : ℝ)) / (n : ℝ)) • (0, 0, 1) := by
  rw [(hasFDerivAt_chartK3Field_equilP3 hn).fderiv]; ext <;> simp

/-- `Module.End.HasEigenvector` and `HasEigenvalue` decomposition of `chartK3Field n` at $P_3$. -/
theorem lemma9_equilP3_spectrum {n : ℕ} (hn : 1 ≤ n) :
    let A : Module.End ℝ (ℝ × ℝ × ℝ) := (fderiv ℝ (chartK3Field n) equilP3).toLinearMap
    A.HasEigenvector (-√(1 + (n : ℝ)) / (n : ℝ)) (1, 0, 0) ∧
    A.HasEigenvector (1 / ((n : ℝ) * √(1 + (n : ℝ)))) (0, 1, 0) ∧
    A.HasEigenvector (-√(1 + (n : ℝ)) / (n : ℝ)) (0, 0, 1) ∧
    A.HasEigenvalue (-√(1 + (n : ℝ)) / (n : ℝ)) ∧
    A.HasEigenvalue (1 / ((n : ℝ) * √(1 + (n : ℝ)))) := by
  intro A
  have hv1 : A.HasEigenvector (-√(1 + (n : ℝ)) / (n : ℝ)) (1, 0, 0) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK3Field_equilP3_v1 hn), by simp⟩
  have hv2 : A.HasEigenvector (1 / ((n : ℝ) * √(1 + (n : ℝ)))) (0, 1, 0) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK3Field_equilP3_v2 hn), by simp⟩
  have hv3 : A.HasEigenvector (-√(1 + (n : ℝ)) / (n : ℝ)) (0, 0, 1) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (fderiv_chartK3Field_equilP3_v3 hn), by simp⟩
  exact ⟨hv1, hv2, hv3, Module.End.HasUnifEigenvector.hasUnifEigenvalue hv1,
    Module.End.HasUnifEigenvector.hasUnifEigenvalue hv2⟩


end Papers.arxiv_2608_23489
