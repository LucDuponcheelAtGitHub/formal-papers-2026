module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2608_19782.PartialFractions
public import Papers.arxiv_2608_19782.SaddlePoints

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Pole Integrals, Rational Linear Forms, and Test-Integral Asymptotics

This module evaluates the simple- and higher-pole vertical segment integrals of the centered
rational integrand $R_n(z)$, establishes the rational linear-form decomposition
$I'_n = -i I_n = a_n + b_n \arctan(1/2)$ with $a_n, b_n \in \mathbb{Q}$ and $b_n = 2 A_0(n)$, and
proves the root and logarithmic asymptotics $|I'_n|^{1/n} \to N_2$ from lines 346--383 of
Yufei Bai, *The irrationality measure of $\arctan(1/2)$ is at most $8.585166$*
(`arXiv:2608.19782v1`). The companion module `ResidueAsymptotics` establishes the Cauchy-circle
integral representation and asymptotics $|b_n|^{1/n} \to N_3$.

## Main declarations

- `Papers.arxiv_2608_19782.segmentIntegral_simple_poles`,
  `Papers.arxiv_2608_19782.mul_I_segmentIntegral_higher_poles`: exact vertical-segment evaluations
  of the simple-pole kernel $\frac{1}{17+z} + \frac{1}{17-z}$ to $2i \arctan(1/2)$ and of the
  higher-pole kernels $\frac{1}{(17+z)^{j+1}} + \frac{1}{(17-z)^{j+1}}$ ($j \ge 1$).
- `Papers.arxiv_2608_19782.realTestIntegral`, `Papers.arxiv_2608_19782.arctanCoeffB`,
  `Papers.arxiv_2608_19782.ratPartA`,
  `Papers.arxiv_2608_19782.neg_I_mul_testIntegral_eq_realTestIntegral`,
  `Papers.arxiv_2608_19782.realTestIntegral_eq_ratPartA_add_arctanCoeffB`: real-valued test
  integral
  $I'_n = -i I_n$ and explicit rational decomposition $I'_n = a_n + b_n \arctan(1/2)$ with
  $b_n = 2 A_0(n)$.
- `Papers.arxiv_2608_19782.integrandR_eq_saddleFunComplex_pow`,
  `Papers.arxiv_2608_19782.eventually_realTestIntegral_ne_zero`,
  `Papers.arxiv_2608_19782.tendsto_log_abs_realTestIntegral_div`,
  `Papers.arxiv_2608_19782.tendsto_abs_realTestIntegral_rpow`: contour deformation to $[-4i, 4i]$
  and exact asymptotic growth $|I'_n|^{1/n} \to N_2$.

## Source correspondence

- `main.tex`, lines 346--358: `mul_I_segmentIntegral_higher_poles`,
  `segmentIntegral_simple_poles`.
- `main.tex`, lines 365--367, Proposition 2 (statement, part 1): `realTestIntegral`,
  `arctanCoeffB`, `ratPartA`, `neg_I_mul_testIntegral_eq_realTestIntegral`,
  `realTestIntegral_eq_ratPartA_add_arctanCoeffB`, `eventually_realTestIntegral_ne_zero`,
  `tendsto_abs_realTestIntegral_rpow`, `tendsto_log_abs_realTestIntegral_div`.
- `main.tex`, lines 373--382, Proposition 2 (proof, part 1): `integrandR_eq_saddleFunComplex_pow`.

## Formalization Notes

None for the declarations in this module (see `ResidueAsymptotics` for the printed $N_3$
discrepancy in Proposition 2).
-/

public section

namespace Papers.arxiv_2608_19782

open Complex Filter MeasureTheory Polynomial

/-! ### Complex segment fundamental theorem of calculus and pole integrals -/

private lemma hasDerivAt_segmentParam (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * a + (s : ℂ) * b) (b - a) t := by
  have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * a) (-1 * a) t :=
    (hof.const_sub 1).mul_const a
  have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * b) (1 * b) t := hof.mul_const b
  exact (h1.add h2).congr_deriv (by ring)

private lemma segmentIntegral_eq_sub_of_hasDerivAt {f F : ℂ → ℂ} {a b : ℂ}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F (f ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ((1 - (t : ℂ)) * a + (t : ℂ) * b))
    (hf : ContinuousOn (fun t : ℝ ↦ f ((1 - (t : ℂ)) * a + (t : ℂ) * b)) (Set.Icc 0 1)) :
    segmentIntegral f a b = F b - F a := by
  rw [segmentIntegral_def]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F ((1 - (s : ℂ)) * a + (s : ℂ) * b))
        ((b - a) * f ((1 - (t : ℂ)) * a + (t : ℂ) * b)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa [Function.comp_def, smul_eq_mul] using
      (HasDerivAt.scomp t (hF t ht) (hasDerivAt_segmentParam a b t))
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (b - a) * f ((1 - (t : ℂ)) * a + (t : ℂ) * b)) volume 0 1 :=
    (hf.const_mul (b - a)).intervalIntegrable_of_Icc zero_le_one
  have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hev

private lemma integral_symm_eq_zero_of_odd {g : ℝ → ℝ} {c : ℝ}
    (hodd : ∀ t : ℝ, g (-t) = -g t) : ∫ t in (-c)..c, g t = 0 := by
  have hcomp : ∫ t in (-c)..c, g (-t) = ∫ t in (-c)..c, g t := by simp
  have hneg : ∫ t in (-c)..c, g (-t) = -(∫ t in (-c)..c, g t) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

/-- Exact evaluation of the simple-pole integral
$\int_{-1-4i}^{-1+4i} (\frac{1}{17+z} + \frac{1}{17-z})\,dz = 2i \arctan(1/2)$. -/
theorem segmentIntegral_simple_poles :
    segmentIntegral (fun z ↦ 1 / (17 + z) + 1 / (17 - z))
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      2 * Complex.I * (Real.arctan (1 / 2) : ℂ) := by
  have hvert := segmentIntegral_vertical (fun z ↦ 1 / (17 + z) + 1 / (17 - z)) (-1)
  push_cast at hvert
  rw [hvert]
  let fre : ℝ → ℝ := fun t ↦ 16 / (256 + t ^ 2) + 18 / (324 + t ^ 2)
  let fim : ℝ → ℝ := fun t ↦ t / (324 + t ^ 2) - t / (256 + t ^ 2)
  have hpt : ∀ t : ℝ,
      1 / (17 + (-1 + (t : ℂ) * I)) + 1 / (17 - (-1 + (t : ℂ) * I)) =
        (fre t : ℂ) + (fim t : ℂ) * I := by
    intro t
    have h256 : ((256 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h324 : ((324 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h16 : (16 + (t : ℂ) * I) * (16 - (t : ℂ) * I) = ((256 + t ^ 2 : ℝ) : ℂ) := by
      calc (16 + (t : ℂ) * I) * (16 - (t : ℂ) * I)
          = 256 - (t : ℂ) ^ 2 * I ^ 2 := by ring
        _ = ((256 + t ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have h18 : (18 - (t : ℂ) * I) * (18 + (t : ℂ) * I) = ((324 + t ^ 2 : ℝ) : ℂ) := by
      calc (18 - (t : ℂ) * I) * (18 + (t : ℂ) * I)
          = 324 - (t : ℂ) ^ 2 * I ^ 2 := by ring
        _ = ((324 + t ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have h16_ne : 16 + (t : ℂ) * I ≠ 0 := fun h0 ↦ h256 (by rw [← h16, h0, zero_mul])
    have h18_ne : 18 - (t : ℂ) * I ≠ 0 := fun h0 ↦ h324 (by rw [← h18, h0, zero_mul])
    have hp1 : 1 / (17 + (-1 + (t : ℂ) * I)) = (16 - (t : ℂ) * I) / ((256 + t ^ 2 : ℝ) : ℂ) := by
      rw [show 17 + (-1 + (t : ℂ) * I) = 16 + (t : ℂ) * I by ring, div_eq_div_iff h16_ne h256,
        one_mul, mul_comm, h16]
    have hp2 : 1 / (17 - (-1 + (t : ℂ) * I)) = (18 + (t : ℂ) * I) / ((324 + t ^ 2 : ℝ) : ℂ) := by
      rw [show 17 - (-1 + (t : ℂ) * I) = 18 - (t : ℂ) * I by ring, div_eq_div_iff h18_ne h324,
        one_mul, mul_comm, h18]
    rw [hp1, hp2]; dsimp [fre, fim]; push_cast; ring
  have hcre : Continuous fre := by dsimp [fre]; fun_prop (disch := intro x; positivity)
  have hcim : Continuous fim := by dsimp [fim]; fun_prop (disch := intro x; positivity)
  have hint_re : IntervalIntegrable (fun t : ℝ ↦ (fre t : ℂ)) volume (-4) 4 :=
    (Complex.continuous_ofReal.comp hcre).intervalIntegrable _ _
  have hint_im : IntervalIntegrable (fun t : ℝ ↦ (fim t : ℂ) * I) volume (-4) 4 :=
    ((Complex.continuous_ofReal.comp hcim).mul continuous_const).intervalIntegrable _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hint_re hint_im, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have him0 : ∫ t in (-4 : ℝ)..4, fim t = 0 :=
    integral_symm_eq_zero_of_odd fun t ↦ by dsimp [fim]; ring
  have hre_deriv : ∀ t ∈ Set.uIcc (-4 : ℝ) 4,
      HasDerivAt (fun s : ℝ ↦ Real.arctan (s / 16) + Real.arctan (s / 18)) (fre t) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / 16)) (16 / (256 + t ^ 2)) t := by
      refine ((Real.hasDerivAt_arctan (t / 16)).comp t
        ((hasDerivAt_id t).div_const 16)).congr_deriv ?_
      have hpos : (256 : ℝ) + t ^ 2 ≠ 0 := by positivity
      have hpos' : (1 : ℝ) + (t / 16) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / 18)) (18 / (324 + t ^ 2)) t := by
      refine ((Real.hasDerivAt_arctan (t / 18)).comp t
        ((hasDerivAt_id t).div_const 18)).congr_deriv ?_
      have hpos : (324 : ℝ) + t ^ 2 ≠ 0 := by positivity
      have hpos' : (1 : ℝ) + (t / 18) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    exact hd1.add hd2
  have hre_val : ∫ t in (-4 : ℝ)..4, fre t = 2 * Real.arctan (1 / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hre_deriv (hcre.intervalIntegrable _ _),
      show (-4 : ℝ) / 16 = -(1 / 4) by norm_num, show (-4 : ℝ) / 18 = -(2 / 9) by norm_num,
      show (4 : ℝ) / 16 = 1 / 4 by norm_num, show (4 : ℝ) / 18 = 2 / 9 by norm_num,
      Real.arctan_neg, Real.arctan_neg]
    have hadd := Real.arctan_add (x := (1 / 4 : ℝ)) (y := (2 / 9 : ℝ)) (by norm_num)
    rw [show ((1 / 4 : ℝ) + 2 / 9) / (1 - 1 / 4 * (2 / 9)) = 1 / 2 by norm_num] at hadd
    linarith
  rw [him0, hre_val]; push_cast; ring

private lemma hasDerivAt_inv_pow_add {c : ℂ} {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : c + z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -1 / ((j : ℂ) * (c + w) ^ j)) (1 / (c + z) ^ (j + 1)) z := by
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : HasDerivAt (fun w : ℂ ↦ (c + w) ^ j) ((j : ℂ) * (c + z) ^ (j - 1) * 1) z :=
    HasDerivAt.pow ((hasDerivAt_id z).const_add c) j
  have hinv : HasDerivAt (fun w : ℂ ↦ ((c + w) ^ j)⁻¹)
      (-((j : ℂ) * (c + z) ^ (j - 1) * 1) / ((c + z) ^ j) ^ 2) z :=
    hp.inv (pow_ne_zero j hz)
  refine ((hinv.const_mul (-1 / (j : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv]; ring)).congr_deriv ?_
  have hpow1 : (c + z) ^ j = (c + z) ^ (j - 1) * (c + z) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  have hne1 : (c + z) ^ (j - 1) ≠ 0 := pow_ne_zero _ hz
  have hne2 : (c + z) ^ j ≠ 0 := pow_ne_zero _ hz
  have hne3 : (c + z) ^ (j + 1) ≠ 0 := pow_ne_zero _ hz
  rw [pow_succ (c + z) j, hpow1]; field_simp

private lemma hasDerivAt_inv_pow_sub {c : ℂ} {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : c - z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ 1 / ((j : ℂ) * (c - w) ^ j)) (1 / (c - z) ^ (j + 1)) z := by
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : HasDerivAt (fun w : ℂ ↦ (c - w) ^ j) ((j : ℂ) * (c - z) ^ (j - 1) * (-1)) z :=
    HasDerivAt.pow ((hasDerivAt_id z).const_sub c) j
  have hinv : HasDerivAt (fun w : ℂ ↦ ((c - w) ^ j)⁻¹)
      (-((j : ℂ) * (c - z) ^ (j - 1) * (-1)) / ((c - z) ^ j) ^ 2) z :=
    hp.inv (pow_ne_zero j hz)
  refine ((hinv.const_mul (1 / (j : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv]; ring)).congr_deriv ?_
  have hpow1 : (c - z) ^ j = (c - z) ^ (j - 1) * (c - z) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  have hne1 : (c - z) ^ (j - 1) ≠ 0 := pow_ne_zero _ hz
  have hne2 : (c - z) ^ j ≠ 0 := pow_ne_zero _ hz
  have hne3 : (c - z) ^ (j + 1) ≠ 0 := pow_ne_zero _ hz
  rw [pow_succ (c - z) j, hpow1]; field_simp

private lemma segmentIntegral_higher_poles_eq {j : ℕ} (hj : 1 ≤ j) :
    segmentIntegral (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      1 / (j : ℂ) *
        (1 / (16 - 4 * Complex.I) ^ j - 1 / (16 + 4 * Complex.I) ^ j -
          1 / (18 + 4 * Complex.I) ^ j + 1 / (18 - 4 * Complex.I) ^ j) := by
  let a : ℂ := -1 - 4 * I
  let b : ℂ := -1 + 4 * I
  let F : ℂ → ℂ := fun w ↦ -1 / ((j : ℂ) * (17 + w) ^ j) + 1 / ((j : ℂ) * (17 - w) ^ j)
  have h17p : ∀ t : ℝ, 17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b) ≠ 0 := by
    intro t h0
    have hre := congrArg Complex.re h0
    simp [a, b] at hre; linarith
  have h17m : ∀ t : ℝ, 17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b) ≠ 0 := by
    intro t h0
    have hre := congrArg Complex.re h0
    simp [a, b] at hre; linarith
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F
        ((fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
          ((1 - (t : ℂ)) * a + (t : ℂ) * b))
        ((1 - (t : ℂ)) * a + (t : ℂ) * b) := fun t _ ↦
    (hasDerivAt_inv_pow_add hj (h17p t)).add (hasDerivAt_inv_pow_sub hj (h17m t))
  have hf : ContinuousOn
      (fun t : ℝ ↦ 1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1) +
        1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1)) (Set.Icc 0 1) := by
    refine ContinuousOn.add (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
      (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
    · intro t _; exact pow_ne_zero _ (h17p t)
    · intro t _; exact pow_ne_zero _ (h17m t)
  rw [segmentIntegral_eq_sub_of_hasDerivAt hF hf]
  dsimp [F, a, b]
  rw [show (17 : ℂ) + (-1 + 4 * I) = 16 + 4 * I by ring,
    show (17 : ℂ) - (-1 + 4 * I) = 18 - 4 * I by ring,
    show (17 : ℂ) + (-1 - 4 * I) = 16 - 4 * I by ring,
    show (17 : ℂ) - (-1 - 4 * I) = 18 + 4 * I by ring]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Closed-form antiderivative evaluation for the higher-pole vertical segment integrals
($j \ge 1$): $i \int_{-1-4i}^{-1+4i} (\frac{1}{(17+z)^{j+1}} + \frac{1}{(17-z)^{j+1}})\,dz =
\frac{i}{j} (\frac{1}{(16-4i)^j} - \frac{1}{(16+4i)^j} - \frac{1}{(18+4i)^j} +
\frac{1}{(18-4i)^j})$. -/
theorem mul_I_segmentIntegral_higher_poles {j : ℕ} (hj : 1 ≤ j) :
    Complex.I * segmentIntegral
      (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      Complex.I / (j : ℂ) *
        (1 / (16 - 4 * Complex.I) ^ j - 1 / (16 + 4 * Complex.I) ^ j -
          1 / (18 + 4 * Complex.I) ^ j + 1 / (18 - 4 * Complex.I) ^ j) := by
  rw [segmentIntegral_higher_poles_eq hj]; ring

/-! ### Rational linear-form decomposition $I'_n = a_n + b_n \arctan(1/2)$ -/

/-- The real-valued test integral $I'_n = \mathrm{Re}(-i I_n)$ (shown equal to $-i I_n$). -/
@[expose]
noncomputable def realTestIntegral (n : ℕ) : ℝ := (-Complex.I * testIntegral n).re

/-- Explicit formula for `realTestIntegral`. -/
theorem realTestIntegral_def (n : ℕ) :
    realTestIntegral n = (-Complex.I * testIntegral n).re := rfl

/-- The rational coefficient $b_n = 2 A_0(n)$ multiplying $\arctan(1/2)$ in $I'_n$. -/
@[expose]
noncomputable def arctanCoeffB (n : ℕ) : ℚ := 2 * coeffA n 0

/-- Explicit formula for `arctanCoeffB`. -/
theorem arctanCoeffB_def (n : ℕ) : arctanCoeffB n = 2 * coeffA n 0 := rfl

@[simp, grind =]
theorem arctanCoeffB_zero : arctanCoeffB 0 = 1 / 17 := by
  rw [arctanCoeffB_def, coeffA_zero_zero]; norm_num

/-- The rational constant term $a_n \in \mathbb{Q}$ in the linear form
$I'_n = a_n + b_n \arctan(1/2)$, obtained from $-i$ times the polynomial and higher-pole integrals.
-/
@[expose]
noncomputable def ratPartA (n : ℕ) : ℚ :=
  (∑ m ∈ Finset.range ((quotPoly n).natDegree + 1),
    ((quotPoly n).coeff m : ℚ) / (m + 1 : ℚ) *
      ∑ k ∈ Finset.range (m + 2),
        if k % 2 = 1 then
          2 * (-1 : ℚ) ^ (k / 2) * ((m + 1).choose k : ℚ) * (-1 : ℚ) ^ (m + 1 - k) * 4 ^ k
        else 0) +
  ∑ j ∈ Finset.Icc 1 (3 * n),
    coeffA n (j : ℤ) / (j : ℚ) *
      ((∑ k ∈ Finset.range (j + 1),
          if k % 2 = 1 then
            2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 4 ^ (j - k)
          else 0) / 68 ^ j +
        (∑ k ∈ Finset.range (j + 1),
          if k % 2 = 1 then
            2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 9 ^ (j - k) * 2 ^ k
          else 0) / 170 ^ j)

/-- Explicit formula for `ratPartA`. -/
theorem ratPartA_def (n : ℕ) :
    ratPartA n =
      (∑ m ∈ Finset.range ((quotPoly n).natDegree + 1),
        ((quotPoly n).coeff m : ℚ) / (m + 1 : ℚ) *
          ∑ k ∈ Finset.range (m + 2),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * ((m + 1).choose k : ℚ) * (-1 : ℚ) ^ (m + 1 - k) * 4 ^ k
            else 0) +
      ∑ j ∈ Finset.Icc 1 (3 * n),
        coeffA n (j : ℤ) / (j : ℚ) *
          ((∑ k ∈ Finset.range (j + 1),
              if k % 2 = 1 then
                2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 4 ^ (j - k)
              else 0) / 68 ^ j +
            (∑ k ∈ Finset.range (j + 1),
              if k % 2 = 1 then
                2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 9 ^ (j - k) * 2 ^ k
              else 0) / 170 ^ j) := rfl

@[simp, grind =]
theorem ratPartA_zero : ratPartA 0 = 0 := by
  rw [ratPartA_def, quotPoly_zero]; simp

private lemma neg_I_mul_conj_pow_sub (a b : ℚ) (m : ℕ) :
    -Complex.I * (((a : ℂ) + (b : ℂ) * Complex.I) ^ m -
      ((a : ℂ) - (b : ℂ) * Complex.I) ^ m) =
      ((∑ k ∈ Finset.range (m + 1),
        if k % 2 = 1 then
          2 * (-1 : ℚ) ^ (k / 2) * (m.choose k : ℚ) * a ^ (m - k) * b ^ k
        else 0 : ℚ) : ℂ) := by
  rw [show (a : ℂ) + (b : ℂ) * I = (b : ℂ) * I + (a : ℂ) by ring,
    show (a : ℂ) - (b : ℂ) * I = (-(b : ℂ) * I) + (a : ℂ) by ring,
    add_pow, add_pow, ← Finset.sum_sub_distrib, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · have hev : (-(b : ℂ) * I) ^ (2 * l) = ((b : ℂ) * I) ^ (2 * l) := by
      rw [pow_mul, pow_mul, show (-(b : ℂ) * I) ^ 2 = ((b : ℂ) * I) ^ 2 by ring]
    rw [hev]; simp
  · have hmod : (2 * l + 1) % 2 = 1 := by omega
    have hdiv : (2 * l + 1) / 2 = l := by omega
    have hIl : I ^ (2 * l + 1) = (-1 : ℂ) ^ l * I := by
      rw [pow_add, pow_mul, Complex.I_sq, pow_one]
    have hp1 : ((b : ℂ) * I) ^ (2 * l + 1) = (b : ℂ) ^ (2 * l + 1) * (-1 : ℂ) ^ l * I := by
      rw [mul_pow, hIl]; ring
    have hp2 : (-(b : ℂ) * I) ^ (2 * l + 1) = -((b : ℂ) ^ (2 * l + 1) * (-1 : ℂ) ^ l * I) := by
      rw [show -(b : ℂ) * I = (-1 : ℂ) * ((b : ℂ) * I) by ring, mul_pow,
        show (-1 : ℂ) ^ (2 * l + 1) = -1 by rw [pow_add, pow_mul]; norm_num, hp1]; ring
    rw [ite_eq_left_iff.mpr (fun hne ↦ (hne hmod).elim), hdiv, hp1, hp2]
    push_cast
    calc
      -I * (((b : ℂ) ^ (2 * l + 1) * (-1) ^ l * I) * (a : ℂ) ^ (m - (2 * l + 1)) *
          ((m.choose (2 * l + 1) : ℕ) : ℂ) -
        (-((b : ℂ) ^ (2 * l + 1) * (-1) ^ l * I)) * (a : ℂ) ^ (m - (2 * l + 1)) *
          ((m.choose (2 * l + 1) : ℕ) : ℂ))
          = -2 * I ^ 2 * (-1 : ℂ) ^ l * ((m.choose (2 * l + 1) : ℕ) : ℂ) *
              (a : ℂ) ^ (m - (2 * l + 1)) * (b : ℂ) ^ (2 * l + 1) := by ring
      _ = 2 * (-1 : ℂ) ^ l * ((m.choose (2 * l + 1) : ℕ) : ℂ) *
            (a : ℂ) ^ (m - (2 * l + 1)) * (b : ℂ) ^ (2 * l + 1) := by rw [Complex.I_sq]; ring

private lemma segmentIntegral_pow_eq (m : ℕ) (a b : ℂ) :
    segmentIntegral (fun z ↦ z ^ m) a b = (b ^ (m + 1) - a ^ (m + 1)) / (m + 1 : ℂ) := by
  have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun w : ℂ ↦ w ^ (m + 1) / (m + 1 : ℂ))
        (((1 - (t : ℂ)) * a + (t : ℂ) * b) ^ m) ((1 - (t : ℂ)) * a + (t : ℂ) * b) := by
    intro t _
    refine ((hasDerivAt_pow (m + 1) _).div_const (m + 1 : ℂ)).congr_deriv ?_
    push_cast; field_simp
  have hcont : ContinuousOn (fun t : ℝ ↦ ((1 - (t : ℂ)) * a + (t : ℂ) * b) ^ m) (Set.Icc 0 1) := by
    fun_prop
  have hsub := segmentIntegral_eq_sub_of_hasDerivAt hF hcont
  exact hsub.trans (sub_div _ _ _).symm

private lemma neg_I_mul_segmentIntegral_quotPoly (n : ℕ) :
    -Complex.I * segmentIntegral
      (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n))
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      ((∑ m ∈ Finset.range ((quotPoly n).natDegree + 1),
        ((quotPoly n).coeff m : ℚ) / (m + 1 : ℚ) *
          ∑ k ∈ Finset.range (m + 2),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * ((m + 1).choose k : ℚ) * (-1 : ℚ) ^ (m + 1 - k) * 4 ^ k
            else 0 : ℚ) : ℂ) := by
  have heval : ∀ z : ℂ, Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n) =
      ∑ m ∈ Finset.range ((quotPoly n).natDegree + 1),
        ((quotPoly n).coeff m : ℂ) * z ^ m := fun z ↦ by
    rw [Polynomial.eval₂_eq_sum_range]; rfl
  simp_rw [heval]
  rw [segmentIntegral_finset_sum _ _
      (fun m _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _),
    Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [segmentIntegral_const_mul, segmentIntegral_pow_eq]
  have hconj := neg_I_mul_conj_pow_sub (-1) 4 (m + 1)
  push_cast at hconj
  rw [show -I * (((quotPoly n).coeff m : ℂ) *
        (((-1 + 4 * I) ^ (m + 1) - (-1 - 4 * I) ^ (m + 1)) / ((m : ℂ) + 1))) =
      ((quotPoly n).coeff m : ℂ) / ((m : ℂ) + 1) *
        (-I * ((-1 + 4 * I) ^ (m + 1) - (-1 - 4 * I) ^ (m + 1))) by ring,
    hconj]

private lemma neg_I_mul_segmentIntegral_higher_poles_rat {j : ℕ} (hj : 1 ≤ j) :
    -Complex.I * segmentIntegral
      (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      ((1 / (j : ℚ) *
        ((∑ k ∈ Finset.range (j + 1),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 4 ^ (j - k)
            else 0) / 68 ^ j +
          (∑ k ∈ Finset.range (j + 1),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 9 ^ (j - k) * 2 ^ k
            else 0) / 170 ^ j) : ℚ) : ℂ) := by
  rw [segmentIntegral_higher_poles_eq hj]
  have h16m : (1 : ℂ) / (16 - 4 * I) ^ j = (4 + I) ^ j / (68 : ℂ) ^ j := by
    rw [one_div, ← inv_pow, ← div_pow]; congr 1
    have hne : (16 : ℂ) - 4 * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; norm_num at this
    rw [eq_div_iff (by norm_num : (68 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
    calc (68 : ℂ) = 64 - 4 * (-1) := by norm_num
      _ = 64 - 4 * I ^ 2 := by rw [Complex.I_sq]
      _ = (4 + I) * (16 - 4 * I) := by ring
  have h16p : (1 : ℂ) / (16 + 4 * I) ^ j = (4 - I) ^ j / (68 : ℂ) ^ j := by
    rw [one_div, ← inv_pow, ← div_pow]; congr 1
    have hne : (16 : ℂ) + 4 * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; norm_num at this
    rw [eq_div_iff (by norm_num : (68 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
    calc (68 : ℂ) = 64 - 4 * (-1) := by norm_num
      _ = 64 - 4 * I ^ 2 := by rw [Complex.I_sq]
      _ = (4 - I) * (16 + 4 * I) := by ring
  have h18p : (1 : ℂ) / (18 + 4 * I) ^ j = (9 - 2 * I) ^ j / (170 : ℂ) ^ j := by
    rw [one_div, ← inv_pow, ← div_pow]; congr 1
    have hne : (18 : ℂ) + 4 * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; norm_num at this
    rw [eq_div_iff (by norm_num : (170 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
    calc (170 : ℂ) = 162 - 8 * (-1) := by norm_num
      _ = 162 - 8 * I ^ 2 := by rw [Complex.I_sq]
      _ = (9 - 2 * I) * (18 + 4 * I) := by ring
  have h18m : (1 : ℂ) / (18 - 4 * I) ^ j = (9 + 2 * I) ^ j / (170 : ℂ) ^ j := by
    rw [one_div, ← inv_pow, ← div_pow]; congr 1
    have hne : (18 : ℂ) - 4 * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; norm_num at this
    rw [eq_div_iff (by norm_num : (170 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
    calc (170 : ℂ) = 162 - 8 * (-1) := by norm_num
      _ = 162 - 8 * I ^ 2 := by rw [Complex.I_sq]
      _ = (9 + 2 * I) * (18 - 4 * I) := by ring
  rw [h16m, h16p, h18p, h18m]
  have hc4 := neg_I_mul_conj_pow_sub 4 1 j
  have hc9 := neg_I_mul_conj_pow_sub 9 2 j
  push_cast at hc4 hc9
  rw [show -I * (1 / (j : ℂ) * ((4 + I) ^ j / 68 ^ j - (4 - I) ^ j / 68 ^ j -
        (9 - 2 * I) ^ j / 170 ^ j + (9 + 2 * I) ^ j / 170 ^ j)) =
      1 / (j : ℂ) * ((-I * ((4 + 1 * I) ^ j - (4 - 1 * I) ^ j)) / 68 ^ j +
        (-I * ((9 + 2 * I) ^ j - (9 - 2 * I) ^ j)) / 170 ^ j) by ring,
    hc4, hc9]
  push_cast; simp only [one_pow, mul_one]

private lemma neg_I_mul_testIntegral_eq_rat_linear_form (n : ℕ) :
    -Complex.I * testIntegral n =
      ((ratPartA n : ℝ) + (arctanCoeffB n : ℝ) * Real.arctan (1 / 2) : ℂ) := by
  let a : ℂ := -1 - 4 * I
  let b : ℂ := -1 + 4 * I
  have h17p : ∀ t : ℝ, 17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp [a, b] at hre; linarith
  have h17m : ∀ t : ℝ, 17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp [a, b] at hre; linarith
  have hcongr : segmentIntegral (integrandR n) a b =
      segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n) +
        ∑ j ∈ Finset.range (3 * n + 1),
          (coeffA n (j : ℤ) : ℂ) * (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b := by
    rw [segmentIntegral_def, segmentIntegral_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [integrandR_eq_partial_fractions n (h17p t) (h17m t)]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm_int : ∀ j : ℕ, IntervalIntegrable
      (fun t : ℝ ↦ (coeffA n (j : ℤ) : ℂ) *
        (1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1) +
          1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1))) volume 0 1 := by
    intro j
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one <|
      continuousOn_const.mul (ContinuousOn.add
        (ContinuousOn.div continuousOn_const (by fun_prop) fun t _ ↦ pow_ne_zero _ (h17p t))
        (ContinuousOn.div continuousOn_const (by fun_prop) fun t _ ↦ pow_ne_zero _ (h17m t)))
  have hpoly_int : IntervalIntegrable
      (fun t : ℝ ↦ Polynomial.eval₂ (Int.castRingHom ℂ)
        ((1 - (t : ℂ)) * a + (t : ℂ) * b) (quotPoly n)) volume 0 1 := by
    have hcont : Continuous (fun t : ℝ ↦ Polynomial.eval
        ((1 - (t : ℂ)) * a + (t : ℂ) * b) ((quotPoly n).map (Int.castRingHom ℂ))) :=
      ((quotPoly n).map (Int.castRingHom ℂ)).continuous.comp (by fun_prop)
    simpa [Polynomial.eval_map] using hcont.intervalIntegrable 0 1
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (3 * n + 1), (coeffA n (j : ℤ) : ℂ) *
        (1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1) +
          1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1))) volume 0 1 := by
    have hfn : (fun t : ℝ ↦ ∑ j ∈ Finset.range (3 * n + 1), (coeffA n (j : ℤ) : ℂ) *
        (1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1) +
          1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1))) =
        ∑ j ∈ Finset.range (3 * n + 1), fun t : ℝ ↦ (coeffA n (j : ℤ) : ℂ) *
          (1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1) +
            1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1)) := by ext t; simp
    exact hfn ▸ IntervalIntegrable.sum _ fun j _ ↦ hterm_int j
  rw [testIntegral_def, show (-1 - 4 * I : ℂ) = a from rfl, show (-1 + 4 * I : ℂ) = b from rfl,
    hcongr, segmentIntegral_add hpoly_int hsum_int,
    segmentIntegral_finset_sum _ _ (fun j _ ↦ hterm_int j), mul_add,
    neg_I_mul_segmentIntegral_quotPoly n]
  have hrange : Finset.range (3 * n + 1) = insert 0 (Finset.Icc 1 (3 * n)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
  have hj0 : -I * segmentIntegral
      (fun z ↦ (coeffA n ((0 : ℕ) : ℤ) : ℂ) * (1 / (17 + z) ^ (0 + 1) + 1 / (17 - z) ^ (0 + 1)))
      a b = ((arctanCoeffB n : ℝ) * Real.arctan (1 / 2) : ℂ) := by
    simp only [Nat.cast_zero, zero_add, pow_one]
    rw [segmentIntegral_const_mul, segmentIntegral_simple_poles, arctanCoeffB_def]
    push_cast
    calc -I * ((coeffA n 0 : ℂ) * (2 * I * (Real.arctan (1 / 2) : ℂ)))
        = -2 * I ^ 2 * (coeffA n 0 : ℂ) * (Real.arctan (1 / 2) : ℂ) := by ring
      _ = 2 * (coeffA n 0 : ℂ) * (Real.arctan (1 / 2) : ℂ) := by rw [Complex.I_sq]; ring
  have hhi : (∑ j ∈ Finset.Icc 1 (3 * n), -I * segmentIntegral
      (fun z ↦ (coeffA n (j : ℤ) : ℂ) *
        (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b) =
      ((∑ j ∈ Finset.Icc 1 (3 * n), coeffA n (j : ℤ) / (j : ℚ) *
        ((∑ k ∈ Finset.range (j + 1),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 4 ^ (j - k)
            else 0) / 68 ^ j +
          (∑ k ∈ Finset.range (j + 1),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 9 ^ (j - k) * 2 ^ k
            else 0) / 170 ^ j) : ℚ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [segmentIntegral_const_mul, show -I * ((coeffA n (j : ℤ) : ℂ) *
        segmentIntegral (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1)) a b) =
      (coeffA n (j : ℤ) : ℂ) * (-I * segmentIntegral
        (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1)) a b) by ring,
      neg_I_mul_segmentIntegral_higher_poles_rat hj.1]
    push_cast; ring
  rw [hj0, hhi, ratPartA_def]
  push_cast; ring

/-- Rational linear-form decomposition $I'_n = a_n + b_n \arctan(1/2)$ with
$a_n, b_n \in \mathbb{Q}$ and $b_n = 2 A_0(n)$. -/
theorem realTestIntegral_eq_ratPartA_add_arctanCoeffB (n : ℕ) :
    realTestIntegral n = (ratPartA n : ℝ) + (arctanCoeffB n : ℝ) * Real.arctan (1 / 2) := by
  rw [realTestIntegral_def, neg_I_mul_testIntegral_eq_rat_linear_form n]
  simp

/-- Reality of $-i I_n$: the rotated test integral $-i I_n$ lies in $\mathbb{R}$ and equals
`realTestIntegral n`. -/
theorem neg_I_mul_testIntegral_eq_realTestIntegral (n : ℕ) :
    -Complex.I * testIntegral n = (realTestIntegral n : ℂ) := by
  rw [neg_I_mul_testIntegral_eq_rat_linear_form n, realTestIntegral_eq_ratPartA_add_arctanCoeffB]
  push_cast; rfl

@[simp, grind =]
theorem realTestIntegral_zero : realTestIntegral 0 = 1 / 17 * Real.arctan (1 / 2) := by
  rw [realTestIntegral_eq_ratPartA_add_arctanCoeffB, ratPartA_zero, arctanCoeffB_zero]
  push_cast; ring

/-! ### Saddle-point kernel identity and contour deformation for $I'_n$ -/

/-- Exact representation of the centered integrand $R_n(z)$ in terms of `saddleFunComplex (z ^ 2)`:
$R_n(z) = \frac{1}{289 - z^2} (-g(z^2))^n$. -/
theorem integrandR_eq_saddleFunComplex_pow (n : ℕ) (z : ℂ) :
    integrandR n z = (1 / (289 - z ^ 2)) * (-saddleFunComplex (z ^ 2)) ^ n := by
  rw [integrandR_def, neg_saddleFunComplex_sq]
  have hnum : z ^ (2 * n) * (z + 1 + 4 * I) ^ (2 * n) * (z + 1 - 4 * I) ^ (2 * n) *
      (z - 1 + 4 * I) ^ (2 * n) * (z - 1 - 4 * I) ^ (2 * n) =
      (z ^ 2 * ((z + 1 + 4 * I) * (z + 1 - 4 * I) *
        (z - 1 + 4 * I) * (z - 1 - 4 * I)) ^ 2) ^ n := by
    simp only [mul_pow, ← pow_mul]
    rw [show 2 * n = n * 2 by omega]
    ring
  have hden : (17 + z) ^ (3 * n + 1) * (17 - z) ^ (3 * n + 1) =
      (289 - z ^ 2) * ((17 + z) ^ 3 * (17 - z) ^ 3) ^ n := by
    have hpow : ((17 + z) * (17 - z)) ^ (3 * n) = ((17 + z) ^ 3 * (17 - z) ^ 3) ^ n := by
      simp only [mul_pow, ← pow_mul]
    rw [← mul_pow, pow_succ', ← hpow, show (17 + z) * (17 - z) = 289 - z ^ 2 by ring]
  rw [hnum, hden, div_pow, one_div, inv_mul_eq_div, div_div, mul_comm (289 - z ^ 2)]

private lemma rect_segmentIntegral_eq_sum {f F : ℂ → ℂ} {a b c d : ℂ}
    (hF : ∀ z, (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * a + (t : ℂ) * d) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * d + (t : ℂ) * c) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * c + (t : ℂ) * b) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * b + (t : ℂ) * a) → HasDerivAt F (f z) z)
    (hf1 : ContinuousOn (fun t : ℝ ↦ f ((1 - (t : ℂ)) * a + (t : ℂ) * d)) (Set.Icc 0 1))
    (hf2 : ContinuousOn (fun t : ℝ ↦ f ((1 - (t : ℂ)) * d + (t : ℂ) * c)) (Set.Icc 0 1))
    (hf3 : ContinuousOn (fun t : ℝ ↦ f ((1 - (t : ℂ)) * c + (t : ℂ) * b)) (Set.Icc 0 1))
    (hf4 : ContinuousOn (fun t : ℝ ↦ f ((1 - (t : ℂ)) * b + (t : ℂ) * a)) (Set.Icc 0 1)) :
    segmentIntegral f a b =
      segmentIntegral f a d + segmentIntegral f d c + segmentIntegral f c b := by
  have h1 := segmentIntegral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF _ (Or.inl ⟨t, ht, rfl⟩)) hf1
  have h2 := segmentIntegral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF _ (Or.inr (Or.inl ⟨t, ht, rfl⟩))) hf2
  have h3 := segmentIntegral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF _ (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))) hf3
  have h4 := segmentIntegral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF _ (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))) hf4
  have hba : segmentIntegral f b a = -segmentIntegral f a b := by
    rw [segmentIntegral_def, segmentIntegral_def]
    have hcomp : ∫ t in (0 : ℝ)..1, (a - b) * f ((1 - (t : ℂ)) * b + (t : ℂ) * a) =
        ∫ t in (0 : ℝ)..1,
          -((b - a) * f ((1 - ((1 - t : ℝ) : ℂ)) * a + ((1 - t : ℝ) : ℂ) * b)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      push_cast; ring_nf
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ (b - a) * f ((1 - (s : ℂ)) * a + (s : ℂ) * b)) 1 (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    rw [hcomp, intervalIntegral.integral_neg, hsub]
  have hsum : segmentIntegral f a d + segmentIntegral f d c + segmentIntegral f c b +
      segmentIntegral f b a = 0 := by
    rw [h1, h2, h3, h4]; ring
  rw [hba] at hsum
  calc segmentIntegral f a b
      = (segmentIntegral f a d + segmentIntegral f d c + segmentIntegral f c b +
          -segmentIntegral f a b) + segmentIntegral f a b := by rw [hsum, zero_add]
    _ = segmentIntegral f a d + segmentIntegral f d c + segmentIntegral f c b := by ring

private lemma mem_rect_re_bounds {z : ℂ} (hz :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * (-1 - 4 * I) + (t : ℂ) * (-4 * I)) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * (-4 * I) + (t : ℂ) * (4 * I)) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * (4 * I) + (t : ℂ) * (-1 + 4 * I)) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * (-1 + 4 * I) + (t : ℂ) * (-1 - 4 * I))) :
    -1 ≤ z.re ∧ z.re ≤ 0 := by
  rcases hz with ⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩
  · simp; constructor <;> linarith [ht.1, ht.2]
  · simp
  · simp; constructor <;> linarith [ht.1, ht.2]
  · simp

private lemma integrandR_rect_deform (n : ℕ) :
    testIntegral n =
      segmentIntegral (integrandR n) (-1 - 4 * Complex.I) (-4 * Complex.I) +
        segmentIntegral (integrandR n) (-4 * Complex.I) (4 * Complex.I) +
        segmentIntegral (integrandR n) (4 * Complex.I) (-1 + 4 * Complex.I) := by
  let p₁ : ℂ := -1 - 4 * I
  let p₂ : ℂ := -4 * I
  let p₃ : ℂ := 4 * I
  let p₄ : ℂ := -1 + 4 * I
  let polyPrim : ℂ → ℂ := fun z ↦
    ∑ m ∈ Finset.range ((quotPoly n).natDegree + 1),
      ((quotPoly n).coeff m : ℂ) * z ^ (m + 1) / (m + 1 : ℂ)
  let P : ℂ → ℂ := fun z ↦
    polyPrim z +
      (coeffA n 0 : ℂ) * (Complex.log (17 + z) - Complex.log (17 - z)) +
      ∑ j ∈ Finset.Icc 1 (3 * n), (coeffA n (j : ℤ) : ℂ) *
        (-1 / ((j : ℂ) * (17 + z) ^ j) + 1 / ((j : ℂ) * (17 - z) ^ j))
  let Rpf : ℂ → ℂ := fun z ↦
    Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n) +
      ∑ j ∈ Finset.range (3 * n + 1),
        ((coeffA n (j : ℤ) : ℂ) / (17 + z) ^ (j + 1) +
          (coeffA n (j : ℤ) : ℂ) / (17 - z) ^ (j + 1))
  have h17p : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 0 → 17 + z ∈ slitPlane := by
    intro z hz1 _
    rw [Complex.mem_slitPlane_iff]
    left; simp; linarith
  have h17m : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 0 → 17 - z ∈ slitPlane := by
    intro z _ hz2
    rw [Complex.mem_slitPlane_iff]
    left; simp; linarith
  have hP_deriv : ∀ z : ℂ,
      ((∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * p₁ + (t : ℂ) * p₂) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * p₂ + (t : ℂ) * p₃) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * p₃ + (t : ℂ) * p₄) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * p₄ + (t : ℂ) * p₁)) →
      HasDerivAt P (Rpf z) z := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_rect_re_bounds hz
    have hp1 : 17 + z ∈ slitPlane := h17p z hz1 hz2
    have hm1 : 17 - z ∈ slitPlane := h17m z hz1 hz2
    have hp_ne : 17 + z ≠ 0 := Complex.slitPlane_ne_zero hp1
    have hm_ne : 17 - z ≠ 0 := Complex.slitPlane_ne_zero hm1
    have hpoly : HasDerivAt polyPrim
        (Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n)) z := by
      have hsum : HasDerivAt polyPrim
          (∑ m ∈ Finset.range ((quotPoly n).natDegree + 1),
            ((quotPoly n).coeff m : ℂ) * z ^ m) z := by
        refine HasDerivAt.fun_sum fun m _ ↦ ?_
        have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        refine (((hasDerivAt_pow (m + 1) z).const_mul ((quotPoly n).coeff m : ℂ)).div_const
          (m + 1 : ℂ)).congr_deriv ?_
        push_cast; field_simp
      refine hsum.congr_deriv ?_
      rw [Polynomial.eval₂_eq_sum_range]; rfl
    have hlog1 : HasDerivAt (fun w : ℂ ↦ Complex.log (17 + w)) (1 / (17 + z)) z := by
      refine ((Complex.hasDerivAt_log hp1).comp z
        ((hasDerivAt_id z).const_add 17)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun w : ℂ ↦ Complex.log (17 - w)) (-1 / (17 - z)) z := by
      refine ((Complex.hasDerivAt_log hm1).comp z
        ((hasDerivAt_id z).const_sub 17)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hj0 : HasDerivAt
        (fun w : ℂ ↦ (coeffA n 0 : ℂ) * (Complex.log (17 + w) - Complex.log (17 - w)))
        ((coeffA n 0 : ℂ) / (17 + z) + (coeffA n 0 : ℂ) / (17 - z)) z := by
      refine ((hlog1.sub hlog2).const_mul (coeffA n 0 : ℂ)).congr_deriv ?_
      ring
    have hhi : HasDerivAt
        (fun w : ℂ ↦ ∑ j ∈ Finset.Icc 1 (3 * n), (coeffA n (j : ℤ) : ℂ) *
          (-1 / ((j : ℂ) * (17 + w) ^ j) + 1 / ((j : ℂ) * (17 - w) ^ j)))
        (∑ j ∈ Finset.Icc 1 (3 * n), ((coeffA n (j : ℤ) : ℂ) / (17 + z) ^ (j + 1) +
          (coeffA n (j : ℤ) : ℂ) / (17 - z) ^ (j + 1))) z := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      refine (((hasDerivAt_inv_pow_add hj.1 hp_ne).add
        (hasDerivAt_inv_pow_sub hj.1 hm_ne)).const_mul (coeffA n (j : ℤ) : ℂ)).congr_deriv ?_
      ring
    refine ((hpoly.add hj0).add hhi).congr_deriv ?_
    dsimp [Rpf]
    have hrange : Finset.range (3 * n + 1) = insert 0 (Finset.Icc 1 (3 * n)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, zero_add, pow_one]; ring
  have hcont_seg : ∀ a b : ℂ, -1 ≤ a.re → a.re ≤ 0 → -1 ≤ b.re → b.re ≤ 0 →
      ContinuousOn (fun t : ℝ ↦ Rpf ((1 - (t : ℂ)) * a + (t : ℂ) * b)) (Set.Icc 0 1) := by
    intro a b ha1 ha2 hb1 hb2
    have hre_bnd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        -1 ≤ ((1 - (t : ℂ)) * a + (t : ℂ) * b).re ∧
          ((1 - (t : ℂ)) * a + (t : ℂ) * b).re ≤ 0 := by
      intro t ht
      have hre_eq : ((1 - (t : ℂ)) * a + (t : ℂ) * b).re = (1 - t) * a.re + t * b.re := by
        simp [Complex.add_re, Complex.mul_re, Complex.sub_re]
      rw [hre_eq]
      constructor <;> nlinarith [ht.1, ht.2, ha1, ha2, hb1, hb2]
    have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, 17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b) ≠ 0 := by
      intro t ht h0
      have hre := congrArg Complex.re h0
      rw [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
      linarith [(hre_bnd t ht).1]
    have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, 17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b) ≠ 0 := by
      intro t ht h0
      have hre := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.re_ofNat, Complex.zero_re] at hre
      linarith [(hre_bnd t ht).2]
    have hpoly : Continuous (fun t : ℝ ↦ Polynomial.eval
        ((1 - (t : ℂ)) * a + (t : ℂ) * b) ((quotPoly n).map (Int.castRingHom ℂ))) :=
      ((quotPoly n).map (Int.castRingHom ℂ)).continuous.comp (by fun_prop)
    refine ContinuousOn.add (by simpa [Polynomial.eval_map] using hpoly.continuousOn) ?_
    refine continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ pow_ne_zero _ (hp t ht))
      (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ pow_ne_zero _ (hm t ht))
  have hrect := rect_segmentIntegral_eq_sum (f := Rpf) (F := P) (a := p₁) (b := p₄) (c := p₃)
    (d := p₂) hP_deriv
    (hcont_seg p₁ p₂ (by simp [p₁]) (by simp [p₁]) (by simp [p₂]) (by simp [p₂]))
    (hcont_seg p₂ p₃ (by simp [p₂]) (by simp [p₂]) (by simp [p₃]) (by simp [p₃]))
    (hcont_seg p₃ p₄ (by simp [p₃]) (by simp [p₃]) (by simp [p₄]) (by simp [p₄]))
    (hcont_seg p₄ p₁ (by simp [p₄]) (by simp [p₄]) (by simp [p₁]) (by simp [p₁]))
  have hcongr_seg : ∀ a b : ℂ, -1 ≤ a.re → a.re ≤ 0 → -1 ≤ b.re → b.re ≤ 0 →
      segmentIntegral (integrandR n) a b = segmentIntegral Rpf a b := by
    intro a b ha1 ha2 hb1 hb2
    rw [segmentIntegral_def, segmentIntegral_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hzre : -1 ≤ ((1 - (t : ℂ)) * a + (t : ℂ) * b).re ∧
        ((1 - (t : ℂ)) * a + (t : ℂ) * b).re ≤ 0 := by
      have hre_eq : ((1 - (t : ℂ)) * a + (t : ℂ) * b).re = (1 - t) * a.re + t * b.re := by
        simp [Complex.add_re, Complex.mul_re, Complex.sub_re]
      rw [hre_eq]
      constructor <;> nlinarith [ht.1, ht.2, ha1, ha2, hb1, hb2]
    rw [integrandR_eq_partial_fractions n
      (Complex.slitPlane_ne_zero (h17p _ hzre.1 hzre.2))
      (Complex.slitPlane_ne_zero (h17m _ hzre.1 hzre.2))]
  rw [testIntegral_def,
    show (-1 - 4 * I : ℂ) = p₁ from rfl, show (-1 + 4 * I : ℂ) = p₄ from rfl,
    show (-4 * I : ℂ) = p₂ from rfl, show (4 * I : ℂ) = p₃ from rfl,
    hcongr_seg p₁ p₄ (by simp [p₁]) (by simp [p₁]) (by simp [p₄]) (by simp [p₄]),
    hcongr_seg p₁ p₂ (by simp [p₁]) (by simp [p₁]) (by simp [p₂]) (by simp [p₂]),
    hcongr_seg p₂ p₃ (by simp [p₂]) (by simp [p₂]) (by simp [p₃]) (by simp [p₃]),
    hcongr_seg p₃ p₄ (by simp [p₃]) (by simp [p₃]) (by simp [p₄]) (by simp [p₄]),
    hrect]

private lemma norm_horiz_integrandR_le (n : ℕ) {s b : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0)
    (hb : b ^ 2 = 16) :
    ‖integrandR n ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤ (1 / 304) * (3 / 1000 : ℝ) ^ n := by
  let z : ℂ := (s : ℂ) + (b : ℂ) * I
  rw [integrandR_eq_saddleFunComplex_pow, norm_mul, norm_pow, norm_neg]
  have hz2 : z ^ 2 = ((s ^ 2 - 16 : ℝ) : ℂ) + ((2 * s * b : ℝ) : ℂ) * I := by
    calc z ^ 2 = (s : ℂ) ^ 2 + (b : ℂ) ^ 2 * I ^ 2 + 2 * (s : ℂ) * (b : ℂ) * I := by
          dsimp [z]; ring
      _ = ((s ^ 2 - b ^ 2 : ℝ) : ℂ) + ((2 * s * b : ℝ) : ℂ) * I := by
          rw [Complex.I_sq]; push_cast; ring
      _ = ((s ^ 2 - 16 : ℝ) : ℂ) + ((2 * s * b : ℝ) : ℂ) * I := by rw [hb]
  have hden_ge : (304 : ℝ) ≤ ‖289 - z ^ 2‖ := by
    have hsub : 289 - z ^ 2 = ((305 - s ^ 2 : ℝ) : ℂ) + ((-2 * s * b : ℝ) : ℂ) * I := by
      rw [hz2]; push_cast; ring
    have hsq : (304 : ℝ) ^ 2 ≤ ‖289 - z ^ 2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hsub, Complex.normSq_add_mul_I]
      nlinarith [hs.1, hs.2, sq_nonneg s, hb]
    nlinarith [hsq, norm_nonneg (289 - z ^ 2)]
  have h1 : ‖(1 : ℂ) / (289 - z ^ 2)‖ ≤ 1 / 304 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) hden_ge
  have h2 : ‖saddleFunComplex (z ^ 2)‖ ≤ 3 / 1000 := by
    rcases show b = 4 ∨ b = -4 from sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith) with rfl | rfl
    · exact norm_saddleFunComplex_horiz_le hs
    · simpa [z, sub_eq_add_neg] using norm_saddleFunComplex_horiz_sub_le hs
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 n) (by positivity) (by norm_num)

private lemma norm_horiz_segment_le (n : ℕ) :
    ‖segmentIntegral (integrandR n) (-1 - 4 * Complex.I) (-4 * Complex.I)‖ ≤
        (1 / 304) * (3 / 1000 : ℝ) ^ n ∧
      ‖segmentIntegral (integrandR n) (4 * Complex.I) (-1 + 4 * Complex.I)‖ ≤
        (1 / 304) * (3 / 1000 : ℝ) ^ n := by
  constructor
  · rw [segmentIntegral_def]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (1 / 304 : ℝ) * (3 / 1000 : ℝ) ^ n) fun t ht ↦ ?_).trans (by norm_num)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hsub : (-4 * I : ℂ) - (-1 - 4 * I) = 1 := by ring
    have hpt : (1 - (t : ℂ)) * (-1 - 4 * I) + (t : ℂ) * (-4 * I) =
        (((t - 1 : ℝ) : ℂ) + ((-4 : ℝ) : ℂ) * I) := by push_cast; ring
    rw [hsub, one_mul, hpt]
    exact norm_horiz_integrandR_le n ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by norm_num)
  · rw [segmentIntegral_def]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (1 / 304 : ℝ) * (3 / 1000 : ℝ) ^ n) fun t ht ↦ ?_).trans (by norm_num)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hsub : (-1 + 4 * I : ℂ) - (4 * I) = -1 := by ring
    have hpt : (1 - (t : ℂ)) * (4 * I) + (t : ℂ) * (-1 + 4 * I) =
        (((-t : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * I) := by push_cast; ring
    rw [hsub, neg_one_mul, norm_neg, hpt]
    exact norm_horiz_integrandR_le n ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by norm_num)

private lemma neg_I_mul_imag_segment (n : ℕ) :
    -Complex.I * segmentIntegral (integrandR n) (-4 * Complex.I) (4 * Complex.I) =
      (((-1 : ℝ) ^ n *
        ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2) : ℝ) : ℂ) := by
  have hvert := segmentIntegral_vertical (integrandR n) 0
  simp only [Complex.ofReal_zero, zero_sub, zero_add] at hvert
  rw [show (-4 * I : ℂ) = -(4 * I) by ring, hvert,
    show -I * (I * ∫ t in (-4 : ℝ)..4, integrandR n ((t : ℂ) * I)) =
      -(I ^ 2) * ∫ t in (-4 : ℝ)..4, integrandR n ((t : ℂ) * I) by ring,
    Complex.I_sq, neg_neg, one_mul]
  have hpt : ∀ t : ℝ, integrandR n ((t : ℂ) * I) =
      (((-1 : ℝ) ^ n * (saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)) : ℝ) : ℂ) := by
    intro t
    rw [integrandR_eq_saddleFunComplex_pow]
    have ht2 : ((t : ℂ) * I) ^ 2 = ((-t ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [ht2, saddleFunComplex_ofReal, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      show 289 - ((-t ^ 2 : ℝ) : ℂ) = ((289 + t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (-saddleFunReal (-t ^ 2)) ^ n = (-1 : ℝ) ^ n * saddleFunReal (-t ^ 2) ^ n by ring]
    push_cast; ring
  simp_rw [hpt, intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]

private lemma imag_integral_upper_bound (n : ℕ) :
    ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2) ≤
      (8 / 289 : ℝ) * saddleExtremum2 ^ n := by
  have hcont : Continuous (fun t : ℝ ↦ saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)) :=
    (continuous_saddleFunReal_neg_sq.pow n).div (by fun_prop) (fun t ↦ by positivity)
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ (1 / 289 : ℝ) * saddleExtremum2 ^ n)
      volume (-4) 4 := continuous_const.intervalIntegrable (-4) 4
  have hmono := intervalIntegral.integral_mono_on (a := (-4 : ℝ)) (b := 4) (by norm_num)
    (hcont.intervalIntegrable (-4) 4) hconst_int
    (fun t ht ↦ by
      have h1 : saddleFunReal (-t ^ 2) ^ n ≤ saddleExtremum2 ^ n :=
        pow_le_pow_left₀ (saddleFunReal_neg_sq_nonneg t)
          (saddleFunReal_neg_sq_le_saddleExtremum2 ht) n
      have h2 : (289 : ℝ) ≤ 289 + t ^ 2 := by linarith [sq_nonneg t]
      calc saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)
          ≤ saddleExtremum2 ^ n / 289 :=
            div_le_div₀ (by positivity [saddleExtremum2_pos]) h1 (by positivity) h2
        _ = (1 / 289 : ℝ) * saddleExtremum2 ^ n := by ring)
  have hconst_val : ∫ _t in (-4 : ℝ)..4, (1 / 289 : ℝ) * saddleExtremum2 ^ n =
      (8 / 289 : ℝ) * saddleExtremum2 ^ n := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  exact hmono.trans_eq hconst_val

private lemma imag_integral_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < saddleExtremum2) :
    ∃ δ > 0, ∀ n : ℕ,
      (2 * δ / 305 : ℝ) * (saddleExtremum2 - ε) ^ n ≤
        ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2) := by
  let t₀ : ℝ := Real.sqrt (-saddleRoot2)
  have ht₀_mem : t₀ ∈ Set.Ioo (2 : ℝ) 2.1 := sqrt_neg_saddleRoot2_mem_Ioo
  have ht₀_val : saddleFunReal (-t₀ ^ 2) = saddleExtremum2 :=
    saddleFunReal_neg_sq_sqrt_neg_saddleRoot2
  have hcont : ContinuousAt (fun t : ℝ ↦ saddleFunReal (-t ^ 2)) t₀ :=
    continuous_saddleFunReal_neg_sq.continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont ε hε0
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hsub : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ Set.Icc (-4 : ℝ) 4 := by
    intro t ht
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    exact ⟨by linarith [ht.1, ht₀_mem.1], by linarith [ht.2, ht₀_mem.2]⟩
  refine ⟨δ, hδ_pos, fun n ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)
  have hg_cont : Continuous g :=
    (continuous_saddleFunReal_neg_sq.pow n).div (by fun_prop) (fun t ↦ by positivity)
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-4 : ℝ) 4)] g :=
    ae_of_all _ fun t ↦ div_nonneg (pow_nonneg (saddleFunReal_neg_sq_nonneg t) n) (by positivity)
  have hsub_int : ∫ t in (t₀ - δ)..(t₀ + δ), g t ≤ ∫ t in (-4 : ℝ)..4, g t :=
    intervalIntegral.integral_mono_interval (by linarith [(hsub ⟨le_rfl, by linarith⟩).1])
      (by linarith) (by linarith [(hsub ⟨by linarith, le_rfl⟩).2]) hg_nn
      (hg_cont.intervalIntegrable (-4) 4)
  have hconst_int : ∫ _t in (t₀ - δ)..(t₀ + δ), ((saddleExtremum2 - ε) ^ n / 305 : ℝ) =
      (2 * δ / 305 : ℝ) * (saddleExtremum2 - ε) ^ n := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpt_le : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      (saddleExtremum2 - ε) ^ n / 305 ≤ g t := by
    intro t ht
    have hdist : dist t t₀ < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have hδ2 : δ ≤ δ₀ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hval : saddleExtremum2 - ε ≤ saddleFunReal (-t ^ 2) := by
      have hlt := hδ₀ hdist
      rw [Real.dist_eq, ht₀_val, abs_sub_comm, abs_lt] at hlt
      linarith
    have hpow : (saddleExtremum2 - ε) ^ n ≤ saddleFunReal (-t ^ 2) ^ n :=
      pow_le_pow_left₀ (by linarith) hval n
    have hden : 289 + t ^ 2 ≤ 305 := by
      have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
      have ht_lo : 0 ≤ t := by linarith [ht.1, ht₀_mem.1]
      have ht_hi : t ≤ 3 := by linarith [ht.2, ht₀_mem.2]
      nlinarith
    exact div_le_div₀ (pow_nonneg (by linarith) n) hpow (by positivity) hden
  have hconst_i : IntervalIntegrable (fun _ : ℝ ↦ (saddleExtremum2 - ε) ^ n / 305)
      volume (t₀ - δ) (t₀ + δ) := continuous_const.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (a := t₀ - δ) (b := t₀ + δ) (by linarith)
    hconst_i (hg_cont.intervalIntegrable _ _) hpt_le
  exact hconst_int ▸ (hmono.trans hsub_int)

/-- For all sufficiently large $n$, $I'_n \ne 0$. -/
theorem eventually_realTestIntegral_ne_zero :
    ∀ᶠ n : ℕ in Filter.atTop, realTestIntegral n ≠ 0 := by
  have hN2_lo : (5 / 1000 : ℝ) < saddleExtremum2 := by linarith [saddleExtremum2_bounds.1]
  let ε : ℝ := 1 / 1000
  have hε0 : (0 : ℝ) < ε := by norm_num
  have hε2 : ε < saddleExtremum2 := by
    change (1 / 1000 : ℝ) < saddleExtremum2
    linarith [hN2_lo]
  obtain ⟨δ, hδ_pos, hlo⟩ := imag_integral_lower_bound hε0 hε2
  have hratio : ((3 / 1000 : ℝ) / (saddleExtremum2 - ε)) < 1 := by
    rw [div_lt_one (by linarith [hε2])]
    change (3 / 1000 : ℝ) < saddleExtremum2 - (1 / 1000 : ℝ)
    linarith [hN2_lo]
  have htend : Tendsto (fun n : ℕ ↦ ((3 / 1000 : ℝ) / (saddleExtremum2 - ε)) ^ n)
      atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio
  have htarget : (0 : ℝ) < (δ / 305) * 152 := by positivity
  filter_upwards [htend.eventually (gt_mem_nhds htarget)] with n hn
  have hdeform : (realTestIntegral n : ℂ) = -Complex.I * testIntegral n :=
    (neg_I_mul_testIntegral_eq_realTestIntegral n).symm
  rw [integrandR_rect_deform n, mul_add, mul_add, neg_I_mul_imag_segment n] at hdeform
  have hre_all : realTestIntegral n =
      ((-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I)).re +
        (-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)) +
        (-I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re := by
    have hre := congrArg Complex.re hdeform
    simpa only [Complex.ofReal_re, Complex.add_re] using hre
  have hdiff : ((-1 : ℝ) ^ n *
      ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)) =
      realTestIntegral n -
        (-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
          -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re := by
    rw [Complex.add_re]; linarith [hre_all]
  have hh := norm_horiz_segment_le n
  have herr_norm : ‖-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
      -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)‖ ≤
      (1 / 152 : ℝ) * (3 / 1000 : ℝ) ^ n := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
    linarith [hh.1, hh.2]
  have herr_re : |(-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
      -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re| ≤
      (1 / 152 : ℝ) * (3 / 1000 : ℝ) ^ n :=
    (Complex.abs_re_le_norm _).trans herr_norm
  have hbase_pos : 0 < saddleExtremum2 - ε := by linarith
  have herr_small : (1 / 152 : ℝ) * (3 / 1000 : ℝ) ^ n <
      (δ / 305 : ℝ) * (saddleExtremum2 - ε) ^ n := by
    have hdiv_mul : (3 / 1000 : ℝ) ^ n = ((3 / 1000 : ℝ) / (saddleExtremum2 - ε)) ^ n *
        (saddleExtremum2 - ε) ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hbase_pos.ne']
    rw [hdiv_mul, ← mul_assoc]
    have h1 : (1 / 152 : ℝ) * ((3 / 1000 : ℝ) / (saddleExtremum2 - ε)) ^ n < δ / 305 := by
      nlinarith
    exact mul_lt_mul_of_pos_right h1 (pow_pos hbase_pos n)
  have him_abs : (2 * δ / 305 : ℝ) * (saddleExtremum2 - ε) ^ n ≤
      |((-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2))| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
        div_nonneg (pow_nonneg (saddleFunReal_neg_sq_nonneg t) n) (by positivity))]
    exact hlo n
  intro h0
  rw [h0, zero_sub] at hdiff
  have hcontra : (2 * δ / 305 : ℝ) * (saddleExtremum2 - ε) ^ n ≤
      (1 / 152 : ℝ) * (3 / 1000 : ℝ) ^ n := by
    calc (2 * δ / 305 : ℝ) * (saddleExtremum2 - ε) ^ n
        ≤ |((-1 : ℝ) ^ n *
            ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2))| := him_abs
      _ = |-(-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
            -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re| := by rw [hdiff]
      _ = |(-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
            -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re| := abs_neg _
      _ ≤ (1 / 152 : ℝ) * (3 / 1000 : ℝ) ^ n := herr_re
  linarith [herr_small, show 0 < (δ / 305 : ℝ) * (saddleExtremum2 - ε) ^ n by positivity]

/-- Exact asymptotic growth rate $\lim_{n \to \infty} |I'_n|^{1/n} = N_2$. -/
theorem tendsto_abs_realTestIntegral_rpow :
    Filter.Tendsto (fun n : ℕ ↦ |realTestIntegral n| ^ (1 / (n : ℝ)))
      Filter.atTop (nhds saddleExtremum2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₀ : ℝ := min (ε / 2) (1 / 1000)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
  have hN2_lo : (5 / 1000 : ℝ) < saddleExtremum2 := by linarith [saddleExtremum2_bounds.1]
  have hε₀_lt : ε₀ < saddleExtremum2 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨δ, hδ_pos, hlo⟩ := imag_integral_lower_bound hε₀_pos hε₀_lt
  have hratio : ((3 / 1000 : ℝ) / (saddleExtremum2 - ε₀)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith [show ε₀ ≤ 1 / 1000 from min_le_right _ _]
  have hpow0 : Tendsto (fun n : ℕ ↦ ((3 / 1000 : ℝ) / (saddleExtremum2 - ε₀)) ^ n)
      atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      ((3 / 1000 : ℝ) / (saddleExtremum2 - ε₀)) ^ n < (δ / 305) * 152 :=
    hpow0.eventually (gt_mem_nhds (by positivity))
  have hC_hi : (0 : ℝ) < 1 / 10 := by norm_num
  have hC_lo : (0 : ℝ) < δ / 305 := by positivity
  have htend_hi : Tendsto (fun n : ℕ ↦ (1 / 10 : ℝ) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa using (tendsto_const_nhds (x := (1 / 10 : ℝ))).rpow h1 (Or.inl (by norm_num))
  have htend_lo : Tendsto (fun n : ℕ ↦ (δ / 305 : ℝ) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa using (tendsto_const_nhds (x := (δ / 305 : ℝ))).rpow h1 (Or.inl hC_lo.ne')
  have hhi_ev : ∀ᶠ n : ℕ in atTop,
      saddleExtremum2 * (1 / 10 : ℝ) ^ (1 / (n : ℝ)) < saddleExtremum2 + ε := by
    have hmul := (tendsto_const_nhds (x := saddleExtremum2)).mul htend_hi
    rw [mul_one] at hmul
    exact hmul.eventually (gt_mem_nhds (by linarith))
  have hlo_ev : ∀ᶠ n : ℕ in atTop,
      saddleExtremum2 - ε < (saddleExtremum2 - ε₀) * (δ / 305 : ℝ) ^ (1 / (n : ℝ)) := by
    have hmul := (tendsto_const_nhds (x := saddleExtremum2 - ε₀)).mul htend_lo
    rw [mul_one] at hmul
    exact hmul.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsmall_ev.and (hhi_ev.and (hlo_ev.and (eventually_ge_atTop 1))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hsmall, hhi_n, hlo_n, hn1⟩ := hN n hn
  have hdeform : (realTestIntegral n : ℂ) = -Complex.I * testIntegral n :=
    (neg_I_mul_testIntegral_eq_realTestIntegral n).symm
  rw [integrandR_rect_deform n, mul_add, mul_add, neg_I_mul_imag_segment n] at hdeform
  have hre : realTestIntegral n =
      ((-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)) +
        (-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
          -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re := by
    have hr := congrArg Complex.re hdeform
    simp only [Complex.ofReal_re, Complex.add_re] at hr
    rw [Complex.add_re]
    calc realTestIntegral n
        = ((-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I)).re +
            (-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)) +
            (-I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re := hr
      _ = ((-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)) +
            ((-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I)).re +
              (-I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re) := by ring
  have hh := norm_horiz_segment_le n
  have herr_re : |(-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
      -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re| ≤
      (1 / 152 : ℝ) * (3 / 1000 : ℝ) ^ n := by
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
    linarith [hh.1, hh.2]
  have him_nonneg : 0 ≤ ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
      div_nonneg (pow_nonneg (saddleFunReal_neg_sq_nonneg t) n) (by positivity)
  have him_abs : |(-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)| =
      ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg him_nonneg]
  have hupper : |realTestIntegral n| ≤ (1 / 10 : ℝ) * saddleExtremum2 ^ n := by
    have h1 : |realTestIntegral n| ≤
        |(-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)| +
          |(-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
            -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re| := by
      rw [hre]; exact abs_add_le _ _
    have h2 : (3 / 1000 : ℝ) ^ n ≤ saddleExtremum2 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by linarith) n
    have h3 : |(-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)| ≤
        (8 / 289 : ℝ) * saddleExtremum2 ^ n := by
      rw [him_abs]; exact imag_integral_upper_bound n
    calc |realTestIntegral n|
        ≤ (8 / 289 : ℝ) * saddleExtremum2 ^ n + (1 / 152 : ℝ) * (3 / 1000 : ℝ) ^ n := by linarith
      _ ≤ (8 / 289 : ℝ) * saddleExtremum2 ^ n + (1 / 152 : ℝ) * saddleExtremum2 ^ n := by gcongr
      _ ≤ (1 / 10 : ℝ) * saddleExtremum2 ^ n := by
          have hs_nn : 0 ≤ saddleExtremum2 ^ n := pow_nonneg saddleExtremum2_pos.le n
          nlinarith
  have hlower : (δ / 305 : ℝ) * (saddleExtremum2 - ε₀) ^ n ≤ |realTestIntegral n| := by
    have hbase_pos : 0 < saddleExtremum2 - ε₀ := by linarith
    have herr_lt : (1 / 152 : ℝ) * (3 / 1000 : ℝ) ^ n <
        (δ / 305 : ℝ) * (saddleExtremum2 - ε₀) ^ n := by
      have hdiv_mul : (3 / 1000 : ℝ) ^ n = ((3 / 1000 : ℝ) / (saddleExtremum2 - ε₀)) ^ n *
          (saddleExtremum2 - ε₀) ^ n := by
        rw [← mul_pow, div_mul_cancel₀ _ hbase_pos.ne']
      rw [hdiv_mul, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by nlinarith) (pow_pos hbase_pos n)
    have htri : |(-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)| -
        |(-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
          -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re| ≤
        |realTestIntegral n| := by
      have hsub := abs_sub_abs_le_abs_sub
        ((-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2))
        (-((-I * segmentIntegral (integrandR n) (-1 - 4 * I) (-4 * I) +
          -I * segmentIntegral (integrandR n) (4 * I) (-1 + 4 * I)).re))
      rw [sub_neg_eq_add, ← hre, abs_neg] at hsub
      exact hsub
    have hlo_n' : (2 * δ / 305 : ℝ) * (saddleExtremum2 - ε₀) ^ n ≤
        |(-1 : ℝ) ^ n * ∫ t in (-4 : ℝ)..4, saddleFunReal (-t ^ 2) ^ n / (289 + t ^ 2)| := by
      rw [him_abs]; exact hlo n
    linarith
  have hn_pos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hn_ne : n ≠ 0 := by omega
  have hrpow_hi : |realTestIntegral n| ^ (1 / (n : ℝ)) ≤
      saddleExtremum2 * (1 / 10 : ℝ) ^ (1 / (n : ℝ)) := by
    calc |realTestIntegral n| ^ (1 / (n : ℝ))
        ≤ ((1 / 10 : ℝ) * saddleExtremum2 ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) hupper hn_pos
      _ = (1 / 10 : ℝ) ^ (1 / (n : ℝ)) * (saddleExtremum2 ^ n) ^ (1 / (n : ℝ)) :=
          Real.mul_rpow (by norm_num) (pow_nonneg saddleExtremum2_pos.le n)
      _ = saddleExtremum2 * (1 / 10 : ℝ) ^ (1 / (n : ℝ)) := by
          rw [show (1 / (n : ℝ)) = (n : ℝ)⁻¹ from one_div (n : ℝ),
            Real.pow_rpow_inv_natCast saddleExtremum2_pos.le hn_ne, mul_comm, one_div]
  have hrpow_lo : (saddleExtremum2 - ε₀) * (δ / 305 : ℝ) ^ (1 / (n : ℝ)) ≤
      |realTestIntegral n| ^ (1 / (n : ℝ)) := by
    have hbase_nn : 0 ≤ saddleExtremum2 - ε₀ := by linarith
    calc (saddleExtremum2 - ε₀) * (δ / 305 : ℝ) ^ (1 / (n : ℝ))
        = (δ / 305 : ℝ) ^ (1 / (n : ℝ)) * ((saddleExtremum2 - ε₀) ^ n) ^ (1 / (n : ℝ)) := by
          rw [show (1 / (n : ℝ)) = (n : ℝ)⁻¹ from one_div (n : ℝ),
            Real.pow_rpow_inv_natCast hbase_nn hn_ne, mul_comm]
      _ = ((δ / 305 : ℝ) * (saddleExtremum2 - ε₀) ^ n) ^ (1 / (n : ℝ)) :=
          (Real.mul_rpow hC_lo.le (pow_nonneg hbase_nn n)).symm
      _ ≤ |realTestIntegral n| ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hlower hn_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Logarithmic asymptotic rate $\lim_{n \to \infty} \frac{\log |I'_n|}{n} = \log N_2$. -/
theorem tendsto_log_abs_realTestIntegral_div :
    Filter.Tendsto (fun n : ℕ ↦ Real.log |realTestIntegral n| / (n : ℝ))
      Filter.atTop (nhds (Real.log saddleExtremum2)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (|realTestIntegral n| ^ (1 / (n : ℝ))))
      atTop (nhds (Real.log saddleExtremum2)) :=
    (Real.continuousAt_log saddleExtremum2_pos.ne').tendsto.comp
      tendsto_abs_realTestIntegral_rpow
  refine hlog.congr' ?_
  filter_upwards [eventually_realTestIntegral_ne_zero, eventually_ge_atTop 1] with n hn0 hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.log_rpow (abs_pos.mpr hn0), mul_comm, mul_one_div]

end Papers.arxiv_2608_19782
