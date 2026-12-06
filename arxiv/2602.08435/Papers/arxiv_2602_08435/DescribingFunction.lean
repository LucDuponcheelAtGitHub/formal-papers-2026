module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "An
   Approach for the Qualitative Graphical Representation of the Describing Function in Nonlinear
   Systems Stability Analysis", arXiv:2602.08435 (v1), https://arxiv.org/abs/2602.08435v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DescribingFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Describing Function Foundations for Symmetric Static Nonlinearities

This module formalizes the sinusoidal-input describing function foundations from Section II
(Equations (1)–(4) and Assumption 1) of Davide Tebaldi and Roberto Zanasi, *An Approach for the
Qualitative Graphical Representation of the Describing Function in Nonlinear Systems Stability
Analysis* (`arXiv:2602.08435v1`), under standard Lean axioms, and connects them to the canonical
complex describing-function functional `Optimization.Control.describingFunction`.

## Main declarations

* `Papers.arxiv_2602_08435.sinusoidalInput`: Sinusoidal input signal $x(t) = X \sin(\omega t)$.
* `Papers.arxiv_2602_08435.fourierTerm`, `Papers.arxiv_2602_08435.fourierPartialSum`,
  `Papers.arxiv_2602_08435.fourierSeries`: Harmonic terms and Fourier series expansion of the
  periodic output signal $y(t) = \sum_{n=1}^{\infty} Y_n \sin(n \omega t + \varphi_n)$.
* `Papers.arxiv_2602_08435.IsSymmetricNonlinearity`: Static odd nonlinearity condition
  $y(-x) = -y(x)$ (Assumption 1).
* `Papers.arxiv_2602_08435.fourierA0`, `Papers.arxiv_2602_08435.fourierA1`,
  `Papers.arxiv_2602_08435.fourierB1`, `Papers.arxiv_2602_08435.firstHarmonicAmp`,
  `Papers.arxiv_2602_08435.firstHarmonicPhase`,
  `Papers.arxiv_2602_08435.complexDescribingFunction`: Fundamental Fourier coefficients and
  general complex describing function $F(X) = \frac{Y_1(X)}{X} e^{j \varphi_1(X)}$.
* `Papers.arxiv_2602_08435.horizonDescribingFunction_eq_fourier`,
  `Papers.arxiv_2602_08435.horizonDescribingFunction_eq_ofReal_describingFunction`,
  `Papers.arxiv_2602_08435.complexDescribingFunction_eq_horizonDescribingFunction`: Exact bridges
  between the paper's Fourier-coefficient describing function and the canonical
  `Optimization.Control.describingFunction` functional.
* `Papers.arxiv_2602_08435.describingFunction`: Real describing function
  $F(X) = \frac{4}{\pi X} \int_0^{\pi/2} y(X \sin \theta) \sin \theta \, d\theta$ for odd static
  nonlinearities, together with quarter-period reduction, linearity, and evaluation on linear maps.

## Source correspondence

* Section II:
  - Sinusoidal input and Fourier series -> `sinusoidalInput`,
    `fourierTerm`, `fourierPartialSum`, `fourierSeries`, `fourierA0_eq_zero_of_odd`.
  - Assumption 1 -> `IsSymmetricNonlinearity`.
  - General describing function -> `fourierA1`, `fourierB1`,
    `firstHarmonicAmp`, `firstHarmonicPhase`, `complexDescribingFunction`,
    `horizonDescribingFunction_eq_fourier`.
  - Symmetric simplification -> `fourierA1_eq_zero_of_odd`,
    `fourierB1_eq_four_div_pi_integral_of_odd`, `describingFunction`,
    `describingFunction_eq_fourierB1_div_of_odd`,
    `horizonDescribingFunction_eq_ofReal_describingFunction`.
-/

public section

namespace Papers.arxiv_2602_08435

open MeasureTheory intervalIntegral Filter Topology

/-! ### Sinusoidal Input, Fourier Expansion, and Assumption 1 -/

/-- Sinusoidal input signal $x(t) = X \sin(\omega t)$ with amplitude $X$ and angular frequency
$\omega$. -/
noncomputable def sinusoidalInput (X ω t : ℝ) : ℝ :=
  X * Real.sin (ω * t)

theorem sinusoidalInput_def (X ω t : ℝ) :
    sinusoidalInput X ω t = X * Real.sin (ω * t) := by rfl

@[simp, grind =]
theorem sinusoidalInput_zero_left (ω t : ℝ) :
    sinusoidalInput 0 ω t = 0 := by
  simp [sinusoidalInput]

@[simp, grind =]
theorem sinusoidalInput_zero_right (X ω : ℝ) :
    sinusoidalInput X ω 0 = 0 := by
  simp [sinusoidalInput]

@[simp, grind =]
theorem sinusoidalInput_neg_time (X ω t : ℝ) :
    sinusoidalInput X ω (-t) = -sinusoidalInput X ω t := by
  simp [sinusoidalInput, Real.sin_neg]

@[simp, grind =]
theorem sinusoidalInput_periodic (X : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    sinusoidalInput X ω (t + 2 * Real.pi / ω) = sinusoidalInput X ω t := by
  unfold sinusoidalInput
  have h : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    calc ω * (t + 2 * Real.pi / ω)
      _ = ω * t + ω * (2 * Real.pi / ω) := by ring
      _ = ω * t + 2 * Real.pi := by rw [mul_div_cancel₀ _ hω]
  rw [h, Real.sin_add_two_pi]

/-- Individual $n$-th harmonic Fourier term $Y_n \sin(n \omega t + \varphi_n)$. -/
noncomputable def fourierTerm (Y_n ω φ_n : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Y_n * Real.sin ((n : ℝ) * ω * t + φ_n)

theorem fourierTerm_def (Y_n ω φ_n : ℝ) (n : ℕ) (t : ℝ) :
    fourierTerm Y_n ω φ_n n t = Y_n * Real.sin ((n : ℝ) * ω * t + φ_n) := by rfl

@[simp, grind =]
theorem fourierTerm_zero_amp (ω φ_n : ℝ) (n : ℕ) (t : ℝ) :
    fourierTerm 0 ω φ_n n t = 0 := by
  simp [fourierTerm]

/-- Partial Fourier sum $\sum_{n=1}^{N} Y_n \sin(n \omega t + \varphi_n)$ of the periodic output
signal $y(t)$ up to harmonic order $N$. -/
noncomputable def fourierPartialSum (N : ℕ) (Y : ℕ → ℝ) (ω : ℝ) (φ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, fourierTerm (Y n) ω (φ n) n t

theorem fourierPartialSum_def (N : ℕ) (Y : ℕ → ℝ) (ω : ℝ) (φ : ℕ → ℝ) (t : ℝ) :
    fourierPartialSum N Y ω φ t = ∑ n ∈ Finset.Icc 1 N, fourierTerm (Y n) ω (φ n) n t := by rfl

/-- The first-harmonic approximation ($N = 1$) reduces the partial Fourier expansion to
$Y_1 \sin(\omega t + \varphi_1)$. -/
@[simp, grind =]
theorem fourierPartialSum_one (Y : ℕ → ℝ) (ω : ℝ) (φ : ℕ → ℝ) (t : ℝ) :
    fourierPartialSum 1 Y ω φ t = Y 1 * Real.sin (ω * t + φ 1) := by
  simp [fourierPartialSum, fourierTerm]

/-- Infinite Fourier series $\sum_{n=1}^{\infty} Y_n \sin(n \omega t + \varphi_n)$ of the periodic
output signal $y(t)$ with zero constant offset. -/
noncomputable def fourierSeries (Y : ℕ → ℝ) (ω : ℝ) (φ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, fourierTerm (Y (n + 1)) ω (φ (n + 1)) (n + 1) t

theorem fourierSeries_def (Y : ℕ → ℝ) (ω : ℝ) (φ : ℕ → ℝ) (t : ℝ) :
    fourierSeries Y ω φ t =
      ∑' n : ℕ, fourierTerm (Y (n + 1)) ω (φ (n + 1)) (n + 1) t := by rfl

/-- Static frequency-independent odd nonlinearity predicate: $y$ is purely algebraic and symmetric
with respect to the origin, i.e., $y(-x) = -y(x)$ for all $x \in \mathbb{R}$. -/
def IsSymmetricNonlinearity (y : ℝ → ℝ) : Prop :=
  Function.Odd y

theorem isSymmetricNonlinearity_def (y : ℝ → ℝ) :
    IsSymmetricNonlinearity y = Function.Odd y := by rfl

@[grind =]
theorem isSymmetricNonlinearity_iff (y : ℝ → ℝ) :
    IsSymmetricNonlinearity y ↔ ∀ x, y (-x) = -y x := by rfl

theorem IsSymmetricNonlinearity.neg_apply {y : ℝ → ℝ} (hy : IsSymmetricNonlinearity y) (x : ℝ) :
    y (-x) = -y x :=
  hy x

theorem IsSymmetricNonlinearity.map_zero {y : ℝ → ℝ} (hy : IsSymmetricNonlinearity y) :
    y 0 = 0 := by
  have h := hy 0
  rw [neg_zero] at h
  linarith

theorem IsSymmetricNonlinearity.add {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsSymmetricNonlinearity y₁) (h₂ : IsSymmetricNonlinearity y₂) :
    IsSymmetricNonlinearity (fun x ↦ y₁ x + y₂ x) := by
  intro x
  dsimp only
  rw [h₁ x, h₂ x]
  ring

theorem IsSymmetricNonlinearity.smul {y : ℝ → ℝ} (c : ℝ) (hy : IsSymmetricNonlinearity y) :
    IsSymmetricNonlinearity (fun x ↦ c * y x) := by
  intro x
  dsimp only
  rw [hy x]
  ring

theorem IsSymmetricNonlinearity.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsSymmetricNonlinearity (f i)) :
    IsSymmetricNonlinearity (fun x ↦ ∑ i ∈ s, f i x) := by
  intro x
  dsimp only
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact hf i hi x

/-! ### Fundamental Fourier Coefficients and Describing Function Reduction -/

/-- Helper lemma: the interval integral of an odd function over a symmetric interval $[-a, a]$
vanishes. -/
private theorem integral_odd_symm {f : ℝ → ℝ} (hf : ∀ θ, f (-θ) = -f θ) (a : ℝ) :
    ∫ θ in (-a)..a, f θ = 0 := by
  have hcomp : ∫ θ in (-a)..a, f (-θ) = ∫ θ in (-a)..a, f θ := by
    have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
    simpa only [neg_neg] using h
  have hneg : ∫ θ in (-a)..a, f (-θ) = -∫ θ in (-a)..a, f θ := by
    simp_rw [hf]
    exact intervalIntegral.integral_neg
  linarith

/-- Constant (DC) Fourier coefficient
$a_0(X) = \frac{1}{2\pi} \int_{-\pi}^{\pi} y(X \sin \theta) \, d\theta$. -/
noncomputable def fourierA0 (y : ℝ → ℝ) (X : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, y (X * Real.sin θ)

theorem fourierA0_def (y : ℝ → ℝ) (X : ℝ) :
    fourierA0 y X =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, y (X * Real.sin θ) := by rfl

/-- Under symmetry of the nonlinearity $y(-x) = -y(x)$, the constant Fourier term vanishes. -/
theorem fourierA0_eq_zero_of_odd {y : ℝ → ℝ} (hy : IsSymmetricNonlinearity y) (X : ℝ) :
    fourierA0 y X = 0 := by
  unfold fourierA0
  have hzero : ∫ θ in (-Real.pi)..Real.pi, y (X * Real.sin θ) = 0 := by
    apply integral_odd_symm
    intro θ
    rw [Real.sin_neg, mul_neg, hy (X * Real.sin θ)]
  rw [hzero, mul_zero]

/-- Fundamental cosine Fourier coefficient
$a_1(X) = \frac{1}{\pi} \int_{-\pi}^{\pi} y(X \sin \theta) \cos \theta \, d\theta$. -/
noncomputable def fourierA1 (y : ℝ → ℝ) (X : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, y (X * Real.sin θ) * Real.cos θ

theorem fourierA1_def (y : ℝ → ℝ) (X : ℝ) :
    fourierA1 y X =
      (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, y (X * Real.sin θ) * Real.cos θ := by rfl

/-- Fundamental sine Fourier coefficient
$b_1(X) = \frac{1}{\pi} \int_{-\pi}^{\pi} y(X \sin \theta) \sin \theta \, d\theta$. -/
noncomputable def fourierB1 (y : ℝ → ℝ) (X : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, y (X * Real.sin θ) * Real.sin θ

theorem fourierB1_def (y : ℝ → ℝ) (X : ℝ) :
    fourierB1 y X =
      (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, y (X * Real.sin θ) * Real.sin θ := by rfl

/-- First-harmonic output amplitude $Y_1(X) = \sqrt{a_1^2(X) + b_1^2(X)}$. -/
noncomputable def firstHarmonicAmp (y : ℝ → ℝ) (X : ℝ) : ℝ :=
  Real.sqrt (fourierA1 y X ^ 2 + fourierB1 y X ^ 2)

theorem firstHarmonicAmp_def (y : ℝ → ℝ) (X : ℝ) :
    firstHarmonicAmp y X = Real.sqrt (fourierA1 y X ^ 2 + fourierB1 y X ^ 2) := by rfl

/-- First-harmonic phase shift $\varphi_1(X) = \arctan(a_1(X) / b_1(X))$. -/
noncomputable def firstHarmonicPhase (y : ℝ → ℝ) (X : ℝ) : ℝ :=
  Real.arctan (fourierA1 y X / fourierB1 y X)

theorem firstHarmonicPhase_def (y : ℝ → ℝ) (X : ℝ) :
    firstHarmonicPhase y X = Real.arctan (fourierA1 y X / fourierB1 y X) := by rfl

/-- General complex describing function
$F(X) = \frac{Y_1(X)}{X} e^{j \varphi_1(X)}$. -/
noncomputable def complexDescribingFunction (y : ℝ → ℝ) (X : ℝ) : ℂ :=
  ((firstHarmonicAmp y X / X : ℝ) : ℂ) *
    Complex.exp (Complex.I * (firstHarmonicPhase y X : ℂ))

theorem complexDescribingFunction_def (y : ℝ → ℝ) (X : ℝ) :
    complexDescribingFunction y X =
      ((firstHarmonicAmp y X / X : ℝ) : ℂ) *
        Complex.exp (Complex.I * (firstHarmonicPhase y X : ℂ)) := by rfl

/-- Under symmetry $y(-x) = -y(x)$, the fundamental cosine coefficient $a_1(X)$ vanishes. -/
theorem fourierA1_eq_zero_of_odd {y : ℝ → ℝ} (hy : IsSymmetricNonlinearity y) (X : ℝ) :
    fourierA1 y X = 0 := by
  unfold fourierA1
  have hzero : ∫ θ in (-Real.pi)..Real.pi, y (X * Real.sin θ) * Real.cos θ = 0 := by
    apply integral_odd_symm
    intro θ
    rw [Real.sin_neg, Real.cos_neg, mul_neg, hy (X * Real.sin θ), neg_mul]
  rw [hzero, mul_zero]

/-- For an odd static nonlinearity, the first-harmonic amplitude equals $|b_1(X)|$. -/
theorem firstHarmonicAmp_eq_abs_fourierB1_of_odd {y : ℝ → ℝ}
    (hy : IsSymmetricNonlinearity y) (X : ℝ) :
    firstHarmonicAmp y X = |fourierB1 y X| := by
  unfold firstHarmonicAmp
  rw [fourierA1_eq_zero_of_odd hy X, sq, zero_mul, zero_add, Real.sqrt_sq_eq_abs]

/-- For an odd static nonlinearity, the first-harmonic phase shift vanishes. -/
theorem firstHarmonicPhase_eq_zero_of_odd {y : ℝ → ℝ}
    (hy : IsSymmetricNonlinearity y) (X : ℝ) :
    firstHarmonicPhase y X = 0 := by
  unfold firstHarmonicPhase
  rw [fourierA1_eq_zero_of_odd hy X, zero_div, Real.arctan_zero]

/-- For an odd static nonlinearity with $b_1(X) \ge 0$, the complex describing function is purely
real and equals $b_1(X) / X$. -/
theorem complexDescribingFunction_eq_of_odd {y : ℝ → ℝ}
    (hy : IsSymmetricNonlinearity y) (X : ℝ) (hb : 0 ≤ fourierB1 y X) :
    complexDescribingFunction y X = ((fourierB1 y X / X : ℝ) : ℂ) := by
  unfold complexDescribingFunction
  rw [firstHarmonicAmp_eq_abs_fourierB1_of_odd hy X, abs_of_nonneg hb,
    firstHarmonicPhase_eq_zero_of_odd hy X]
  simp

/-- Unconditional polar-form reduction for an odd static nonlinearity: under the one-argument
phase definition $\varphi_1 = \arctan(a_1/b_1) = 0$, the complex describing function equals
$|b_1(X)| / X$ (requiring $b_1(X) \ge 0$ to recover $b_1(X) / X$). -/
theorem complexDescribingFunction_eq_abs_of_odd {y : ℝ → ℝ}
    (hy : IsSymmetricNonlinearity y) (X : ℝ) :
    complexDescribingFunction y X = ((|fourierB1 y X| / X : ℝ) : ℂ) := by
  unfold complexDescribingFunction
  rw [firstHarmonicAmp_eq_abs_fourierB1_of_odd hy X, firstHarmonicPhase_eq_zero_of_odd hy X]
  simp

/-- Quarter-period symmetry reduction for the sine Fourier coefficient $b_1(X)$ of an odd
nonlinearity:
$b_1(X) = \frac{4}{\pi} \int_0^{\pi/2} y(X \sin \theta) \sin \theta \, d\theta$. -/
theorem fourierB1_eq_four_div_pi_integral_of_odd {y : ℝ → ℝ}
    (hy : IsSymmetricNonlinearity y) (X : ℝ)
    (hInt : IntervalIntegrable (fun θ ↦ y (X * Real.sin θ) * Real.sin θ)
      volume (-Real.pi) Real.pi) :
    fourierB1 y X =
      (4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), y (X * Real.sin θ) * Real.sin θ := by
  unfold fourierB1
  set g : ℝ → ℝ := fun θ ↦ y (X * Real.sin θ) * Real.sin θ
  have hg_even : ∀ θ, g (-θ) = g θ := by
    intro θ
    have h1 : y (X * Real.sin (-θ)) = -y (X * Real.sin θ) := by
      rw [Real.sin_neg, mul_neg, hy (X * Real.sin θ)]
    change y (X * Real.sin (-θ)) * Real.sin (-θ) = y (X * Real.sin θ) * Real.sin θ
    rw [h1, Real.sin_neg]
    ring
  have hg_pi : ∀ θ, g (Real.pi - θ) = g θ := by
    intro θ
    simp only [g, Real.sin_pi_sub]
  have hpi_nonneg : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
  have hSub_neg_zero : Set.uIcc (-Real.pi) 0 ⊆ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right hpi_nonneg
  have hSub_zero_pi : Set.uIcc 0 Real.pi ⊆ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le hpi_nonneg, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left (by linarith)
  have hSub_first_half : Set.uIcc 0 (Real.pi / 2) ⊆ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hSub_second_half : Set.uIcc (Real.pi / 2) Real.pi ⊆ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hInt_neg_zero : IntervalIntegrable g volume (-Real.pi) 0 :=
    hInt.mono_set hSub_neg_zero
  have hInt_zero_pi : IntervalIntegrable g volume 0 Real.pi :=
    hInt.mono_set hSub_zero_pi
  have hInt_first : IntervalIntegrable g volume 0 (Real.pi / 2) :=
    hInt.mono_set hSub_first_half
  have hInt_second : IntervalIntegrable g volume (Real.pi / 2) Real.pi :=
    hInt.mono_set hSub_second_half
  have hsplit1 : ∫ θ in (-Real.pi)..Real.pi, g θ =
      (∫ θ in (-Real.pi)..0, g θ) + ∫ θ in (0 : ℝ)..Real.pi, g θ :=
    (intervalIntegral.integral_add_adjacent_intervals hInt_neg_zero hInt_zero_pi).symm
  have hneg_half : ∫ θ in (-Real.pi)..0, g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g
    rw [neg_zero] at hcomp
    rw [← hcomp]
    simp_rw [hg_even]
  have hsplit2 : ∫ θ in (0 : ℝ)..Real.pi, g θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) + ∫ θ in (Real.pi / 2)..Real.pi, g θ :=
    (intervalIntegral.integral_add_adjacent_intervals hInt_first hInt_second).symm
  have hpi_half : ∫ θ in (Real.pi / 2)..Real.pi, g θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := Real.pi / 2) g Real.pi
    have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have h2 : Real.pi - 0 = Real.pi := by ring
    rw [h1, h2] at hcomp
    rw [← hcomp]
    simp_rw [hg_pi]
  change (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g θ =
    (4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ
  rw [hsplit1, hneg_half, hsplit2, hpi_half]
  ring

/-- Real describing function
$F(X) = \frac{4}{\pi X} \int_0^{\pi/2} y(X \sin \theta) \sin \theta \, d\theta$
of a symmetric static nonlinearity $y$. -/
noncomputable def describingFunction (y : ℝ → ℝ) (X : ℝ) : ℝ :=
  (4 / (Real.pi * X)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), y (X * Real.sin θ) * Real.sin θ

theorem describingFunction_def (y : ℝ → ℝ) (X : ℝ) :
    describingFunction y X =
      (4 / (Real.pi * X)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), y (X * Real.sin θ) * Real.sin θ := by rfl

@[simp, grind =]
theorem describingFunction_zero_fn (X : ℝ) :
    describingFunction (fun _ ↦ 0) X = 0 := by
  simp [describingFunction]

@[simp, grind =]
theorem describingFunction_zero_right (y : ℝ → ℝ) :
    describingFunction y 0 = 0 := by
  simp [describingFunction]

/-- For an odd static nonlinearity $y$, the quarter-period describing function `describingFunction`
coincides with $b_1(X) / X$. -/
theorem describingFunction_eq_fourierB1_div_of_odd {y : ℝ → ℝ}
    (hy : IsSymmetricNonlinearity y) (X : ℝ)
    (hInt : IntervalIntegrable (fun θ ↦ y (X * Real.sin θ) * Real.sin θ)
      volume (-Real.pi) Real.pi) :
    describingFunction y X = fourierB1 y X / X := by
  rw [describingFunction_def, fourierB1_eq_four_div_pi_integral_of_odd hy X hInt]
  ring

/-! ### Bridge to `Optimization.Control.describingFunction` -/

private theorem intervalIntegral_neg_pi_pi_eq_zero_two_pi {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  have h := hf.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rwa [h1, h2] at h

private theorem intervalIntegrable_neg_pi_pi_of_zero_two_pi {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi))
    (hInt : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    IntervalIntegrable f volume (-Real.pi) Real.pi := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
  have h1 : IntervalIntegrable f volume Real.pi (2 * Real.pi) :=
    hInt.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
                      exact Set.Icc_subset_Icc_left hpi)
  have h2 : IntervalIntegrable f volume 0 Real.pi :=
    hInt.mono_set (by rw [Set.uIcc_of_le hpi, Set.uIcc_of_le (by linarith)]
                      exact Set.Icc_subset_Icc_right (by linarith))
  have hneg : IntervalIntegrable f volume (-Real.pi) 0 := by
    have hcomp := h1.comp_add_right (2 * Real.pi)
    have ha : Real.pi - 2 * Real.pi = -Real.pi := by ring
    have hb : 2 * Real.pi - 2 * Real.pi = 0 := by ring
    rw [ha, hb] at hcomp
    have hfun : (fun x ↦ f (x + 2 * Real.pi)) = f := funext hf
    rwa [hfun] at hcomp
  exact hneg.trans h2

/-- Bridge to `Optimization.Control.describingFunction`: for any static nonlinearity $y$ whose
angular response $\theta \mapsto y(X \sin \theta)$ is integrable on $[0, 2\pi]$, the canonical
complex describing function equals $\frac{b_1(X)}{X} + i \frac{a_1(X)}{X}$. -/
theorem horizonDescribingFunction_eq_fourier (y : ℝ → ℝ) (X : ℝ)
    (hInt : IntervalIntegrable (fun θ ↦ y (X * Real.sin θ)) volume 0 (2 * Real.pi)) :
    Optimization.Control.describingFunction (fun θ ↦ y (X * Real.sin θ)) X =
      ((fourierB1 y X / X : ℝ) : ℂ) + Complex.I * ((fourierA1 y X / X : ℝ) : ℂ) := by
  have hper_sin : Function.Periodic (fun θ ↦ y (X * Real.sin θ) * Real.sin θ) (2 * Real.pi) := by
    intro θ; simp [Real.sin_add_two_pi]
  have hper_cos : Function.Periodic (fun θ ↦ y (X * Real.sin θ) * Real.cos θ) (2 * Real.pi) := by
    intro θ; simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  apply Complex.ext
  · rw [Optimization.Control.re_describingFunction X hInt]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    rw [fourierB1_def, intervalIntegral_neg_pi_pi_eq_zero_two_pi hper_sin]
    ring
  · rw [Optimization.Control.im_describingFunction X hInt]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    rw [fourierA1_def, intervalIntegral_neg_pi_pi_eq_zero_two_pi hper_cos]
    ring

/-- Bridge to `Optimization.Control.describingFunction` under Assumption 1: for an odd static
nonlinearity $y$ with integrable angular response on $[0, 2\pi]$, the canonical complex describing
function coincides with the real quarter-period `describingFunction y X`. -/
theorem horizonDescribingFunction_eq_ofReal_describingFunction {y : ℝ → ℝ}
    (hy : IsSymmetricNonlinearity y) (X : ℝ)
    (hInt : IntervalIntegrable (fun θ ↦ y (X * Real.sin θ)) volume 0 (2 * Real.pi)) :
    Optimization.Control.describingFunction (fun θ ↦ y (X * Real.sin θ)) X =
      (describingFunction y X : ℂ) := by
  have hper : Function.Periodic (fun θ ↦ y (X * Real.sin θ)) (2 * Real.pi) := by
    intro θ; simp [Real.sin_add_two_pi]
  have hInt_sym : IntervalIntegrable (fun θ ↦ y (X * Real.sin θ) * Real.sin θ)
      volume (-Real.pi) Real.pi :=
    (intervalIntegrable_neg_pi_pi_of_zero_two_pi hper hInt).mul_continuousOn
      Real.continuous_sin.continuousOn
  rw [horizonDescribingFunction_eq_fourier y X hInt, fourierA1_eq_zero_of_odd hy X,
    describingFunction_eq_fourierB1_div_of_odd hy X hInt_sym]
  simp

/-- When $b_1(X) > 0$, the polar form `complexDescribingFunction y X` coincides with the canonical
complex describing function `Optimization.Control.describingFunction`. -/
theorem complexDescribingFunction_eq_horizonDescribingFunction (y : ℝ → ℝ) (X : ℝ)
    (hInt : IntervalIntegrable (fun θ ↦ y (X * Real.sin θ)) volume 0 (2 * Real.pi))
    (hb : 0 < fourierB1 y X) :
    complexDescribingFunction y X =
      Optimization.Control.describingFunction (fun θ ↦ y (X * Real.sin θ)) X := by
  rw [horizonDescribingFunction_eq_fourier y X hInt, complexDescribingFunction_def,
    firstHarmonicAmp_def, firstHarmonicPhase_def]
  set a := fourierA1 y X
  set b := fourierB1 y X
  have hb_ne : b ≠ 0 := hb.ne'
  have hrad_eq : Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
    have h1 : 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  have hrad_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos (Real.arctan (a / b)) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.cos_arctan, hrad_eq, one_div_div]
  have hsin : Real.sin (Real.arctan (a / b)) = a / Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.sin_arctan, hrad_eq]
    field_simp
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hcos, hsin]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    field_simp [hrad_pos.ne']
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_one, zero_add]
    field_simp [hrad_pos.ne']

/-! ### Linearity and Evaluation on Linear Gains -/

/-- Additivity of the describing function under pointwise addition of nonlinearities. -/
theorem describingFunction_add {y₁ y₂ : ℝ → ℝ} (X : ℝ)
    (h₁ : IntervalIntegrable (fun θ ↦ y₁ (X * Real.sin θ) * Real.sin θ)
      volume 0 (Real.pi / 2))
    (h₂ : IntervalIntegrable (fun θ ↦ y₂ (X * Real.sin θ) * Real.sin θ)
      volume 0 (Real.pi / 2)) :
    describingFunction (fun x ↦ y₁ x + y₂ x) X =
      describingFunction y₁ X + describingFunction y₂ X := by
  unfold describingFunction
  have h_eq : (fun θ ↦ (y₁ (X * Real.sin θ) + y₂ (X * Real.sin θ)) * Real.sin θ) =
      fun θ ↦ y₁ (X * Real.sin θ) * Real.sin θ + y₂ (X * Real.sin θ) * Real.sin θ := by
    ext θ; ring
  rw [h_eq, intervalIntegral.integral_add h₁ h₂, mul_add]

/-- Homogeneity of the describing function under scalar multiplication of the nonlinearity. -/
theorem describingFunction_smul (c : ℝ) (y : ℝ → ℝ) (X : ℝ) :
    describingFunction (fun x ↦ c * y x) X = c * describingFunction y X := by
  unfold describingFunction
  have h_eq : (fun θ ↦ c * y (X * Real.sin θ) * Real.sin θ) =
      fun θ ↦ c * (y (X * Real.sin θ) * Real.sin θ) := by
    ext θ; ring
  rw [h_eq, intervalIntegral.integral_const_mul]
  ring

/-- Superposition of the describing function across a finite sum of nonlinearities. -/
theorem describingFunction_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (X : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (fun θ ↦ f i (X * Real.sin θ) * Real.sin θ)
      volume 0 (Real.pi / 2)) :
    describingFunction (fun x ↦ ∑ i ∈ s, f i x) X =
      ∑ i ∈ s, describingFunction (f i) X := by
  classical
  have hInt_aux : ∀ t : Finset ι,
      (∀ i ∈ t, IntervalIntegrable (fun θ ↦ f i (X * Real.sin θ) * Real.sin θ)
        volume 0 (Real.pi / 2)) →
      IntervalIntegrable (fun θ ↦ (∑ i ∈ t, f i (X * Real.sin θ)) * Real.sin θ)
        volume 0 (Real.pi / 2) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_mul]
      exact IntervalIntegrable.zero
    | @insert a t ha iht =>
      have h_eq : (fun θ ↦ (∑ i ∈ insert a t, f i (X * Real.sin θ)) * Real.sin θ) =
          fun θ ↦ f a (X * Real.sin θ) * Real.sin θ +
            (∑ i ∈ t, f i (X * Real.sin θ)) * Real.sin θ := by
        ext θ
        rw [Finset.sum_insert ha, add_mul]
      rw [h_eq]
      exact (ht a (Finset.mem_insert_self a t)).add
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, IntervalIntegrable (fun θ ↦ f i (X * Real.sin θ) * Real.sin θ)
        volume 0 (Real.pi / 2) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h_fn : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h_fn, Finset.sum_insert ha, describingFunction_add X hf_a (hInt_aux s hf_s), ih hf_s]

/-- Antiderivative helper for $\sin^2 \theta$:
$\frac{d}{d\theta} \left(\frac{\theta}{2} - \frac{\sin \theta \cos \theta}{2}\right)
= \sin^2 \theta$. -/
theorem hasDerivAt_sin_sq_antideriv (θ : ℝ) :
    HasDerivAt (fun t ↦ t / 2 - Real.sin t * Real.cos t / 2) (Real.sin θ ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.cos t)
      (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.cos t / 2)
      ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
    h2.div_const 2
  convert h1.sub h3 using 1
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Evaluation of $\int_0^{\pi/2} \sin^2 \theta \, d\theta = \frac{\pi}{4}$. -/
theorem integral_sin_sq_zero_pi_div_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 4 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ t / 2 - Real.sin t * Real.cos t / 2) (Real.sin θ ^ 2) θ :=
    fun θ _ ↦ hasDerivAt_sin_sq_antideriv θ
  have hInt : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2) volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
  simp only [Real.cos_pi_div_two, Real.sin_zero]
  ring

/-- The describing function of a linear function $y(x) = m x$ is the constant gain $m$ for all
$X \neq 0$. -/
theorem describingFunction_linear (m : ℝ) {X : ℝ} (hX : X ≠ 0) :
    describingFunction (fun x ↦ m * x) X = m := by
  unfold describingFunction
  have h_eq : (fun θ ↦ m * (X * Real.sin θ) * Real.sin θ) =
      fun θ ↦ (m * X) * Real.sin θ ^ 2 := by
    ext θ; ring
  rw [h_eq, intervalIntegral.integral_const_mul, integral_sin_sq_zero_pi_div_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end Papers.arxiv_2602_08435
